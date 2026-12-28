use crate::keys::Name;
use crate::{
    node::{Application, Config, Node, Target},
    wire::{Key, Packet, Record},
};
use bytes::Bytes;
use chimera_hpaxos::Chain;
use commonware_actor::{
    Feedback,
    mailbox::{self, Policy},
};
use commonware_codec::{Decode as _, Encode as _};
use commonware_macros::select;
use commonware_p2p::{Receiver, Recipients, Sender};
use commonware_runtime::{
    Clock, Handle, Metrics, ReadOptions, Spawner, Storage, buffer::paged::CacheRef,
};
use commonware_storage::journal::{
    Error as JournalError,
    contiguous::{Contiguous as _, variable},
};
use futures::{StreamExt as _, pin_mut};
use std::{
    collections::VecDeque,
    num::{NonZeroU64, NonZeroUsize},
};
use tracing::{debug, error};

/// How an [`Engine`] uses its host.
#[derive(Clone)]
pub struct EngineConfig {
    /// Lane parameters.
    pub lane: Config,
    /// Largest accepted block payload or submitted item, in bytes. Must match across validators.
    pub max_payload: usize,
    /// Storage partition of the write-ahead log. Unique per lane and validator.
    pub partition: String,
    /// Entries per file of the log. Old entries are removed in whole files.
    pub section: NonZeroU64,
    /// Page cache for the log.
    pub page_cache: CacheRef,
    /// Local submissions that may queue before spilling over.
    pub mailbox_size: NonZeroUsize,
}

enum Command {
    Submit(Bytes),
    Skip(Chain, Key, Bytes),
    Realign(Chain, Key, Bytes),
}

impl Policy for Command {
    type Overflow = VecDeque<Self>;

    fn handle(overflow: &mut Self::Overflow, message: Self) {
        overflow.push_back(message);
    }
}

/// Submits items to a running [`Engine`]. The engine stops when every mailbox is dropped.
#[derive(Clone)]
pub struct Mailbox(mailbox::Sender<Command>);

impl Mailbox {
    /// Queues an item for a future lane block and gossips it to the other validators.
    pub fn submit(&self, item: Bytes) -> Feedback {
        self.0.enqueue(Command::Submit(item))
    }

    /// Drops what `chain` needs no more, and continues it at `next` if it is not that far yet.
    /// See [`Node::skip`].
    pub fn skip(&self, chain: Chain, next: Key, state: Bytes) -> Feedback {
        self.0.enqueue(Command::Skip(chain, next, state))
    }

    /// Continues `chain` at `next` if it is not that far yet or decided other blocks.
    /// See [`Node::realign`].
    pub fn realign(&self, chain: Chain, next: Key, state: Bytes) -> Feedback {
        self.0.enqueue(Command::Realign(chain, next, state))
    }
}

/// Runs a [`Node`] on a network and a write-ahead log.
pub struct Engine<E, A> {
    context: E,
    config: EngineConfig,
    app: A,
    mailbox: mailbox::Receiver<Command>,
}

impl<E, A> Engine<E, A>
where
    E: Clock + Spawner + Metrics + Storage,
    A: Application,
{
    /// Creates an engine and the mailbox that feeds it.
    pub fn new(context: E, config: EngineConfig, app: A) -> (Self, Mailbox) {
        let (sender, receiver) = mailbox::new(context.child("mailbox"), config.mailbox_size);
        (Self { context, config, app, mailbox: receiver }, Mailbox(sender))
    }

    /// Replays the log and starts participating.
    pub fn start(
        self,
        network: (impl Sender<Name = Name>, impl Receiver<Name = Name>),
    ) -> Handle<()> {
        let Self { context, config, app, mailbox } = self;
        context.spawn(move |context| async move {
            // Never continue past a storage error: a vote that is sent but forgotten turns
            // this validator into a faulty one.
            if let Err(error) = run(context, config, app, mailbox, network).await {
                error!(%error, "lane stopped");
            }
        })
    }
}

async fn run<E, A>(
    context: E,
    config: EngineConfig,
    app: A,
    mut mailbox: mailbox::Receiver<Command>,
    (mut sender, mut receiver): (impl Sender<Name = Name>, impl Receiver<Name = Name>),
) -> Result<(), JournalError>
where
    E: Clock + Spawner + Metrics + Storage,
    A: Application,
{
    const BUFFER: NonZeroUsize = NonZeroUsize::new(1 << 16).unwrap();
    let mut journal = variable::Journal::<_, Record>::init(
        context.child("journal"),
        variable::Config {
            partition: config.partition,
            items_per_section: config.section,
            compression: None,
            codec_config: config.max_payload,
            page_cache: config.page_cache,
            write_buffer: BUFFER,
            replay_buffer: BUFFER,
        },
    )
    .await?;
    let first = journal.bounds().start;
    let mut log = Vec::new();
    {
        let stream = journal.replay(journal.bounds(), BUFFER, ReadOptions::default()).await?;
        pin_mut!(stream);
        while let Some(batch) = stream.next().await {
            log.extend(batch?.items);
        }
    }
    let mut node = Node::new(config.lane, app, first, log, context.current());
    node.tick(context.current());

    loop {
        let output = node.take_output();
        for record in &output.records {
            (journal, _) = journal.append(record).await?;
        }
        if output.sync {
            journal = journal.commit().await?;
        }
        for (peer, positions) in output.stored {
            for position in positions {
                if let Record::Message(signed) = journal.read(position).await? {
                    let packet = Packet::Message(signed).encode();
                    let _ = sender.send(Recipients::One(peer), packet, true);
                }
            }
        }
        for (target, packet) in output.packets {
            let recipients = match target {
                Target::All => Recipients::All,
                Target::One(peer) => Recipients::One(peer),
            };
            // Lost packets are recovered by the summaries sent every round.
            let _ = sender.send(recipients, packet.encode(), true);
        }
        if let Some(position) = output.prune {
            (journal, _) = journal.prune(position).await?;
        }
        select! {
            _ = context.sleep_until(node.next_tick()) => node.tick(context.current()),
            command = mailbox.recv() => match command {
                None => return Ok(()),
                Some(Command::Submit(item)) => {
                    if item.len() > config.max_payload || !node.submit(item, context.current()) {
                        debug!("submission rejected");
                    }
                }
                Some(Command::Skip(chain, next, state)) => {
                    node.skip(chain, next, state, context.current());
                }
                Some(Command::Realign(chain, next, state)) => {
                    node.realign(chain, next, state, context.current());
                }
            },
            packet = receiver.recv() => {
                let Ok((peer, bytes)) = packet else { return Ok(()) };
                match Packet::decode_cfg(bytes, &config.max_payload) {
                    Ok(packet) => node.receive(&peer, packet, context.current()),
                    Err(error) => debug!(?peer, %error, "undecodable packet"),
                }
            },
        }
    }
}
