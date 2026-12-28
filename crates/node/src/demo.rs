//! Starts validator processes, merges, kills some of them, and checks the results.
use crate::{
    client::{AssetArg, Client, FeeArgs, wait},
    config::{self, Shape, validator_dir},
};
use anyhow::{Context as _, Result, ensure};
use chimera_merge::tx::Asset;
use commonware_formatting::hex;
use std::{
    fs::OpenOptions,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

const LIMIT: Duration = Duration::from_secs(90);

/// Validator processes, killed when dropped.
struct Processes {
    dir: PathBuf,
    children: Vec<Option<Child>>,
}

impl Processes {
    fn start(&mut self, index: usize) -> Result<()> {
        let path = validator_dir(&self.dir, index).join("log");
        let log = OpenOptions::new().create(true).append(true).open(path)?;
        let child = Command::new(std::env::current_exe()?)
            .args(["run", "--index", &index.to_string(), "--dir"])
            .arg(&self.dir)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(log)
            .spawn()?;
        self.children[index] = Some(child);
        Ok(())
    }

    /// Sends SIGKILL, so the process gets no chance to clean up.
    fn kill(&mut self, index: usize) {
        if let Some(mut child) = self.children[index].take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }

    fn pids(&self) -> Vec<u32> {
        self.children.iter().flatten().map(Child::id).collect()
    }

    /// Fails if a process that should be running has exited.
    fn check(&mut self) -> Result<()> {
        for (i, child) in self.children.iter_mut().enumerate() {
            if let Some(status) = child.as_mut().and_then(|c| c.try_wait().ok().flatten()) {
                let log = validator_dir(&self.dir, i).join("log");
                anyhow::bail!("validator {i} exited with {status}, see {}", log.display());
            }
        }
        Ok(())
    }
}

impl Drop for Processes {
    fn drop(&mut self) {
        for i in 0..self.children.len() {
            self.kill(i);
        }
    }
}

/// What a demo does with its network.
type Scenario = fn(&Path, &mut Processes) -> Result<()>;

/// Merges, kills validators, and recovers.
pub fn demo(dir: Option<PathBuf>, port: u16) -> Result<()> {
    play(dir, port, vec![], scenario)
}

/// Merges chains that share only two of their four validators each, and stops one of the two.
pub fn halves(dir: Option<PathBuf>, port: u16) -> Result<()> {
    let faulty_shared = Some(0);
    let (evm, wallet) = (vec![], vec![]);
    let shape = Shape { only_a: 2, shared: 2, only_b: 2, faulty_shared, port, evm, wallet };
    play_with(dir, &shape, merge_halves)
}

/// Liquidates a loan on chain A with the swap pool on chain B.
pub fn liquidation(dir: Option<PathBuf>, port: u16, evm: bool) -> Result<()> {
    if evm {
        return play(dir, port, vec![AssetArg(Asset::B)], liquidate_and_swap);
    }
    play(dir, port, vec![], liquidate)
}

fn play(dir: Option<PathBuf>, port: u16, evm: Vec<AssetArg>, scenario: Scenario) -> Result<()> {
    let (faulty_shared, wallet) = (None, vec![]);
    let shape = Shape { only_a: 1, shared: 6, only_b: 1, faulty_shared, port, evm, wallet };
    play_with(dir, &shape, scenario)
}

fn play_with(dir: Option<PathBuf>, shape: &Shape, scenario: Scenario) -> Result<()> {
    let dir = dir.unwrap_or_else(|| {
        std::env::temp_dir().join(format!("chimera-demo-{}", std::process::id()))
    });
    config::init(&dir, shape)?;
    let count = shape.only_a + shape.shared + shape.only_b;
    println!("Network files and logs: {}", dir.display());
    let mut processes =
        Processes { dir: dir.clone(), children: (0..count).map(|_| None).collect() };
    scenario(&dir, &mut processes).inspect_err(|_| {
        if let Err(exited) = processes.check() {
            eprintln!("{exited}");
        }
    })
}

fn scenario(dir: &Path, processes: &mut Processes) -> Result<()> {
    let start = Instant::now();
    let say = |text: &str| println!("[{:5.1}s] {text}", start.elapsed().as_secs_f64());
    for i in 0..8 {
        processes.start(i)?;
    }
    say(&format!("started 8 validator processes: {:?}", processes.pids()));
    let client = Client::open(dir)?;
    let progress = |validators: usize, height: u64| {
        let statuses = client.statuses();
        let tall = |s: &crate::run::Status| s.chains.values().all(|c| c.height >= height);
        statuses.len() == validators && statuses.iter().all(|(_, s)| tall(s))
    };
    wait(LIMIT, || progress(8, 3)).context("the chains did not start")?;
    ensure!(client.statuses().iter().all(|(_, s)| !s.merging), "nothing was requested yet");
    say("both chains are finalizing blocks on their own");

    // Carol owns nothing. Alone, neither chain could accept its half.
    let arbitrage = [
        "move A 100 pool carol",
        "move A 100 carol maker",
        "move B 110 maker carol",
        "move B 105 carol pool",
    ];
    show(&client, "before")?;
    let request = client.merge(&arbitrage, &FeeArgs::least("dave"))?;
    say("requested a merged block");
    say(&client.outcome(&request, LIMIT)?);
    show(&client, "after")?;
    ensure!(client.account(Asset::B, "carol")?.balance == 5, "Carol keeps the difference");
    wait(LIMIT, || client.statuses().iter().all(|(_, s)| !s.merging))
        .context("validators kept their connections to the partner chain")?;
    say("validators dropped their connections to the partner chain");

    for i in 5..8 {
        processes.kill(i);
    }
    say("killed validators 5, 6 and 7, so chain B cannot decide anything");
    let request = client.merge(&arbitrage, &FeeArgs::least("dave"))?;
    let locked = || client.account(Asset::A, "pool").is_ok_and(|a| a.locked);
    wait(LIMIT, locked).context("chain A did not join")?;
    client.transfer(Asset::A, 7, None, "dave", "dave")?;
    wait(LIMIT, || client.account(Asset::A, "dave").is_ok_and(|a| a.nonce == 1))
        .context("a bystander was held up")?;
    say("chain A locked the merge's accounts, and other payments still go through");
    // Chain B cannot decide anything, so only an abort unlocks them.
    let released = || client.account(Asset::A, "pool").is_ok_and(|a| !a.locked);
    wait(LIMIT, released).context("chain A did not abort")?;
    let settled = |v: &crate::run::ChainStatus| v.merges.contains_key(&hex(&request.id()));
    ensure!(!client.views(Asset::A).iter().any(settled), "the merge must stay in line");
    say("chain A aborted the merge by itself and unlocked the accounts. The merge stays in line");
    let brief = FeeArgs { expires_in: 1, ..FeeArgs::least("dave") };
    let result = client.outcome(&client.merge(&arbitrage, &brief)?, LIMIT)?;
    ensure!(result.contains("expired"), "nobody can run this: {result}");
    say("another merge that could only wait for one second expired without paying");

    for i in 5..8 {
        processes.start(i)?;
    }
    say("restarted the three validators from their logs");
    let after = client.outcome(&request, LIMIT)?;
    ensure!(after.contains("took effect"), "the merge must succeed now: {after}");
    say("chain B caught up, and the merge took effect without another request or fee");

    for i in 0..8 {
        processes.kill(i);
    }
    say("killed every validator at once");
    for i in 0..8 {
        processes.start(i)?;
    }
    wait(LIMIT, || client.statuses().len() == 8).context("restart failed")?;
    let request = client.merge(&arbitrage, &FeeArgs::least("dave"))?;
    say("restarted all of them and requested another merged block");
    let result = client.outcome(&request, LIMIT)?;
    ensure!(result.contains("took effect"), "the merge must succeed: {result}");
    say(&result);
    ensure!(client.account(Asset::B, "carol")?.balance == 15, "balances survived the crash");
    show(&client, "at the end")?;
    for asset in [Asset::A, Asset::B] {
        let supply = if asset == Asset::A { 11_412 } else { 1212 };
        for view in client.views(asset) {
            let total: u64 = view.accounts.values().map(|a| a.balance).sum();
            ensure!(total + view.market.fees == supply, "asset {asset:?} was created or destroyed");
        }
    }
    processes.check()?;
    say("done, stopping the validators");
    Ok(())
}

fn merge_halves(dir: &Path, processes: &mut Processes) -> Result<()> {
    let start = Instant::now();
    let say = |text: &str| println!("[{:5.1}s] {text}", start.elapsed().as_secs_f64());
    for i in 0..6 {
        processes.start(i)?;
    }
    let client = Client::open(dir)?;
    let ready = || {
        let statuses = client.statuses();
        statuses.len() == 6 && statuses.iter().all(|(_, s)| s.chains.values().all(|c| c.height > 2))
    };
    wait(LIMIT, ready).context("the chains did not start")?;
    say("started chain A with validators 0 to 3, and chain B with 2 to 5");
    let arbitrage = [
        "move A 100 pool carol",
        "move A 100 carol maker",
        "move B 110 maker carol",
        "move B 105 carol pool",
    ];
    let merge = || -> Result<()> {
        let request = client.merge(&arbitrage, &FeeArgs::least("dave"))?;
        let result = client.outcome(&request, LIMIT)?;
        ensure!(result.contains("took effect"), "the merge must succeed: {result}");
        say(&result);
        Ok(())
    };
    merge()?;

    processes.kill(2);
    say("killed validator 2, one of the two that both chains need for a merge");
    let heights =
        || [Asset::A, Asset::B].map(|c| client.views(c).iter().map(|v| v.merged_height).max());
    let before = heights();
    client.merge(&arbitrage, &FeeArgs::least("dave"))?;
    for asset in [Asset::A, Asset::B] {
        let locked = || client.account(asset, "pool").is_ok_and(|a| a.locked);
        wait(LIMIT, locked).with_context(|| format!("chain {asset:?} did not join"))?;
    }
    say("both chains joined another merge and locked its accounts, but cannot execute it");
    wait(LIMIT, || heights().iter().zip(before).all(|(now, before)| *now > before))
        .context("the chains did not give up")?;
    ensure!(client.account(Asset::B, "carol")?.balance == 5, "nothing may have run");
    say("each chain gave up on it with its own quorum");

    processes.start(2)?;
    wait(LIMIT, || client.statuses().len() == 6).context("restart failed")?;
    say("restarted validator 2");
    merge()?;
    for (asset, supply) in [(Asset::A, 11_412), (Asset::B, 1212)] {
        for view in client.views(asset) {
            let total: u64 = view.accounts.values().map(|a| a.balance).sum();
            ensure!(total + view.market.fees == supply, "asset {asset:?} was created or destroyed");
        }
    }
    processes.check()?;
    say("done, stopping the validators");
    Ok(())
}

fn show(client: &Client, label: &str) -> Result<()> {
    println!("         balances {label}:");
    for user in ["pool", "maker", "carol", "dave"] {
        let [a, b] = [Asset::A, Asset::B].map(|asset| client.account(asset, user));
        println!("           {user:5}  A {:4}  B {:4}", a?.balance, b?.balance);
    }
    Ok(())
}

fn liquidate(dir: &Path, processes: &mut Processes) -> Result<()> {
    let start = Instant::now();
    let say = |text: &str| println!("[{:5.1}s] {text}", start.elapsed().as_secs_f64());
    for i in 0..8 {
        processes.start(i)?;
    }
    let client = Client::open(dir)?;
    let ready = || {
        let statuses = client.statuses();
        statuses.len() == 8 && statuses.iter().all(|(_, s)| s.chains.values().all(|c| c.height > 2))
    };
    wait(LIMIT, ready).context("the chains did not start")?;
    say("chain A has a lending market, and chain B a swap pool with 10000000 A and 8440000 B");
    let supply = supplies(&client)?;

    let run = |steps: &[&str], payer: &str| -> Result<bool> {
        steps.iter().for_each(|step| println!("           {step}"));
        let result = client.outcome(&client.merge(steps, &FeeArgs::least(payer))?, LIMIT)?;
        say(&result);
        Ok(result.contains("took effect"))
    };
    say("the borrower pledges 10000 A, worth 11000 B, and takes a loan");
    ensure!(run(&["borrow A 8000 for 10000 borrower"], "borrower")?, "the loan must work");

    let liquidation = [
        "flash A 8000 searcher",
        "liquidate A 8000 for 10000 borrower searcher",
        "cross A 10000 to B searcher",
        "swap A@B 10000 for 8406 searcher",
        "cross B 8406 to A searcher",
        "require B@A 8300 searcher",
    ];
    say("a searcher asks for a merged block, but the loan is healthy, so only the fee is gone");
    ensure!(!run(&liquidation, "searcher")?, "a healthy loan was liquidated");
    say("the oracle lowers the price, so the collateral is worth only 8400 B");
    ensure!(run(&["price A 0.84 oracle"], "oracle")?, "the price must change");
    say("the searcher tries again");
    ensure!(run(&liquidation, "searcher")?, "the liquidation must work");

    let (borrower, searcher) =
        (client.account(Asset::A, "borrower")?, client.account(Asset::A, "searcher")?);
    ensure!((borrower.debt, borrower.collateral) == (0, 0), "the loan is closed");
    ensure!(searcher.bridged == 406, "the searcher gains 406 B");
    let fees = (100 - searcher.balance, 100 - client.account(Asset::B, "searcher")?.balance);
    ensure!(fees == (24, 20), "both attempts cost 7 A and 5 B, and the key 10 each, not {fees:?}");
    say("the treasurer of chain A takes out the fees, including the 12 A that this costs");
    ensure!(run(&["withdraw A 63 treasurer"], "treasurer")?, "the withdrawal must work");
    ensure!(client.account(Asset::A, "treasurer")?.balance == 63, "the treasurer has the fees");
    ensure!(supplies(&client)? == supply, "assets were created or destroyed");
    client.print_status(Some(1))?;
    processes.check()?;
    say(
        "the loan is repaid. The searcher gained 406 B, and paid 24 A and 20 B for two attempts and its key. Stopping the validators",
    );
    Ok(())
}

/// Then trades with the same pool by an ordinary transaction.
fn liquidate_and_swap(dir: &Path, processes: &mut Processes) -> Result<()> {
    liquidate(dir, processes)?;
    let client = Client::open(dir)?;
    let supply = supplies(&client)?;
    let number = |hex: &str| u64::from_str_radix(&hex[48..64], 16).context("not a number");
    let reserves = client.view("evm B market 0 100000 75172a8b searcher")?.output;
    ensure!(number(&reserves)? == 8_440_000 - 8406, "the contract saw the merge: {reserves}");
    println!("The contract on chain B has 8431594 B. The searcher sells it 50 more:");
    let sale = format!("evm B market 50 100000 bf72d917{:064x} searcher", 59);
    println!("           {sale}");
    let result = client.outcome(&client.merge(&[sale], &FeeArgs::least("searcher"))?, LIMIT)?;
    println!("{result}");
    ensure!(result.contains("took effect"), "the sale must work");
    ensure!(client.account(Asset::B, "searcher")?.bridged == 59, "for 59 A");
    ensure!(supplies(&client)? == supply, "assets were created or destroyed");
    processes.check()
}

/// How much of assets A and B exists. Fails if the chains disagree about what crossed over.
fn supplies(client: &Client) -> Result<[u64; 2]> {
    let view = |asset| {
        let views = client.views(asset);
        views.into_iter().max_by_key(|v| v.height).context("no validator answered")
    };
    let views = [view(Asset::A)?, view(Asset::B)?];
    let mut supply = [0; 2];
    for home in 0..2 {
        let (own, partner) = (&views[home], &views[1 - home]);
        let there: u64 = partner.accounts.values().map(|a| a.bridged).sum();
        let abroad = there + partner.market.reserves[home] + partner.market.cash;
        ensure!(abroad == own.market.abroad, "the chains disagree about what crossed over");
        let here: u64 = own.accounts.values().map(|a| a.balance + a.collateral).sum();
        supply[home] = here + own.market.reserves[home] + own.market.fees + abroad;
    }
    Ok(supply)
}
