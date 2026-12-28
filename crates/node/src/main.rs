//! Runs Chimera validators as separate processes, and talks to them.
use anyhow::{Context as _, Result};
use clap::{Parser, Subcommand};
use std::path::PathBuf;

mod client;
mod config;
mod demo;
mod rpc;
mod run;

#[derive(Parser)]
#[command(version, about = "Independent chains that produce merged blocks on request")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Create keys and configuration for a network on this machine.
    Init {
        /// Directory to create.
        #[arg(long)]
        dir: PathBuf,
        #[command(flatten)]
        shape: config::Shape,
    },
    /// Run one validator until it is stopped.
    Run {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// Which validator to run.
        #[arg(long)]
        index: usize,
        /// Address to listen on for peers, if different from the published one.
        #[arg(long)]
        listen: Option<std::net::SocketAddr>,
    },
    /// Show what every validator reports.
    Status {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
    },
    /// Pay from one user to another within a chain.
    Transfer {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// Asset, A or B, which is also the chain.
        asset: client::AssetArg,
        /// Amount.
        amount: u64,
        /// Paying user.
        from: String,
        /// Receiving user, or the address of an Ethereum wallet.
        to: String,
        /// Fee for the chain, without what it charges for a new key. By default, the least it accepts. When blocks are full, higher fees go
        /// first.
        #[arg(long)]
        fee: Option<u64>,
    },
    /// Run a program and wait for the result. If it needs both chains, they produce a merged block.
    Merge {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// Steps in order. "A" is a chain or its asset, and "B@A" is asset B on chain A:
        ///
        /// "move A 100 pool carol", "require B@A 10 maker", "cross A 100 to B maker",
        /// "swap A@B 100 for 84 maker", "flash A 80 maker", "borrow A 80 for 100 dave",
        /// "repay A 80 for 100 dave", "liquidate A 80 for 100 dave maker", "price A 0.84 oracle",
        /// "withdraw A 20 treasurer"
        ///
        /// On a chain with an EVM, "evm B market 10 100000 bf72d917 dave" sends 10 B from Dave to a contract,
        /// with at most 100000 gas and this input. That has to be the only step. Instead of "market", it takes a
        /// user, an address, or "new" to create a contract.
        ///
        /// In a merge, "call B 0x... 10 100000 bf72d917 dave" does the same as "evm", and can stand between other steps. It
        /// needs everything that the contract uses, from `--simulate` or `--uses`.
        ///
        /// "{3}" stands for the result of step 3, as an amount or within the input of a call. Payments result in their
        /// amount, swaps in what they pay out, and "require" in the whole balance. "{3.1}" is the second word of what a
        /// call returns.
        ///
        /// "0x...@A" is the account on chain B of a wallet or contract of chain A. It needs no key there, because
        /// its owner agrees on chain A.
        ///
        /// "transit" is an account of nobody, for assets on their way between two steps. A program has to leave it as it
        /// was. "ALL" as an amount takes everything that the program put there.
        #[arg(required = true)]
        ops: Vec<String>,
        #[command(flatten)]
        fee: client::FeeArgs,
    },
    /// Write a program for a merged block that a wallet or contract takes part in, but do not send it.
    ///
    /// Prints what they have to pass to `request` of the system contract, and the program's id. If others have to
    /// agree, too, sign it afterwards.
    Program {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// Steps in order, see `merge --help`. Name wallets and contracts by their address with "0x", such as in
        /// "cross B 100 to A 0x... transit".
        #[arg(required = true)]
        ops: Vec<String>,
        #[command(flatten)]
        fee: client::FeeArgs,
    },
    /// Run a program for a merged block on the last state of both chains, without sending it.
    ///
    /// Shows what each step returns, and what the calls use, in the form that `--uses` takes.
    Simulate {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// Steps in order, see `merge --help`.
        #[arg(required = true)]
        ops: Vec<String>,
        #[command(flatten)]
        fee: client::FeeArgs,
    },
    /// Sign what `program` printed for all users in the directory, once everyone else agreed on chain.
    Sign {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// The program in hex.
        program: String,
    },
    /// Show what a transaction would return on a chain with an EVM, without sending it.
    View {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// Like in `merge`: "evm B market 0 100000 75172a8b dave".
        step: String,
    },
    /// Show a user's address in an EVM.
    Address {
        /// Network directory.
        #[arg(long)]
        dir: PathBuf,
        /// The user, or "market".
        user: String,
    },
    /// Start a network of processes, merge, kill validators, and recover.
    Demo {
        /// Directory for the network. It must not exist. Defaults to a new temporary directory.
        #[arg(long)]
        dir: Option<PathBuf>,
        /// First port to use.
        #[arg(long, default_value_t = 9400)]
        port: u16,
    },
    /// Start a network of processes whose chains share only half of their validators. They merge, and give up when
    /// a shared validator is missing.
    Halves {
        /// Directory for the network. It must not exist. Defaults to a new temporary directory.
        #[arg(long)]
        dir: Option<PathBuf>,
        /// First port to use.
        #[arg(long, default_value_t = 9400)]
        port: u16,
    },
    /// Start a network of processes, and liquidate a loan on one chain with a swap on the other.
    Liquidation {
        /// Directory for the network. It must not exist. Defaults to a new temporary directory.
        #[arg(long)]
        dir: Option<PathBuf>,
        /// First port to use.
        #[arg(long, default_value_t = 9400)]
        port: u16,
        /// Chain B keeps its state in an EVM, and the pool is a contract there.
        #[arg(long)]
        evm: bool,
    },
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Init { dir, shape } => {
            config::init(&dir, &shape)?;
            println!("Created {}", dir.display());
            config::Network::load(&dir)?.print_wallets();
            println!(
                "Start each validator with: chimera-node run --dir {} --index N",
                dir.display()
            );
            Ok(())
        }
        Command::Run { dir, index, listen } => run::run(&dir, index, listen),
        Command::Status { dir } => client::Client::open(&dir)?.print_status(None),
        Command::Transfer { dir, asset, amount, from, to, fee } => {
            client::Client::open(&dir)?.transfer(asset.0, amount, fee, &from, &to)
        }
        Command::Merge { dir, ops, fee } => {
            let client = client::Client::open(&dir)?;
            let request = client.merge(&ops, &fee)?;
            println!("{}", client.outcome(&request, std::time::Duration::from_secs(120))?);
            Ok(())
        }
        Command::Program { dir, ops, fee } => {
            let request = client::Client::open(&dir)?.program(&ops, &fee)?;
            anyhow::ensure!(
                request.merges(),
                "only programs that touch both chains can be asked for"
            );
            println!("0x{}", commonware_formatting::hex(&request.program()));
            println!("0x{}", commonware_formatting::hex(&request.id()));
            Ok(())
        }
        Command::Simulate { dir, ops, fee } => {
            client::Client::open(&dir)?.print_simulation(&ops, &fee)
        }
        Command::Sign { dir, program } => {
            let program = commonware_formatting::from_hex(program.trim_start_matches("0x"));
            let request = program.and_then(|x| chimera_merge::tx::Request::parse_program(&x));
            let client = client::Client::open(&dir)?;
            let request = client.submit(request.context("not a program")?)?;
            println!("{}", client.outcome(&request, std::time::Duration::from_secs(120))?);
            Ok(())
        }
        Command::View { dir, step } => {
            let result = client::Client::open(&dir)?.view(&step)?;
            let verdict = if result.ran { "returns" } else { "fails with" };
            println!("It {verdict} {:?} and uses {} gas.", result.output, result.gas);
            Ok(())
        }
        Command::Address { dir, user } => {
            println!(
                "{}",
                commonware_formatting::hex(&client::Client::open(&dir)?.address(&user)?)
            );
            Ok(())
        }
        Command::Demo { dir, port } => demo::demo(dir, port),
        Command::Halves { dir, port } => demo::halves(dir, port),
        Command::Liquidation { dir, port, evm } => demo::liquidation(dir, port, evm),
    }
}
