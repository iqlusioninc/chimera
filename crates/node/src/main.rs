//! Runs Chimera validators as separate processes, and talks to them.
use anyhow::Result;
use clap::{Parser, Subcommand};
use std::path::PathBuf;

mod client;
mod config;
mod demo;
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
        /// Receiving user.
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
        #[arg(required = true)]
        ops: Vec<String>,
        #[command(flatten)]
        fee: client::FeeArgs,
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
    /// Start a network of processes, and liquidate a loan on one chain with a swap on the other.
    Liquidation {
        /// Directory for the network. It must not exist. Defaults to a new temporary directory.
        #[arg(long)]
        dir: Option<PathBuf>,
        /// First port to use.
        #[arg(long, default_value_t = 9400)]
        port: u16,
    },
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Init { dir, shape } => {
            config::init(&dir, &shape)?;
            println!("Created {}", dir.display());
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
        Command::Demo { dir, port } => demo::demo(dir, port),
        Command::Liquidation { dir, port } => demo::liquidation(dir, port),
    }
}
