//! Starts validator processes, merges, kills some of them, and checks the results.
use crate::{
    client::{Client, wait},
    config::{self, Shape, validator_dir},
};
use anyhow::{Context as _, Result, ensure};
use chimera_merge::tx::Asset;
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

/// Runs the scenario in `dir`.
pub fn demo(dir: Option<PathBuf>, port: u16) -> Result<()> {
    let dir = dir.unwrap_or_else(|| {
        std::env::temp_dir().join(format!("chimera-demo-{}", std::process::id()))
    });
    config::init(&dir, &Shape { only_a: 1, shared: 6, only_b: 1, port })?;
    println!("Network files and logs: {}", dir.display());
    let mut processes = Processes { dir: dir.clone(), children: (0..8).map(|_| None).collect() };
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
    let request = client.merge(&arbitrage)?;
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
    let request = client.merge(&arbitrage)?;
    let locked = || client.account(Asset::A, "pool").is_ok_and(|a| a.locked);
    wait(LIMIT, locked).context("chain A did not join")?;
    client.transfer(Asset::A, 7, "dave", "dave")?;
    wait(LIMIT, || client.account(Asset::A, "dave").is_ok_and(|a| a.nonce == 1))
        .context("a bystander was held up")?;
    say("chain A locked the merge's accounts, and other payments still go through");
    let released = || {
        client.views(Asset::A).iter().all(|v| v.merges.get(&request) == Some(&false))
            && client.account(Asset::A, "pool").is_ok_and(|a| !a.locked)
    };
    wait(LIMIT, released).context("chain A did not abort")?;
    say("chain A aborted the merge by itself and unlocked the accounts");

    for i in 5..8 {
        processes.start(i)?;
    }
    say("restarted the three validators from their logs");
    let after = client.outcome(&request, LIMIT)?;
    ensure!(after.contains("no effect"), "chain B must agree on the abort");
    say("chain B caught up and agrees");

    for i in 0..8 {
        processes.kill(i);
    }
    say("killed every validator at once");
    for i in 0..8 {
        processes.start(i)?;
    }
    wait(LIMIT, || client.statuses().len() == 8).context("restart failed")?;
    let request = client.merge(&arbitrage)?;
    say("restarted all of them and requested another merged block");
    let result = client.outcome(&request, LIMIT)?;
    ensure!(result.contains("took effect"), "the merge must succeed: {result}");
    say(&result);
    ensure!(client.account(Asset::B, "carol")?.balance == 10, "balances survived the crash");
    show(&client, "at the end")?;
    for asset in [Asset::A, Asset::B] {
        let supply = if asset == Asset::A { 1050 } else { 1000 };
        for view in client.views(asset) {
            let total: u64 = view.accounts.values().map(|a| a.balance).sum();
            ensure!(total == supply, "asset {asset:?} was created or destroyed");
        }
    }
    processes.check()?;
    say("done, stopping the validators");
    Ok(())
}

fn show(client: &Client, label: &str) -> Result<()> {
    println!("         balances {label}:");
    for user in client.users.keys() {
        let [a, b] = [Asset::A, Asset::B].map(|asset| client.account(asset, user));
        println!("           {user:5}  A {:4}  B {:4}", a?.balance, b?.balance);
    }
    Ok(())
}
