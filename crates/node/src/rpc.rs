//! Ethereum's JSON-RPC API, so that ordinary wallets and tools can use a chain that has an EVM.
//!
//! Every block here is final, so "latest", "safe" and "finalized" are the same. A validator only has the
//! accounts after the last block, and remembers some thousand recent blocks and their transactions.
use axum::{
    Json,
    extract::{Path, State},
    http::{HeaderName, StatusCode},
};
use chimera_merge::{
    base::Base,
    eth::{AccessList, Origin, PastBlock, Pool, Transaction},
    evm::{Address, BLOCK_GAS, Call, Done, Evm, FEES, Log, address},
    state,
    tx::UserId,
    validator::Validator,
};
use commonware_cryptography::sha256::Digest;
use commonware_formatting::{from_hex, hex};
use revm::primitives::keccak256;
use serde_json::{Value, json};
use std::sync::Arc;

/// Most calls in one request.
const MAX_BATCH: usize = 100;
/// How many blocks back a call may name and still get an answer for the last block. Wallets name the
/// last block that they have seen, and new ones come several times a second.
const RECENT: u64 = 256;
/// Most blocks that a question about fees can cover.
const MAX_FEE_BLOCKS: u64 = 1024;
/// Most events in an answer.
const MAX_LOGS: usize = 10_000;

/// An error, with the numbers and words that wallets know.
struct Failure {
    code: i64,
    message: String,
    data: Option<String>,
}

fn failure(code: i64, message: impl Into<String>) -> Failure {
    Failure { code, message: message.into(), data: None }
}

fn invalid(message: &str) -> Failure {
    failure(-32602, message)
}

type Answer = Result<Value, Failure>;

/// Lets web pages ask. All of this is public, and nothing here acts for anyone without a signature.
type Cors = [(HeaderName, &'static str); 3];

fn cors() -> Cors {
    use axum::http::header;
    [
        (header::ACCESS_CONTROL_ALLOW_ORIGIN, "*"),
        (header::ACCESS_CONTROL_ALLOW_METHODS, "POST"),
        (header::ACCESS_CONTROL_ALLOW_HEADERS, "content-type"),
    ]
}

/// Answers a browser that asks whether it may ask.
pub async fn preflight() -> (StatusCode, Cors) {
    (StatusCode::NO_CONTENT, cors())
}

/// Answers one call or several.
pub async fn serve(
    State(validator): State<Arc<Validator>>,
    Path(chain): Path<String>,
    body: String,
) -> Result<(Cors, Json<Value>), StatusCode> {
    let index = crate::config::index(&chain).map_err(|_| StatusCode::NOT_FOUND)?;
    let base = validator.bases[index].as_ref().ok_or(StatusCode::NOT_FOUND)?;
    base.finalized().evm.as_ref().ok_or(StatusCode::NOT_FOUND)?;
    // Calls can take as long as a whole block.
    let reply = tokio::task::block_in_place(|| match serde_json::from_str(&body) {
        Ok(Value::Array(calls)) if (1..=MAX_BATCH).contains(&calls.len()) => {
            calls.iter().map(|call| answer(base, call)).collect()
        }
        Ok(Value::Array(_)) => report(&Value::Null, Err(failure(-32600, "invalid batch"))),
        Ok(call) => answer(base, &call),
        Err(_) => report(&Value::Null, Err(failure(-32700, "parse error"))),
    });
    Ok((cors(), Json(reply)))
}

fn report(id: &Value, answer: Answer) -> Value {
    match answer {
        Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
        Err(Failure { code, message, data }) => {
            let mut error = json!({ "code": code, "message": message });
            if let Some(data) = data {
                error["data"] = data.into();
            }
            json!({ "jsonrpc": "2.0", "id": id, "error": error })
        }
    }
}

fn answer(base: &Base, call: &Value) -> Value {
    let id = call.get("id").unwrap_or(&Value::Null);
    let Some(method) = call.get("method").and_then(Value::as_str) else {
        return report(id, Err(failure(-32600, "invalid request")));
    };
    let none = Vec::new();
    let params = match call.get("params") {
        Some(Value::Array(params)) => params,
        None | Some(Value::Null) => &none,
        Some(_) => return report(id, Err(invalid("params must be a list"))),
    };
    let state = base.finalized();
    let evm = state.evm.as_ref().expect("checked, and never changes");
    report(id, Chain { base, state: &state, evm }.answer(method, params))
}

/// A number the way Ethereum writes it.
fn quantity(number: impl Into<u128>) -> Value {
    format!("{:#x}", number.into()).into()
}

fn bytes(data: &[u8]) -> String {
    format!("0x{}", hex(data))
}

fn read_bytes(value: &Value) -> Result<Vec<u8>, Failure> {
    let text = value.as_str().and_then(|text| text.strip_prefix("0x"));
    let text = text.ok_or_else(|| invalid("expected hex that starts with 0x"))?;
    from_hex(text).ok_or_else(|| invalid("invalid hex"))
}

fn read_exact<const N: usize>(value: &Value) -> Result<[u8; N], Failure> {
    read_bytes(value)?.try_into().map_err(|_| invalid(&format!("expected {N} bytes of hex")))
}

fn read_number(value: &Value) -> Result<u128, Failure> {
    let digits = value.as_str().and_then(|text| text.strip_prefix("0x"));
    let number = digits.and_then(|digits| u128::from_str_radix(digits, 16).ok());
    number.ok_or_else(|| invalid("expected a number in hex that starts with 0x"))
}

fn read_u64(value: &Value) -> Result<u64, Failure> {
    read_number(value)?.try_into().map_err(|_| invalid("the number is too large"))
}

fn param(params: &[Value], index: usize) -> Result<&Value, Failure> {
    let value = params.get(index).filter(|value| !value.is_null());
    value.ok_or_else(|| invalid(&format!("missing value for parameter {}", index + 1)))
}

/// The field of an object, unless it is missing or null.
fn field<'a>(object: &'a Value, name: &str) -> Option<&'a Value> {
    object.get(name).filter(|value| !value.is_null())
}

/// Lets others rule out quickly that there are events with some address or topic.
fn bloom<'a>(logs: impl Iterator<Item = &'a Log>) -> String {
    let mut bloom = [0u8; 256];
    let words = logs.flat_map(|log| {
        std::iter::once(&log.address[..]).chain(log.topics.iter().map(|topic| &topic[..]))
    });
    for word in words {
        let hash = keccak256(word);
        for pair in hash[..6].chunks(2) {
            let bit = usize::from(u16::from_be_bytes([pair[0], pair[1]])) % 2048;
            bloom[255 - bit / 8] |= 1 << (bit % 8);
        }
    }
    bytes(&bloom)
}

/// The chain and its accounts after the last block.
struct Chain<'a> {
    base: &'a Base,
    state: &'a state::State,
    evm: &'a Evm,
}

impl Chain<'_> {
    fn answer(&self, method: &str, params: &[Value]) -> Answer {
        let price = self.evm.rules.gas_price;
        Ok(match method {
            "web3_clientVersion" => concat!("chimera/", env!("CARGO_PKG_VERSION")).into(),
            "web3_sha3" => bytes(keccak256(read_bytes(param(params, 0)?)?).as_slice()).into(),
            "net_version" => self.evm.rules.chain_id.to_string().into(),
            "net_listening" => true.into(),
            "eth_chainId" => quantity(self.evm.rules.chain_id),
            "eth_syncing" => false.into(),
            "eth_accounts" => json!([]),
            "eth_blockNumber" => quantity(self.state.height),
            "eth_gasPrice" => quantity(price),
            // The chain's price is enough unless blocks are full.
            "eth_maxPriorityFeePerGas" => quantity(0u64),
            "eth_feeHistory" => self.fee_history(params)?,
            "eth_getBalance" => {
                let account = self.account(params, 1)?;
                quantity(self.evm.balance(&account))
            }
            "eth_getCode" => {
                let account = self.account(params, 1)?;
                bytes(self.evm.code(&account).map_or(&[], |code| code)).into()
            }
            "eth_getStorageAt" => {
                let account = self.account(params, 2)?;
                // Some tools leave out leading zeros.
                let digits = param(params, 1)?.as_str().and_then(|text| text.strip_prefix("0x"));
                let place = digits.and_then(|digits| from_hex(&format!("{digits:0>64}")));
                let place = place.and_then(|place| place.try_into().ok());
                let place = place.ok_or_else(|| invalid("expected a place in storage"))?;
                bytes(&self.evm.storage(&account, &place)).into()
            }
            "eth_getTransactionCount" => {
                let account = self.account(params, 1)?;
                let pending = params.get(1).and_then(Value::as_str) == Some("pending");
                // Transactions only leave the pool once the accounts are up to date. So look at those later.
                let waiting = |pool: &Pool| {
                    let state = self.base.finalized();
                    pool.next(account, state.evm.as_ref().map_or(0, |evm| evm.nonce(&account)))
                };
                let next = || self.evm.nonce(&account);
                quantity(if pending { self.base.with_pool(waiting) } else { next() })
            }
            "eth_call" => {
                self.latest(params.get(1))?;
                let (ran, _, output) = self.run(&self.call(param(params, 0)?)?)?;
                if !ran {
                    return Err(reverted(&output));
                }
                bytes(&output).into()
            }
            "eth_estimateGas" => self.estimate(params)?,
            "eth_sendRawTransaction" => {
                let raw = read_bytes(param(params, 0)?)?;
                let tx = Transaction::parse(raw.into()).map_err(|e| failure(-32000, e))?;
                let hash = self.base.ethereum(tx).map_err(|e| failure(-32000, e))?;
                bytes(&hash).into()
            }
            "eth_getTransactionByHash" => self.transaction(&read_digest(params)?),
            "eth_getTransactionReceipt" => {
                let id = read_digest(params)?;
                self.base.with_past(|past| {
                    past.transaction(&id).map_or(Value::Null, |(block, i)| receipt(block, i))
                })
            }
            "eth_getBlockReceipts" => self.block(params)?.map_or(Value::Null, |block| {
                (0..block.transactions.len()).map(|i| receipt(&block, i)).collect()
            }),
            "eth_getBlockByNumber" | "eth_getBlockByHash" => {
                let full = params.get(1).and_then(Value::as_bool).unwrap_or(false);
                self.block(params)?.map_or(Value::Null, |block| self.describe(&block, full))
            }
            "eth_getBlockTransactionCountByNumber" | "eth_getBlockTransactionCountByHash" => self
                .block(params)?
                .map_or(Value::Null, |block| quantity(block.transactions.len() as u64)),
            "eth_getTransactionByBlockNumberAndIndex" | "eth_getTransactionByBlockHashAndIndex" => {
                let index = read_u64(param(params, 1)?)? as usize;
                let block = self.block(params)?.filter(|b| index < b.transactions.len());
                block.map_or(Value::Null, |block| self.settled(&block, index))
            }
            "eth_getLogs" => self.logs(param(params, 0)?)?,
            _ => {
                let message = format!("the method {method} does not exist or is not available");
                return Err(failure(-32601, message));
            }
        })
    }

    /// The account in the first parameter, if the one at `tag` names a block that this can answer for.
    fn account(&self, params: &[Value], tag: usize) -> Result<Address, Failure> {
        self.latest(params.get(tag))?;
        read_exact(param(params, 0)?)
    }

    /// The height that a tag or a number stands for.
    fn height(&self, tag: Option<&Value>) -> Result<u64, Failure> {
        match tag {
            None | Some(Value::Null) => Ok(self.state.height),
            Some(tag) => match tag.as_str() {
                Some("latest" | "pending" | "safe" | "finalized") => Ok(self.state.height),
                Some("earliest") => Ok(0),
                _ => read_u64(tag),
            },
        }
    }

    /// Fails unless the block is one of the last few, because older accounts are gone.
    fn latest(&self, tag: Option<&Value>) -> Result<(), Failure> {
        let height = match tag.filter(|tag| tag.is_object()) {
            Some(tag) => match (field(tag, "blockNumber"), field(tag, "blockHash")) {
                (Some(number), _) => self.height(Some(number))?,
                (_, Some(hash)) => {
                    let digest = Digest::from(read_exact::<32>(hash)?);
                    let height = self.base.with_past(|past| past.find(&digest).map(|b| b.height));
                    height.ok_or_else(|| failure(-32000, "header not found"))?
                }
                _ => return Err(invalid("expected blockNumber or blockHash")),
            },
            None => self.height(tag)?,
        };
        if height > self.state.height {
            return Err(failure(-32000, "header not found"));
        }
        if self.state.height - height > RECENT {
            let message = "missing trie node: only the accounts after the last block are available";
            return Err(failure(-32000, message));
        }
        Ok(())
    }

    /// The block that the first parameter names by its height, a tag, or its hash.
    fn block(&self, params: &[Value]) -> Result<Option<Arc<PastBlock>>, Failure> {
        let tag = param(params, 0)?;
        if tag.as_str().is_some_and(|tag| tag.len() == 66) {
            let digest = Digest::from(read_exact::<32>(tag)?);
            return Ok(self.base.with_past(|past| past.find(&digest).cloned()));
        }
        let height = self.height(Some(tag))?;
        Ok(self.base.with_past(|past| past.block(height).cloned()))
    }

    /// Reads what `eth_call` and `eth_estimateGas` take. A missing sender is address zero.
    fn call(&self, call: &Value) -> Result<Call, Failure> {
        let from = field(call, "from").map(read_exact).transpose()?.unwrap_or_default();
        let data = field(call, "input").or(field(call, "data")).map(read_bytes).transpose()?;
        let value = field(call, "value").map(read_number).transpose()?.unwrap_or(0);
        let value = value.try_into().map_err(|_| poor())?;
        let gas = field(call, "gas").map(read_number).transpose()?;
        let mut access = AccessList::new();
        for entry in field(call, "accessList").and_then(Value::as_array).into_iter().flatten() {
            let places =
                field(entry, "storageKeys").and_then(Value::as_array).into_iter().flatten();
            let places = places.map(read_exact).collect::<Result<_, _>>()?;
            access.push((read_exact(entry.get("address").unwrap_or(&Value::Null))?, places));
        }
        Ok(Call {
            from: UserId::wallet(from),
            to: field(call, "to").map(read_exact).transpose()?,
            value,
            gas: gas.map_or(BLOCK_GAS, |gas| gas.min(BLOCK_GAS.into()) as u64),
            data: data.unwrap_or_default().into(),
            access,
        })
    }

    /// Whether the call would succeed after the last block, the gas it uses, and its output.
    fn run(&self, call: &Call) -> Result<(bool, u64, Vec<u8>), Failure> {
        if call.value > self.evm.balance(&address(&call.from)) {
            return Err(poor());
        }
        let done = self.evm.view(call, self.state.height, self.state.time);
        let (receipt, output) = done.ok_or_else(|| failure(-32000, "intrinsic gas too low"))?;
        Ok((receipt.ran, receipt.gas, output.to_vec()))
    }

    /// Least gas limit with which a transaction succeeds, or a little more. It can need more than it uses.
    fn estimate(&self, params: &[Value]) -> Answer {
        self.latest(params.get(1))?;
        let mut call = self.call(param(params, 0)?)?;
        let (ran, used, output) = self.run(&call)?;
        if !ran {
            return Err(reverted(&output));
        }
        let (mut low, mut high) = (used.saturating_sub(1), call.gas);
        // Mostly this is enough: calls keep a 64th of the gas, and refunds come at the end.
        let mut guess = used + used / 32 + 2300;
        if used == 21_000 {
            guess = used; // A payment.
        }
        while high - low > 1 && (high - low) * 100 > high {
            call.gas = guess.clamp(low + 1, high - 1);
            let enough = self.run(&call).is_ok_and(|(ran, ..)| ran);
            *(if enough { &mut high } else { &mut low }) = call.gas;
            guess = low + (high - low) / 2;
        }
        Ok(quantity(high))
    }

    fn fee_history(&self, params: &[Value]) -> Answer {
        let count = param(params, 0)?;
        let count = count.as_u64().map_or_else(|| read_u64(count), Ok)?;
        let newest = self.height(params.get(1))?;
        if newest > self.state.height {
            return Err(failure(-32000, "request beyond head block"));
        }
        let count = count.min(MAX_FEE_BLOCKS).min(newest + 1);
        let oldest = newest + 1 - count;
        let asks = quantity(self.evm.rules.gas_price);
        let ratios: Vec<f64> = self.base.with_past(|past| {
            let used = |height| past.block(height).map_or(0, |block| gas(block));
            (oldest..=newest).map(|height| used(height) as f64 / BLOCK_GAS as f64).collect()
        });
        let mut history = json!({
            "oldestBlock": quantity(oldest),
            "baseFeePerGas": vec![asks; count as usize + 1],
            "gasUsedRatio": ratios,
        });
        if let Some(percentiles) = params.get(2).and_then(Value::as_array) {
            let none = vec![quantity(0u64); percentiles.len()];
            history["reward"] = vec![none; count as usize].into();
        }
        Ok(history)
    }

    /// A transaction in a block, or one that waits.
    fn transaction(&self, id: &Digest) -> Value {
        // It may get into a block meanwhile, so look there last.
        let waiting = self.base.with_pool(|pool| {
            let waiting = pool.iter().find(|(_, tx)| tx.hash == *id);
            waiting.map_or(Value::Null, |(from, tx)| {
                let asks = self.evm.rules.gas_price;
                signed(tx, &from, tx.price(asks).unwrap_or(asks))
            })
        });
        let place = self.base.with_past(|past| past.transaction(id).map(|(b, i)| (b.clone(), i)));
        place.map_or(waiting, |(block, index)| self.settled(&block, index))
    }

    fn settled(&self, block: &PastBlock, index: usize) -> Value {
        let (origin, done) = &block.transactions[index];
        let mut tx = match origin {
            Origin::Wallet(tx) => signed(tx, &done.from, done.price),
            Origin::Program(call) | Origin::Chain(call) => {
                program(call, done, self.evm.rules.chain_id)
            }
        };
        tx["blockHash"] = bytes(&block.digest).into();
        tx["blockNumber"] = quantity(block.height);
        tx["transactionIndex"] = quantity(index as u64);
        tx
    }

    fn describe(&self, block: &PastBlock, full: bool) -> Value {
        let zero = bytes(&[0; 32]);
        let transactions: Vec<Value> = if full {
            (0..block.transactions.len()).map(|i| self.settled(block, i)).collect()
        } else {
            block.transactions.iter().map(|(_, done)| bytes(&done.id).into()).collect()
        };
        json!({
            "number": quantity(block.height),
            "hash": bytes(&block.digest),
            "parentHash": bytes(&block.parent),
            "timestamp": quantity(block.time / 1000),
            "miner": bytes(&FEES),
            "gasLimit": quantity(BLOCK_GAS),
            "gasUsed": quantity(gas(block)),
            "baseFeePerGas": quantity(self.evm.rules.gas_price),
            "size": quantity(block.size as u64),
            "logsBloom": bloom(block.transactions.iter().flat_map(|(_, done)| &done.logs)),
            "transactions": transactions,
            "uncles": [],
            "nonce": bytes(&[0; 8]),
            "difficulty": quantity(0u64),
            "totalDifficulty": quantity(0u64),
            "extraData": "0x",
            // This chain has no such trees. Its own block hash covers all of it.
            "mixHash": zero,
            "sha3Uncles": zero,
            "stateRoot": zero,
            "transactionsRoot": zero,
            "receiptsRoot": zero,
        })
    }

    fn logs(&self, filter: &Value) -> Answer {
        let addresses: Option<Vec<Address>> = match field(filter, "address") {
            None => None,
            Some(Value::Array(list)) => {
                Some(list.iter().map(read_exact).collect::<Result<_, _>>()?)
            }
            Some(address) => Some(vec![read_exact(address)?]),
        };
        let mut topics: Vec<Option<Vec<[u8; 32]>>> = Vec::new();
        for topic in field(filter, "topics").and_then(Value::as_array).into_iter().flatten() {
            topics.push(match topic {
                Value::Null => None,
                Value::Array(list) if list.is_empty() => None,
                Value::Array(list) => Some(list.iter().map(read_exact).collect::<Result<_, _>>()?),
                topic => Some(vec![read_exact(topic)?]),
            });
        }
        let matches = |log: &Log| {
            addresses.as_ref().is_none_or(|list| list.is_empty() || list.contains(&log.address))
                && log.topics.len() >= topics.len()
                && topics.iter().zip(&log.topics).all(|(wanted, topic)| {
                    wanted.as_ref().is_none_or(|wanted| wanted.contains(topic))
                })
        };
        self.base.with_past(|past| {
            let (first, last) = if let Some(hash) = field(filter, "blockHash") {
                let digest = Digest::from(read_exact::<32>(hash)?);
                let block = past.find(&digest);
                let height = block.ok_or_else(|| failure(-32000, "unknown block"))?.height;
                (height, height)
            } else {
                let first = self.height(field(filter, "fromBlock"))?;
                (first, self.height(field(filter, "toBlock"))?.min(self.state.height))
            };
            // An incomplete answer would look like there was nothing. There is no block 0.
            let since = past.since().unwrap_or(self.state.height + 1);
            if first.max(1) < since && first <= last {
                let message = format!("this validator only remembers blocks since {since}");
                return Err(failure(-32000, message));
            }
            let mut found = Vec::new();
            for block in (first..=last).filter_map(|height| past.block(height)) {
                found.extend(events(block).filter(|(_, log, _)| matches(log)).map(|x| x.2));
                if found.len() > MAX_LOGS {
                    let message = format!("query returned more than {MAX_LOGS} results");
                    return Err(failure(-32005, message));
                }
            }
            Ok(found.into())
        })
    }
}

fn read_digest(params: &[Value]) -> Result<Digest, Failure> {
    Ok(Digest::from(read_exact::<32>(param(params, 0)?)?))
}

fn poor() -> Failure {
    failure(-32000, "insufficient funds for gas * price + value")
}

/// A failed call, with the message that Solidity puts in its output.
fn reverted(output: &[u8]) -> Failure {
    let reason = output.strip_prefix(&[0x08, 0xc3, 0x79, 0xa0]).and_then(|words| {
        let length = usize::from_str_radix(&hex(words.get(56..64)?), 16).ok()?;
        String::from_utf8(words.get(64..64usize.checked_add(length)?)?.to_vec()).ok()
    });
    let message =
        reason.map_or("execution reverted".into(), |r| format!("execution reverted: {r}"));
    Failure { code: 3, message, data: Some(bytes(output)) }
}

/// Gas that the block's transactions used.
fn gas(block: &PastBlock) -> u64 {
    block.transactions.iter().map(|(_, done)| done.receipt.gas).sum()
}

fn destination(to: Option<Address>) -> Value {
    to.map_or(Value::Null, |to| bytes(&to).into())
}

/// A wallet's transaction, as if it was not in a block.
fn signed(tx: &Transaction, from: &Address, price: u64) -> Value {
    let v = if tx.kind > 0 { 0 } else { 35 + 2 * u128::from(tx.chain_id) } + u128::from(tx.parity);
    let number = |half: &[u8; 32]| {
        let digits = hex(half);
        let digits = digits.trim_start_matches('0');
        format!("0x{}", if digits.is_empty() { "0" } else { digits })
    };
    let mut json = json!({
        "hash": bytes(&tx.hash),
        "type": quantity(tx.kind),
        "chainId": quantity(tx.chain_id),
        "nonce": quantity(tx.nonce),
        "from": bytes(from),
        "to": destination(tx.to),
        "value": quantity(tx.value),
        "gas": quantity(tx.gas),
        "gasPrice": quantity(price),
        "input": bytes(&tx.data),
        "v": quantity(v),
        "r": number(&tx.r),
        "s": number(&tx.s),
        "blockHash": null,
        "blockNumber": null,
        "transactionIndex": null,
    });
    if tx.kind > 0 {
        json["yParity"] = quantity(tx.parity);
        let entry = |(address, places): &(Address, Vec<[u8; 32]>)| {
            let places: Vec<_> = places.iter().map(|place| bytes(place)).collect();
            json!({ "address": bytes(address), "storageKeys": places })
        };
        json["accessList"] = tx.access.iter().map(entry).collect();
    }
    if tx.kind == 2 {
        json["maxFeePerGas"] = quantity(tx.max_fee);
        json["maxPriorityFeePerGas"] = quantity(tx.tip);
    }
    json
}

/// A program's transaction. It has a signature of another kind, so that of Ethereum is empty.
fn program(call: &Call, done: &Done, chain_id: u64) -> Value {
    json!({
        "hash": bytes(&done.id),
        "type": quantity(0u64),
        "chainId": quantity(chain_id),
        "nonce": quantity(done.nonce),
        "from": bytes(&done.from),
        "to": destination(call.to),
        "value": quantity(call.value),
        "gas": quantity(call.gas),
        "gasPrice": quantity(done.price),
        "input": bytes(&call.data),
        "v": quantity(0u64),
        "r": "0x0",
        "s": "0x0",
    })
}

/// The block's events: which transaction each is from, and its description.
fn events(block: &PastBlock) -> impl Iterator<Item = (usize, &Log, Value)> {
    let logs = block.transactions.iter().enumerate();
    let logs = logs.flat_map(|(i, (_, done))| done.logs.iter().map(move |log| (i, done, log)));
    logs.enumerate().map(|(position, (index, done, log))| {
        let topics: Vec<_> = log.topics.iter().map(|topic| bytes(topic)).collect();
        let json = json!({
            "address": bytes(&log.address),
            "topics": topics,
            "data": bytes(&log.data),
            "blockHash": bytes(&block.digest),
            "blockNumber": quantity(block.height),
            "blockTimestamp": quantity(block.time / 1000),
            "transactionHash": bytes(&done.id),
            "transactionIndex": quantity(index as u64),
            "logIndex": quantity(position as u64),
            "removed": false,
        });
        (index, log, json)
    })
}

fn receipt(block: &PastBlock, index: usize) -> Value {
    let (origin, done) = &block.transactions[index];
    let before = block.transactions[..=index].iter().map(|(_, done)| done.receipt.gas);
    let (kind, to) = match origin {
        Origin::Wallet(tx) => (tx.kind, tx.to),
        Origin::Program(call) | Origin::Chain(call) => (0, call.to),
    };
    let logs: Vec<_> = events(block).filter(|(i, ..)| *i == index).map(|x| x.2).collect();
    json!({
        "transactionHash": bytes(&done.id),
        "transactionIndex": quantity(index as u64),
        "blockHash": bytes(&block.digest),
        "blockNumber": quantity(block.height),
        "from": bytes(&done.from),
        "to": destination(to),
        "cumulativeGasUsed": quantity(before.sum::<u64>()),
        "gasUsed": quantity(done.receipt.gas),
        "effectiveGasPrice": quantity(done.price),
        "contractAddress": destination(done.receipt.created),
        "logs": logs,
        "logsBloom": bloom(done.logs.iter()),
        "status": quantity(done.receipt.ran),
        "type": quantity(kind),
    })
}
