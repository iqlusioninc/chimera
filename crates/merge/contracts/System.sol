// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

/// What a contract has to have if it wants to know how its merges ended.
interface IMergeUser {
    /// Comes from the system contract, in a later block than the merge. `ran` says whether the program took
    /// effect on both chains. If this fails or runs out of gas, nobody calls again.
    function onSettled(bytes32 id, bool ran) external;
}

/// Lets contracts and wallets agree to programs for merged blocks. The adapter in `evm.rs` reads `Requested`
/// events, reads `opened`, writes `locked` and `lockedWords`, and calls `settle`. So the variables, that event
/// and `settle` have to stay as they are.
contract System {
    /// Who calls `settle`. Nobody has a key for it.
    address private constant RELAY = address(bytes20("chimera-merge-relay-"));
    address payable private constant FEES = payable(address(bytes20("chimera-merge-fees--")));
    /// Gas that telling the caller costs besides the caller's own.
    uint256 private constant OVERHEAD = 60_000;
    /// Most gas that `onSettled` can ask for.
    uint256 private constant MAX_GAS = 1_000_000;

    /// What an open merge has locked, by kind and by user if it has one.
    mapping(uint256 kind => mapping(address user => uint256)) private locked;
    /// What the chain charges for a unit of gas.
    uint256 private gasPrice;
    /// Gas for `onSettled` and one more, for each program that is not settled.
    mapping(bytes32 id => mapping(address user => uint256)) private asked;
    /// Contracts that let merged programs call them.
    mapping(address contract_ => uint256) private opened;
    /// Words of contracts that an open merge has locked.
    mapping(address contract_ => mapping(bytes32 word => uint256)) private lockedWords;

    event Requested(bytes32 indexed id, address indexed user, uint256 gas, bytes program);
    event Settled(bytes32 indexed id, address indexed user, bool ran, bool told);

    /// What `request` costs, whatever comes of it.
    function fee(uint256 gas) public view returns (uint256) {
        return (OVERHEAD + gas) * gasPrice;
    }

    /// Agrees to everything that the program does with the caller's accounts on this chain, and to pay its bid
    /// here if the program names the caller as payer. The caller's accounts on the other chain are not theirs
    /// to give: someone has to ask there, too. Once everyone agreed, any validator can start the program.
    /// Nobody can take this back before the program expires. Costs `fee(gas)`, and with some `gas` the
    /// caller hears of the result by `onSettled`.
    function request(bytes calldata program, uint256 gas) external payable returns (bytes32 id) {
        require(gas <= MAX_GAS, "too much gas");
        require(msg.value == fee(gas), "wrong fee");
        id = sha256(abi.encodePacked("merge", program));
        require(asked[id][msg.sender] == 0, "asked before");
        asked[id][msg.sender] = gas + 1;
        emit Requested(id, msg.sender, gas, program);
        if (msg.value > 0) {
            (bool paid,) = FEES.call{value: msg.value}("");
            require(paid);
        }
    }

    /// Whether the caller of `request` still waits for the result.
    function waits(bytes32 id, address user) external view returns (bool) {
        return asked[id][user] > 0;
    }

    /// Whether an open merge has locked a number. A transaction that would change it waits until the merge
    /// is settled. Kinds are 0 for a user's ether, 1 for their balance of the partner's asset, 2 and 3 for what
    /// the pool has of each, 4 for what can be lent, 5 and 6 for a user's collateral and debt, 7 for the price, 8
    /// for what is on the partner chain. The user is zero for all others.
    function isLocked(uint256 kind, address user) external view returns (bool) {
        return locked[kind][user] > 0;
    }

    /// Lets merged programs use the caller's storage and ether, for as long as it wants. While a merge has some of it
    /// locked, transactions that would change that wait. Contracts whose code others only borrow need not do this.
    function open() external {
        opened[msg.sender] = 1;
    }

    /// Takes that back. An open merge still ends first.
    function close() external {
        delete opened[msg.sender];
    }

    /// Whether merged programs can use its storage and ether.
    function isOpen(address contract_) external view returns (bool) {
        return opened[contract_] > 0;
    }

    /// Whether an open merge has locked a word of a contract's storage.
    function isWordLocked(address contract_, bytes32 word) external view returns (bool) {
        return lockedWords[contract_][word] > 0;
    }

    function settle(bytes32 id, address user, bool ran) external {
        require(msg.sender == RELAY, "only for the chain");
        uint256 most = asked[id][user] - 1;
        delete asked[id][user];
        bool told = most > 0 && user.code.length > 0;
        if (told) {
            require(gasleft() > most + most / 32 + 10_000);
            bytes memory input = abi.encodeCall(IMergeUser.onSettled, (id, ran));
            // Ignores what it returns, which could be long.
            assembly {
                told := call(most, user, 0, add(input, 32), mload(input), 0, 0)
            }
        }
        emit Settled(id, user, ran, told);
    }
}
