// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

interface ISystem {
    function fee(uint256 gas) external view returns (uint256);
    function request(bytes calldata program, uint256 gas) external payable returns (bytes32 id);
    function waits(bytes32 id, address user) external view returns (bool);
    function isLocked(uint256 kind, address user) external view returns (bool);
    function open() external;
    function close() external;
    function isOpen(address contract_) external view returns (bool);
    function isWordLocked(address contract_, bytes32 word) external view returns (bool);
}

/// Writes programs for merged blocks, as `tx.rs` encodes them. Join steps with `bytes.concat`.
library Chimera {
    ISystem internal constant SYSTEM = ISystem(address(bytes20("chimera-merge-system")));
    /// Belongs to nobody. A program can use its accounts on both chains without asking anyone, but has to
    /// leave them as they were.
    address internal constant TRANSIT = address(bytes20("chimera-merge-travel"));

    /// As an amount of TRANSIT's: all that the program put there so far.
    uint64 internal constant ALL = type(uint64).max;

    /// Chains, and the assets that belong to them.
    uint8 internal constant A = 0;
    uint8 internal constant B = 1;

    /// Someone with an address, whose id is that address.
    function user(address who) internal pure returns (bytes32) {
        return bytes32(uint256(uint160(who)));
    }

    /// The account on the other chain of someone who agrees by `request` on chain `home`. There, the same address can
    /// belong to someone else. A program that `who` agrees to at home can use this account, and call contracts with it.
    function guest(uint8 home, address who) internal pure returns (address) {
        return address(uint160(uint256(sha256(abi.encodePacked("chimera-guest", home, user(who))))));
    }

    /// Pays from one user to another on a chain.
    function move(uint8 chain, uint8 asset, bytes32 from, bytes32 to, uint64 amount)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodePacked(uint8(0), chain, asset, from, to, amount);
    }

    /// Fails the program unless the user has this much.
    function atLeast(uint8 chain, uint8 asset, bytes32 account, uint64 amount)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodePacked(uint8(1), chain, asset, account, amount);
    }

    /// Takes an asset from the other chain to chain `to`.
    function cross(uint8 asset, uint8 to, bytes32 from, bytes32 payee, uint64 amount)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodePacked(uint8(2), asset, to, from, payee, amount);
    }

    /// Trades with a chain's pool.
    function swap(uint8 chain, bytes32 account, uint8 pays, uint64 amount, uint64 least)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodePacked(uint8(3), chain, account, pays, amount, least);
    }

    /// Calls a contract as this user, with this much of the chain's own asset. `uses` has to list the contract.
    function call(uint8 chain, bytes32 from, address to, uint64 value, uint64 gas, bytes memory data)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodePacked(uint8(11), chain, from, to, value, gas, length(data.length), data);
    }

    /// A contract that calls use: its code, some words of its storage in ascending order, and maybe its ether. With
    /// that, calls can also use what it has in the market.
    function uses(uint8 chain, address contract_, bytes32 codehash, uint32 size, bool ether_, bytes32[] memory words)
        internal
        pure
        returns (bytes memory)
    {
        bytes memory head = abi.encodePacked(chain, contract_, codehash, size, ether_);
        return abi.encodePacked(head, length(words.length), words, uint8(0));
    }

    /// The ether of a user that calls change, who has to agree.
    function etherOf(uint8 chain, bytes32 account) internal pure returns (bytes memory) {
        return abi.encodePacked(chain, uint8(0), account);
    }

    /// What all calls of a program use: contracts from `uses` by chain and address, and then users from `etherOf` by
    /// chain and id, each with their number.
    function list(uint256 contracts, bytes memory each, uint256 users, bytes memory accounts)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodePacked(length(contracts), each, length(users), accounts);
    }

    /// Replaces the amount of a step with a word of what an earlier step returns, right before it runs. That is the first
    /// amount of the step, or what a call sends along. Steps count from 0. Payments and crossings return their amount,
    /// swaps what they pay out, and `atLeast` the whole balance.
    function amountFrom(uint8 step, uint8 from, uint16 word) internal pure returns (bytes memory) {
        return abi.encodePacked(step, uint8(0), from, word);
    }

    /// The same for 32 bytes of the input of a call, from this place on.
    function inputFrom(uint8 step, uint32 place, uint8 from, uint16 word) internal pure returns (bytes memory) {
        return abi.encodePacked(step, uint8(2), place, from, word);
    }

    /// Adds a list to a program that has none, and a number of `amountFrom` and `inputFrom` in the order of their steps
    /// and places.
    function using_(bytes memory program_, bytes memory list_, uint256 fills, bytes memory each)
        internal
        pure
        returns (bytes memory)
    {
        assembly ("memory-safe") {
            mstore(program_, sub(mload(program_), 3)) // Nothing listed or replaced.
        }
        return abi.encodePacked(program_, list_, length(fills), each);
    }

    /// How programs encode a length.
    function length(uint256 number) private pure returns (bytes memory encoded) {
        for (; number >= 128; number >>= 7) {
            encoded = abi.encodePacked(encoded, uint8(number) | 128);
        }
        return abi.encodePacked(encoded, uint8(number));
    }

    /// The whole program, with the number of its steps. `expires` is in milliseconds since 1970. For each number
    /// that the program uses on a chain, the payer pays the bid there. `asked` are those who agree by
    /// `SYSTEM.request`, in ascending order. All others have to sign, except for owners of nothing but loans.
    function program(
        uint8 count,
        bytes memory steps,
        uint64 nonce,
        bytes32 payer,
        uint64 bidA,
        uint64 bidB,
        uint64 expires,
        bytes32[] memory asked
    ) internal pure returns (bytes memory) {
        require(count > 0 && count <= 64 && asked.length < 128, "too long");
        bytes memory head = abi.encodePacked(count, steps, nonce, uint8(1), payer, bidA, bidB);
        // The last three say that nothing is listed or replaced, see `using_`.
        return abi.encodePacked(head, expires, uint8(asked.length), asked, uint24(0));
    }
}
