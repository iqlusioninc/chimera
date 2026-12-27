// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

interface ISystem {
    function fee(uint256 gas) external view returns (uint256);
    function request(bytes calldata program, uint256 gas) external payable returns (bytes32 id);
    function waits(bytes32 id, address user) external view returns (bool);
    function isLocked(uint256 kind, address user) external view returns (bool);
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
        return abi.encodePacked(head, expires, uint8(asked.length), asked);
    }
}
