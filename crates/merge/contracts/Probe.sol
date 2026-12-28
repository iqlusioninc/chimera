// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

import {Chimera} from "./Chimera.sol";

/// Does what tests ask for. Not for use.
contract Probe {
    uint256 public sum; // Word 0.
    uint256[8] private seen; // Words 1 to 8.
    mapping(address => uint256) public paid; // Word 9.

    event Added(address indexed by, uint256 amount, uint256 sum);

    constructor(bool open) payable {
        if (open) Chimera.SYSTEM.open();
    }

    receive() external payable {}

    function shut() external {
        Chimera.SYSTEM.close();
    }

    function add(uint256 amount) external payable returns (uint256) {
        sum += amount;
        if (msg.value > 0) paid[msg.sender] += msg.value;
        emit Added(msg.sender, amount, sum);
        return sum;
    }

    /// Asks for a program that adds this, called by this contract.
    function ask(uint64 nonce, uint64 expires, uint256 amount, bytes calldata more) external payable {
        bytes32 me = Chimera.user(address(this));
        bytes memory steps = bytes.concat(
            Chimera.atLeast(Chimera.A, Chimera.A, Chimera.user(Chimera.TRANSIT), 0),
            Chimera.call(Chimera.B, me, address(this), 0, 200_000, bytes.concat(abi.encodeCall(this.add, (amount)), more))
        );
        bytes32[] memory asked = new bytes32[](1);
        asked[0] = me;
        bytes memory program = Chimera.program(2, steps, nonce, me, 0, 0, expires, asked);
        uint32 size = uint32(address(this).code.length);
        bytes memory code = Chimera.uses(Chimera.B, address(this), address(this).codehash, size, true, new bytes32[](1));
        Chimera.SYSTEM.request{value: msg.value}(Chimera.using_(program, Chimera.list(1, code, 0, ""), 0, ""), 0);
    }

    /// A program with everything that the library can write, to compare it.
    function writes(address who, bytes32 codehash) external pure returns (address guest, bytes memory program) {
        guest = Chimera.guest(Chimera.A, who);
        bytes32 me = Chimera.user(guest);
        bytes memory steps = bytes.concat(
            Chimera.atLeast(Chimera.A, Chimera.A, Chimera.user(who), 5),
            Chimera.move(Chimera.B, Chimera.A, me, me, 0),
            Chimera.call(Chimera.B, me, who, 0, 7, new bytes(40))
        );
        bytes32[] memory asked = new bytes32[](1);
        asked[0] = Chimera.user(who);
        program = Chimera.program(3, steps, 1, me, 2, 3, 4, asked);
        bytes memory code = Chimera.uses(Chimera.B, who, codehash, 9, true, new bytes32[](1));
        bytes memory list = Chimera.list(1, code, 1, Chimera.etherOf(Chimera.B, me));
        bytes memory fills = bytes.concat(
            Chimera.amountFrom(1, 0, 0), Chimera.amountFrom(2, 0, 1), Chimera.inputFrom(2, 8, 1, 300)
        );
        program = Chimera.using_(program, list, 3, fills);
    }

    function look() external {
        seen = [block.number, block.timestamp, block.chainid, uint160(msg.sender), uint160(tx.origin), tx.gasprice, uint256(blockhash(block.number - 1)), gasleft() > 0 ? 1 : 0];
    }

    function fail() external pure {
        revert("no");
    }

    function spin() external pure {
        while (true) {}
    }

    function ether_(address of_) external view returns (uint256) {
        return of_.balance;
    }

    function own() external view returns (uint256) {
        return address(this).balance;
    }

    function hash(address of_) external view returns (bytes32) {
        return of_.codehash;
    }

    function pay(address payable to, uint256 amount) external {
        (bool done,) = to.call{value: amount}("");
        require(done);
    }

    function make() external returns (address) {
        return address(new Empty());
    }

    function makeAt(bytes32 salt) external returns (address) {
        return address(new Empty{salt: salt}());
    }

    function end(address payable to) external {
        selfdestruct(to);
    }

    /// Goes on whatever the other contract does.
    function attempt(address to, bytes calldata data) external returns (bool done) {
        (done,) = to.call(data);
        sum += 1;
    }

    function borrow(address code, bytes calldata data) external {
        (bool done,) = code.delegatecall(data);
        require(done);
    }
}

contract Empty {}
