// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

import {Chimera} from "./Chimera.sol";
import {IMergeUser} from "./System.sol";

interface IToken {
    function balanceOf(address user) external view returns (uint256);
    function transfer(address to, uint256 amount) external returns (bool);
}

/// An example for chain B: buys chain A's asset for ether, with the pool on chain A. Has nothing on chain A,
/// where the program only uses the transit account. If chain A wants a bid, somebody else has to pay.
/// Takes one order at a time, because it only sees what it got in total.
contract Buyer is IMergeUser {
    IToken private constant TOKEN = IToken(address(bytes20("chimera-merge-market")));
    uint256 private constant GAS = 200_000;

    bytes32 public waiting;
    address public buyer;
    uint256 public paid;
    uint64 private nonce;

    event Bought(address indexed buyer, uint256 amount);
    event Refunded(address indexed buyer, uint256 amount);

    /// Buys for `amount` of the ether that comes along. The rest has to pay for `onSettled`, and for the 3
    /// numbers that the program uses here.
    function buy(uint64 amount, uint64 least, uint64 bid) external payable returns (bytes32) {
        uint256 fee = Chimera.SYSTEM.fee(GAS);
        require(waiting == 0, "one at a time");
        require(msg.value == amount + 3 * uint256(bid) + fee, "wrong amount");
        (buyer, paid) = (msg.sender, amount);
        waiting = Chimera.SYSTEM.request{value: fee}(program(amount, least, bid), GAS);
        return waiting;
    }

    function program(uint64 amount, uint64 least, uint64 bid) private returns (bytes memory) {
        bytes32 me = Chimera.user(address(this));
        bytes32 transit = Chimera.user(Chimera.TRANSIT);
        bytes memory steps = bytes.concat(
            Chimera.cross(Chimera.B, Chimera.A, me, transit, amount),
            Chimera.swap(Chimera.A, transit, Chimera.B, Chimera.ALL, least),
            Chimera.cross(Chimera.A, Chimera.B, transit, me, Chimera.ALL)
        );
        bytes32[] memory asked = new bytes32[](1);
        asked[0] = me;
        uint64 expires = uint64(block.timestamp * 1000 + 10 minutes * 1000);
        return Chimera.program(3, steps, nonce++, me, 0, bid, expires, asked);
    }

    function onSettled(bytes32 id, bool ran) external {
        require(msg.sender == address(Chimera.SYSTEM) && id == waiting, "not expected");
        waiting = 0;
        if (ran) {
            uint256 got = TOKEN.balanceOf(address(this));
            TOKEN.transfer(buyer, got);
            emit Bought(buyer, got);
        } else {
            // A buyer that refuses it only harms itself.
            (bool done,) = buyer.call{value: paid, gas: 30_000}("");
            if (done) emit Refunded(buyer, paid);
        }
    }
}
