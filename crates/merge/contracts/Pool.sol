// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

import {Chimera} from "./Chimera.sol";

interface IToken {
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// An example of a contract that knows nothing of merges, except that it lets them use it: a pool that buys a token for
/// ether. The chains have no special rules for it.
contract Pool {
    IToken private immutable TOKEN;
    uint128 public tokens;
    uint128 public etherLeft;

    event Sold(address indexed seller, uint256 amount, uint256 paid);

    constructor(IToken token) payable {
        TOKEN = token;
        tokens = etherLeft = uint128(msg.value);
        Chimera.SYSTEM.open();
    }

    /// Sells this much of the token, which the caller has to approve first, for at least this much ether.
    function sell(uint256 amount, uint256 least) external returns (uint256 paid) {
        paid = etherLeft * amount / (tokens + amount);
        require(paid >= least, "pays too little");
        tokens += uint128(amount);
        etherLeft -= uint128(paid);
        require(TOKEN.transferFrom(msg.sender, address(this), amount), "no token");
        (bool done,) = msg.sender.call{value: paid}("");
        require(done, "ether refused");
        emit Sold(msg.sender, amount, paid);
    }
}
