// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;
contract Counter {
    uint256 public count;
    event Counted(address indexed who, uint256 count);
    function add(uint256 n) external { require(n < 100, "too many"); count += n; emit Counted(msg.sender, count); }
}
