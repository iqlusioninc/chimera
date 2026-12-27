// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

/// What a chain with an EVM holds besides its users' ether: the partner's asset as a token, a swap pool,
/// and a lending market. Merged blocks and single-chain programs change the same numbers. For that, the
/// adapter in `evm.rs` reads and writes `held` directly, so `held` has to stay the first variable, and
/// the kinds have to be the same as there. No transaction gets through that changes a number while a merge
/// has it locked, so nothing here has to check for that.
contract Market {
    uint256 private constant TOKEN = 1;
    uint256 private constant ETHER_RESERVE = 2;
    uint256 private constant TOKEN_RESERVE = 3;
    uint256 private constant CASH = 4;
    uint256 private constant COLLATERAL = 5;
    uint256 private constant DEBT = 6;
    uint256 private constant PRICE = 7;
    uint256 private constant ABROAD = 8;
    uint256 private constant SUPPLY = 9;

    /// Numbers by kind, and by user if it has one. This contract's ether is the sum of the ether reserve,
    /// all collateral, and what is on the partner chain.
    mapping(uint256 kind => mapping(address user => uint64)) private held;

    mapping(address owner => mapping(address spender => uint256)) public allowance;

    string public constant name = "Partner asset";
    string public constant symbol = "PARTNER";
    uint8 public constant decimals = 0;

    event Transfer(address indexed from, address indexed to, uint256 amount);
    event Approval(address indexed owner, address indexed spender, uint256 amount);

    /// What the pool and the lending market have belongs to this contract.
    function balanceOf(address user) external view returns (uint256) {
        if (user == address(this)) {
            return uint256(held[TOKEN_RESERVE][address(0)]) + held[CASH][address(0)];
        }
        return held[TOKEN][user];
    }

    function totalSupply() external view returns (uint256) {
        return held[SUPPLY][address(0)];
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        move(msg.sender, to, amount);
        return true;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        if (allowed != type(uint256).max) allowance[from][msg.sender] = allowed - amount;
        move(from, to, amount);
        return true;
    }

    function move(address from, address to, uint256 amount) private {
        require(to != address(0) && to != address(this), "no such user");
        uint64 units = narrow(amount);
        held[TOKEN][from] -= units;
        held[TOKEN][to] += units;
        emit Transfer(from, to, amount);
    }

    /// What the swap pool has.
    function reserves() external view returns (uint256 ofEther, uint256 ofToken) {
        return (held[ETHER_RESERVE][address(0)], held[TOKEN_RESERVE][address(0)]);
    }

    /// Pays ether to the pool for at least this much of the token.
    function sellEther(uint256 atLeast) external payable returns (uint256) {
        uint64 output = swap(ETHER_RESERVE, TOKEN_RESERVE, msg.value, atLeast);
        held[TOKEN][msg.sender] += output;
        emit Transfer(address(this), msg.sender, output);
        return output;
    }

    /// Pays the token to the pool for at least this much ether.
    function sellToken(uint256 amount, uint256 atLeast) external returns (uint256) {
        uint64 output = swap(TOKEN_RESERVE, ETHER_RESERVE, amount, atLeast);
        held[TOKEN][msg.sender] -= uint64(amount);
        emit Transfer(msg.sender, address(this), amount);
        (bool paid,) = msg.sender.call{value: output}("");
        require(paid, "ether refused");
        return output;
    }

    /// The same formula as `swap_output` in `market.rs`.
    function swap(uint256 pays, uint256 gets, uint256 amount, uint256 atLeast) private returns (uint64) {
        uint256 has = held[pays][address(0)];
        uint256 left = held[gets][address(0)];
        require(has > 0 && left > 0, "no pool");
        uint256 input = uint256(narrow(amount)) * 997;
        uint256 output = (left * input) / (has * 1000 + input);
        require(output >= atLeast, "pays too little");
        held[pays][address(0)] = narrow(has + amount);
        held[gets][address(0)] = narrow(left - output);
        return narrow(output);
    }

    /// What a user pledged to the lending market, and owes it.
    function loan(address user) external view returns (uint256 collateral, uint256 debt) {
        return (held[COLLATERAL][user], held[DEBT][user]);
    }

    /// Price of the collateral in millionths.
    function price() external view returns (uint256) {
        return held[PRICE][address(0)];
    }

    /// This chain's ether that is on the partner chain.
    function abroad() external view returns (uint256) {
        return held[ABROAD][address(0)];
    }

    function narrow(uint256 amount) private pure returns (uint64) {
        require(amount <= type(uint64).max, "too much");
        return uint64(amount);
    }
}
