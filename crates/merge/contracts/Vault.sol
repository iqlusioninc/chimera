// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.9.0;

import {Chimera} from "./Chimera.sol";

/// An example of a contract that trades on the other chain, with contracts there. Its owner writes the program with
/// `chimera-node program --simulate`, and it checks what comes back in `sold`. The program can do anything with its
/// accounts, so only the owner can ask for one.
contract Vault {
    address private immutable OWNER = msg.sender;
    /// Least that a sale has to bring.
    uint256 public immutable LEAST;
    /// What all sales brought, in the other chain's asset. The token contract holds it for this one.
    uint256 public earned;

    event Sale(uint256 amount);

    constructor(uint256 least) payable {
        LEAST = least;
        Chimera.SYSTEM.open();
    }

    /// Agrees to a program that sells some of its ether on the other chain.
    function ask(bytes calldata program) external payable returns (bytes32 id) {
        require(msg.sender == OWNER, "not yours");
        return Chimera.SYSTEM.request{value: msg.value}(program, 0);
    }

    /// The last step of the program. If this fails, the sale never happened, on neither chain.
    function sold(uint256 amount) external {
        require(msg.sender == address(this), "only in its own programs");
        require(amount >= LEAST, "too little");
        earned += amount;
        emit Sale(amount);
    }
}
