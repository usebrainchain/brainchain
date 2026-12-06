// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {TaskBoard} from "brainchain/TaskBoard.sol";
import {DecisionLog} from "brainchain/DecisionLog.sol";
import {ModelRegistry} from "brainchain/ModelRegistry.sol";

contract RehearsalToken is ERC20 {
    constructor() ERC20("Rehearsal USD", "TEST") {}

    function decimals() public pure override returns (uint8) {
        return 6;
    }

    function mint(address to, uint256 amount) external {
        _mint(to, amount);
    }
}
