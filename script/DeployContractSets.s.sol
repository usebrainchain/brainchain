// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script, console2} from "forge-std/Script.sol";

import {ContractSets} from "../src/ContractSets.sol";
import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {GuardianGate} from "../src/GuardianGate.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {ProposalBonds} from "../src/flywheel/ProposalBonds.sol";

/// @notice Deploys ContractSets on BrainChain, starting on the set that is live there. The set is read from its board
/// and its proposal bonds, and the constructor refuses one that is not wired to a single log, executor and guardian
/// gate. A retired set is still wired, so compare the printed board with the one `deployments/` lists. The contract
/// holds no funds and the deployer keeps no role: the admin is the timelock that owns the live DecisionLog. Record the
/// address as `ContractSets` in `deployments/` and inscribe the deployment.
///
/// Env: TASK_BOARD and PROPOSAL_BONDS (the live set's), RELEASE (the live set's number, such as 3.7.0).
contract DeployContractSets is Script {
    function run() external returns (ContractSets sets) {
        require(block.chainid == 274663 || block.chainid == 274630, "not BrainChain: pass its --rpc-url");
        TaskBoard board = TaskBoard(vm.envAddress("TASK_BOARD"));
        ProposalBonds bonds = ProposalBonds(vm.envAddress("PROPOSAL_BONDS"));
        string memory release = vm.envString("RELEASE");
        ContractSets.ContractSet memory set = setOf(board, bonds);

        vm.startBroadcast();
        sets = new ContractSets(release, set);
        vm.stopBroadcast();

        console2.log("ContractSets", address(sets));
        console2.log("admin", sets.admin());
        console2.log("release", release);
        console2.log("TaskBoard", address(set.board));
        console2.log("DecisionLog", address(set.log));
        console2.log("DecisionExecutor", address(set.executor));
        console2.log("GuardianGate", address(set.gate));
        console2.log("brain", set.log.brain());
    }

    function setOf(TaskBoard board, ProposalBonds bonds) public view returns (ContractSets.ContractSet memory set) {
        DecisionExecutor executor = DecisionExecutor(board.owner());
        set = ContractSets.ContractSet({
            log: board.decisions(),
            executor: executor,
            board: board,
            models: board.models(),
            staking: board.staking(),
            bonds: bonds,
            gate: GuardianGate(executor.guardian())
        });
    }
}
