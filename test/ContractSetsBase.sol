// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {ContractSets} from "../src/ContractSets.sol";
import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {GuardianGate, IGuardedBoard, IGuardedExecutor} from "../src/GuardianGate.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {IDecisionExecutor, ProposalBonds} from "../src/flywheel/ProposalBonds.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";

/// Deploys contract sets as DeployMainnet does, with this contract as the deployer, and writes upgrades for them.
abstract contract ContractSetsBase is Test {
    bytes32 internal constant YES = bytes32(uint256(1));

    struct Terms {
        address admin;
        address brain;
        address safe;
        address watcher;
        IERC20 usdg;
        IERC20 brainToken;
        uint16 changeThresholdBps;
        uint64 timelock;
    }

    /// The set as a deployer leaves it: the guardian seat is still the deployer's and the admin has not acted.
    function _deploySet(Terms memory t) internal returns (ContractSets.ContractSet memory s) {
        s.log = new DecisionLog(t.admin, t.brain);
        s.executor = new DecisionExecutor(s.log, t.usdg, address(this), t.changeThresholdBps, t.timelock, 5, 2e6, 10e6);
        s.models = new ModelRegistry(address(this));
        s.models.setModel(keccak256("claude"), makeAddr("claude"), 0.4e6, true);
        s.staking = new WorkerStaking(t.brainToken, address(this), 1_000e18, 3 days, 2_000);
        s.board = new TaskBoard(
            t.usdg,
            s.log,
            s.models,
            s.staking,
            address(this),
            address(this),
            TaskBoard.Config(1_500, 8_000, 8_000, 30 minutes, 3 days, 6 hours, 6 hours, 6 hours, 1e6)
        );
        s.bonds =
            new ProposalBonds(t.brainToken, s.log, IDecisionExecutor(address(s.executor)), t.admin, 100e18, 7 days);
        s.staking.setSlasher(address(s.board), true);
        s.models.setOwner(address(s.executor));
        s.board.setOwner(address(s.executor));
        s.staking.setOwner(t.admin);
        s.executor.bindBoard(s.board);
        s.gate =
            new GuardianGate(t.safe, IGuardedExecutor(address(s.executor)), IGuardedBoard(address(s.board)), t.watcher);
    }

    /// The admin's half of a deployment: the gate takes the guardian seat on the executor and the board.
    function _seatGate(ContractSets.ContractSet memory s) internal {
        vm.prank(s.log.owner());
        s.executor.setGuardian(address(s.gate));
    }

    function _upgradeTo(ContractSets.ContractSet memory s, string memory release)
        internal
        view
        returns (ContractSets.Upgrade memory u)
    {
        u.release = release;
        u.set = s;
        u.code = ContractSets.CodeHashes({
            log: sha256(address(s.log).code),
            executor: sha256(address(s.executor).code),
            board: sha256(address(s.board).code),
            models: sha256(address(s.models).code),
            staking: sha256(address(s.staking).code),
            bonds: sha256(address(s.bonds).code),
            gate: sha256(address(s.gate).code)
        });
        u.evidenceHash = sha256("the evidence file");
        u.evidenceURI = "https://example.com/evidence.json";
    }

    function _call(ContractSets.Upgrade memory u) internal pure returns (bytes memory) {
        return abi.encodeCall(ContractSets.adopt, (u));
    }

    function _decide(ContractSets sets, ContractSets.Upgrade memory u, bytes32 answer, uint16 confidence)
        internal
        returns (uint256)
    {
        bytes32 subject = sets.subjectOf(u);
        DecisionLog log = sets.current().set.log;
        vm.prank(log.brain());
        return log.record(DecisionLog.Kind.Change, subject, 0, answer, confidence, 0, "");
    }
}
