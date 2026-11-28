// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {RewardDistributor} from "../src/rewards/RewardDistributor.sol";
import {TestBRAIN} from "../src/testnet/TestBRAIN.sol";
import {MockERC20} from "./MockERC20.sol";

/// What our review of set 3.6.0 on 28 November 2026 found, run on the mainnet
/// settings against the fixed contracts.
contract ReviewFixesTest is Test {
    bytes32 internal constant YES = bytes32(uint256(1));
    bytes32 internal constant CLAUDE = keccak256("claude");

    address internal brain = makeAddr("brain");
    address internal guardian = makeAddr("guardian");
    address internal poster = makeAddr("poster");
    address internal claude = makeAddr("claude");
    address internal agent = makeAddr("agent");

    MockERC20 internal usdg;
    TestBRAIN internal brainToken;
    DecisionLog internal decisionLog;
    DecisionExecutor internal executor;
    ModelRegistry internal registry;
    WorkerStaking internal staking;
    TaskBoard internal board;

    function setUp() public {
        vm.warp(1_800_000_000);
        usdg = new MockERC20();
        brainToken = new TestBRAIN(address(this), 1_000_000e18);
        decisionLog = new DecisionLog(address(this), brain);
        executor = new DecisionExecutor(decisionLog, IERC20(address(usdg)), guardian, 6_000, 48 hours, 5, 2e6, 10e6);
        registry = new ModelRegistry(address(this));
        registry.setModel(CLAUDE, claude, 0.4e6, true);
        staking = new WorkerStaking(IERC20(address(brainToken)), address(this), 250_000e18, 3 days, 2_000);
        board = new TaskBoard(
            IERC20(address(usdg)),
            decisionLog,
            registry,
            staking,
            address(this),
            guardian,
            TaskBoard.Config(1_500, 8_000, 8_000, 30 minutes, 3 days, 6 hours, 6 hours, 6 hours, 1e6)
        );
        staking.setSlasher(address(board), true);
        board.setAppealConfig(TaskBoard.AppealConfig(24 hours, 2_500));
        usdg.mint(poster, 100e6);
        vm.prank(poster);
        usdg.approve(address(board), type(uint256).max);
    }

    function _decide(DecisionLog.Kind kind, bytes32 subject, bytes32 answer, uint16 bps) internal returns (uint256) {
        vm.prank(brain);
        return decisionLog.record(kind, subject, 0, answer, bps, 0, "");
    }

    function _post() internal returns (uint256 id) {
        vm.prank(poster);
        id = board.post(10e6, uint64(block.timestamp + 1 days), 0, "");
    }

    function _delivered(bytes32 model, address account) internal returns (uint256 id) {
        id = _post();
        uint256 d = _decide(DecisionLog.Kind.Hire, board.subjectOf(id), model, 9_000);
        vm.prank(brain);
        board.hire(id, d);
        vm.prank(account);
        board.submit(id, keccak256("work"), "");
    }

    function _graded(bytes32 answer, uint16 bps) internal returns (uint256 id) {
        id = _delivered(CLAUDE, claude);
        uint256 d = _decide(DecisionLog.Kind.Grade, board.subjectOf(id), answer, bps);
        vm.prank(brain);
        board.grade(id, d);
    }

    function _pause(bool paused) internal {
        vm.prank(guardian);
        board.setPaused(paused);
    }

    /// The bar raised after the brain decided the hire, even in the same second, refuses that hire;
    /// the brain decides again on the task as it now stands, and the bar goes no higher than 95%.
    function test_aHireDecidedBeforeTheBarWasRaisedIsRefused() public {
        uint256 id = _post();
        bytes32 subject = board.subjectOf(id);
        uint256 early = _decide(DecisionLog.Kind.Hire, subject, CLAUDE, 9_000);

        vm.startPrank(poster);
        vm.expectRevert(TaskBoard.BadThreshold.selector);
        board.raiseGradeBar(id, 10_000);
        board.raiseGradeBar(id, 9_500);
        vm.stopPrank();
        vm.prank(brain);
        vm.expectRevert(TaskBoard.BadDecision.selector);
        board.hire(id, early);

        uint256 again = _decide(DecisionLog.Kind.Hire, subject, CLAUDE, 9_000);
        vm.prank(brain);
        board.hire(id, again);
        assertEq(uint8(board.get(id).status), uint8(TaskBoard.Status.Hired));
        assertEq(board.get(id).gradeThresholdBps, 9_500);
    }

    /// A staked worker that disputes and gets a "pay" ruling below the bar keeps its stake.
    function test_aRulingBelowTheBarDoesNotSlashTheWorkerThatDisputed() public {
        brainToken.transfer(agent, 250_000e18);
        vm.startPrank(agent);
        brainToken.approve(address(staking), 250_000e18);
        staking.stake(250_000e18, 1e6);
        vm.stopPrank();
        board.setWorkerAllowed(agent, true);

        uint256 id = _post();
        vm.prank(poster);
        board.raiseGradeBar(id, 9_500);
        uint256 hireD = _decide(DecisionLog.Kind.Hire, board.subjectOf(id), staking.idOf(agent), 9_000);
        vm.prank(brain);
        board.hire(id, hireD);
        vm.prank(agent);
        board.submit(id, keccak256("work"), "");
        uint256 gradeD = _decide(DecisionLog.Kind.Grade, board.subjectOf(id), YES, 9_400);
        vm.prank(brain);
        board.grade(id, gradeD);
        vm.prank(agent);
        board.dispute(id);
        uint256 ruleD = _decide(DecisionLog.Kind.Ruling, board.subjectOf(id), YES, 9_400);
        vm.prank(brain);
        board.rule(id, ruleD);
        vm.warp(block.timestamp + 24 hours + 1);
        board.finalize(id);
        assertEq(uint8(board.get(id).status), uint8(TaskBoard.Status.Refunded));
        assertEq(staking.get(agent).staked, 250_000e18, "no slash on a ruling below the bar");
    }

    /// A pause holds the window it interrupts for as long as it lasts, then the window runs out
    /// what it had left.
    function test_aPauseAddsItsLengthToTheWindowItHolds() public {
        uint256 id = _delivered(CLAUDE, claude);
        uint256 submittedAt = block.timestamp;
        vm.warp(submittedAt + 5 hours);
        _pause(true);
        uint256 gradeD = _decide(DecisionLog.Kind.Grade, board.subjectOf(id), YES, 9_900);
        vm.warp(submittedAt + 15 hours);
        vm.expectRevert(TaskBoard.TooEarly.selector);
        board.finalize(id);
        _pause(false);

        uint256 snapshot = vm.snapshotState();
        vm.warp(submittedAt + 16 hours);
        vm.prank(brain);
        board.grade(id, gradeD);
        assertTrue(board.get(id).accepted);

        vm.revertToState(snapshot);
        vm.warp(submittedAt + 16 hours + 1);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.TooLate.selector);
        board.grade(id, gradeD);
        board.finalize(id);
        assertEq(usdg.balanceOf(poster), 100e6);
    }

    /// The dispute and appeal windows wait out a pause too, so the watcher cannot close them on a party.
    function test_aPauseHoldsTheDisputeAndAppealWindows() public {
        uint256 id = _graded(bytes32(0), 9_900);
        _pause(true);
        vm.warp(block.timestamp + 2 days);
        vm.prank(claude);
        board.dispute(id);
        _pause(false);

        uint256 ruleD = _decide(DecisionLog.Kind.Ruling, board.subjectOf(id), bytes32(0), 9_000);
        vm.prank(brain);
        board.rule(id, ruleD);
        _pause(true);
        vm.warp(block.timestamp + 3 days);
        usdg.mint(claude, board.appealBond(id));
        vm.startPrank(claude);
        usdg.approve(address(board), type(uint256).max);
        board.appeal(id);
        vm.stopPrank();
        assertEq(uint8(board.get(id).status), uint8(TaskBoard.Status.Appealed));
    }

    /// A pause holds a window for at most MAX_PAUSE, so a pause nobody lifts still lets a task settle.
    function test_aPauseHoldsAWindowForSevenDaysAtMost() public {
        uint256 id = _delivered(CLAUDE, claude);
        _pause(true);
        vm.warp(block.timestamp + board.MAX_PAUSE() + 6 hours);
        vm.expectRevert(TaskBoard.TooEarly.selector);
        board.finalize(id);
        vm.warp(block.timestamp + 1);
        board.finalize(id);
        assertEq(uint8(board.get(id).status), uint8(TaskBoard.Status.Refunded));
        assertEq(usdg.balanceOf(poster), 100e6);
    }

    /// A root is published once, so a retried publish cannot pay the same list twice.
    function test_aRootIsPublishedOnce() public {
        RewardDistributor rd = new RewardDistributor(address(this), address(this));
        vm.deal(address(rd), 2 ether);
        address alice = makeAddr("alice");
        bytes32 leaf = keccak256(bytes.concat(keccak256(abi.encode(alice, uint256(1 ether)))));

        uint256 round = rd.publish(leaf, 1 ether, "ipfs://week");
        vm.expectRevert(abi.encodeWithSelector(RewardDistributor.AlreadyPublished.selector, round));
        rd.publish(leaf, 1 ether, "ipfs://week");
        assertEq(rd.roundOf(leaf), round);

        rd.revoke(round);
        vm.expectRevert(abi.encodeWithSelector(RewardDistributor.AlreadyPublished.selector, round));
        rd.publish(leaf, 1 ether, "ipfs://week-again");
        assertEq(rd.available(), 2 ether);
    }
}
