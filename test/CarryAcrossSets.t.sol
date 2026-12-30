// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {TestBRAIN} from "../src/testnet/TestBRAIN.sol";
import {MockERC20} from "./MockERC20.sol";

/// Set 3.7.0 deploys no new WorkerStaking: a worker stakes once, and the next set's board is added as a slasher.
contract CarryAcrossSetsTest is Test {
    address internal brain = makeAddr("brain");
    address internal poster = makeAddr("poster");
    address internal agent = makeAddr("agent");

    MockERC20 internal usdg;
    TestBRAIN internal brainToken;
    WorkerStaking internal staking;
    DecisionLog internal oldLog;
    DecisionLog internal newLog;
    TaskBoard internal oldBoard;
    TaskBoard internal newBoard;

    function setUp() public {
        vm.warp(1_800_000_000);
        usdg = new MockERC20();
        brainToken = new TestBRAIN(address(this), 1_000_000e18);
        staking = new WorkerStaking(IERC20(address(brainToken)), address(this), 250_000e18, 3 days, 2_000);
        (oldLog, oldBoard) = _set();
        staking.setSlasher(address(oldBoard), true);
        usdg.mint(poster, 1_000e6);
        brainToken.transfer(agent, 250_000e18);
        vm.startPrank(agent);
        brainToken.approve(address(staking), 250_000e18);
        staking.stake(250_000e18, 1e6);
        vm.stopPrank();
        // The next set: a new log and board on the same staking contract, added by its owner.
        (newLog, newBoard) = _set();
        staking.setSlasher(address(newBoard), true);
    }

    function _set() internal returns (DecisionLog log_, TaskBoard board_) {
        log_ = new DecisionLog(address(this), brain);
        ModelRegistry registry = new ModelRegistry(address(this));
        board_ = new TaskBoard(
            IERC20(address(usdg)),
            log_,
            registry,
            staking,
            address(this),
            address(this),
            TaskBoard.Config(1_500, 8_000, 8_000, 30 minutes, 3 days, 6 hours, 6 hours, 6 hours, 1e6)
        );
        board_.setWorkerAllowed(agent, true);
        vm.prank(poster);
        usdg.approve(address(board_), type(uint256).max);
    }

    function _hire(DecisionLog log_, TaskBoard board_) internal returns (uint256 id) {
        vm.prank(poster);
        id = board_.post(10e6, uint64(block.timestamp + 1 days), 0, "");
        bytes32 subject = board_.subjectOf(id);
        bytes32 worker = staking.idOf(agent);
        vm.prank(brain);
        uint256 d = log_.record(DecisionLog.Kind.Hire, subject, 0, worker, 9_000, 0, "");
        vm.prank(brain);
        board_.hire(id, d);
    }

    function test_oneStakeIsHeldByBothBoardsAndReleasedByEach() public {
        uint256 a = _hire(oldLog, oldBoard);
        uint256 b = _hire(newLog, newBoard);
        assertEq(staking.held(agent), 2);
        vm.prank(agent);
        staking.requestUnstake(250_000e18);
        vm.warp(block.timestamp + 3 days + 1 days + 1);
        vm.prank(agent);
        vm.expectRevert(WorkerStaking.Locked.selector);
        staking.withdraw();

        oldBoard.finalize(a);
        assertEq(staking.held(agent), 1);
        vm.prank(agent);
        vm.expectRevert(WorkerStaking.Locked.selector);
        staking.withdraw();

        newBoard.finalize(b);
        assertEq(staking.held(agent), 0);
        vm.prank(agent);
        staking.withdraw();
        assertEq(brainToken.balanceOf(agent), 250_000e18);
    }

    /// The old board must stay a slasher until its last staked task settles, or that task cannot settle.
    function test_theOldBoardCannotSettleOnceItIsRemovedWhileItHoldsATask() public {
        uint256 a = _hire(oldLog, oldBoard);
        staking.setSlasher(address(oldBoard), false);
        vm.warp(block.timestamp + 1 days + 1);
        vm.expectRevert(WorkerStaking.NotSlasher.selector);
        oldBoard.finalize(a);
        staking.setSlasher(address(oldBoard), true);
        oldBoard.finalize(a);
        assertEq(staking.held(agent), 0);
        staking.setSlasher(address(oldBoard), false);
        assertFalse(staking.slashers(address(oldBoard)));
        assertTrue(staking.slashers(address(newBoard)));
    }

    function test_aBoardNotAddedCannotHireTheStakedWorker() public {
        (DecisionLog log3, TaskBoard board3) = _set();
        vm.prank(poster);
        uint256 id = board3.post(10e6, uint64(block.timestamp + 1 days), 0, "");
        bytes32 subject = board3.subjectOf(id);
        bytes32 worker = staking.idOf(agent);
        vm.prank(brain);
        uint256 d = log3.record(DecisionLog.Kind.Hire, subject, 0, worker, 9_000, 0, "");
        vm.prank(brain);
        vm.expectRevert(WorkerStaking.NotSlasher.selector);
        board3.hire(id, d);
    }

    function testFuzz_heldIsTheSumOfOpenTasksOnBothBoards(uint8 onOld, uint8 onNew, uint8 settleOld) public {
        onOld = uint8(bound(onOld, 0, 6));
        onNew = uint8(bound(onNew, 0, 6));
        settleOld = uint8(bound(settleOld, 0, onOld));
        uint256[] memory oldIds = new uint256[](onOld);
        for (uint256 i; i < onOld; ++i) {
            oldIds[i] = _hire(oldLog, oldBoard);
        }
        for (uint256 i; i < onNew; ++i) {
            _hire(newLog, newBoard);
        }
        assertEq(staking.held(agent), uint32(onOld) + onNew);
        vm.warp(block.timestamp + 1 days + 1);
        for (uint256 i; i < settleOld; ++i) {
            oldBoard.finalize(oldIds[i]);
        }
        assertEq(staking.held(agent), uint32(onOld - settleOld) + onNew);
        assertEq(staking.get(agent).staked, 250_000e18, "settling slashes nothing");
    }
}
