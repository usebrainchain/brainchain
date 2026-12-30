// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {PayoutPreferences} from "../src/PayoutPreferences.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {IDecisionExecutor, ProposalBonds} from "../src/flywheel/ProposalBonds.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {TestBRAIN} from "../src/testnet/TestBRAIN.sol";
import {InboundFeeToken, MockERC20} from "./MockERC20.sol";

/// What security reporters found in set 3.6.0 and we promised to fix in the next set, run on the mainnet settings
/// against the fixed contracts. The attestation nonce fix is tested in AttestedBrain.t.sol and Reattestation.t.sol.
contract ReportedFixesTest is Test {
    bytes32 internal constant YES = bytes32(uint256(1));
    uint128 internal constant STAKE = 250_000e18;
    uint128 internal constant BOND = 62_500e18;

    address internal brain = makeAddr("brain");
    address internal guardian = makeAddr("guardian");
    address internal worker = makeAddr("worker");
    address internal other = makeAddr("other");
    address internal proposer = makeAddr("proposer");

    MockERC20 internal usdg;
    DecisionLog internal decisionLog;
    DecisionExecutor internal executor;

    function setUp() public {
        vm.warp(1_800_000_000);
        usdg = new MockERC20();
        decisionLog = new DecisionLog(address(this), brain);
        executor = new DecisionExecutor(decisionLog, IERC20(address(usdg)), guardian, 6_000, 48 hours, 5, 2e6, 10e6);
    }

    function _decide(DecisionLog.Kind kind, bytes32 subject, bytes32 answer, uint16 bps) internal returns (uint256) {
        vm.prank(brain);
        return decisionLog.record(kind, subject, 0, answer, bps, 0, "");
    }

    // A stake or a bond is recorded only for what arrived (reported 10 November 2026).

    /// On 3.6.0 a stake that arrived short was recorded in full, so the contract held less than it owed and the
    /// short worker's withdrawal would have been paid from another worker's stake.
    function test_aStakeThatArrivesShortIsRefused() public {
        InboundFeeToken token = new InboundFeeToken();
        WorkerStaking staking = new WorkerStaking(IERC20(address(token)), address(this), STAKE, 3 days, 2_000);
        for (uint256 i; i < 2; i++) {
            address account = i == 0 ? worker : other;
            token.mint(account, STAKE);
            vm.prank(account);
            token.approve(address(staking), type(uint256).max);
        }
        vm.prank(worker);
        staking.stake(STAKE, 1e6);

        token.setFee(address(staking), true);
        vm.prank(other);
        vm.expectRevert(WorkerStaking.TransferMismatch.selector);
        staking.stake(STAKE, 1e6);

        assertFalse(staking.get(other).registered, "nothing is recorded for the short stake");
        assertEq(staking.get(other).staked, 0);
        assertEq(token.balanceOf(other), STAKE, "and nothing left the worker");
        assertEq(token.balanceOf(address(staking)), STAKE, "the contract holds exactly the stake it records");
        (, bool active,) = staking.worker(staking.idOf(other));
        assertFalse(active);
    }

    /// A stake that arrives in full counts as before, however it is split.
    function testFuzz_aStakeIsRecordedOnlyWhenItArrivesInFull(uint128 amount, bool feeOn) public {
        amount = uint128(bound(amount, 1, STAKE));
        InboundFeeToken token = new InboundFeeToken();
        WorkerStaking staking = new WorkerStaking(IERC20(address(token)), address(this), STAKE, 3 days, 2_000);
        token.mint(worker, amount);
        vm.prank(worker);
        token.approve(address(staking), amount);
        token.setFee(address(staking), feeOn);

        bool short = feeOn && amount >= 100;
        vm.prank(worker);
        if (short) vm.expectRevert(WorkerStaking.TransferMismatch.selector);
        staking.stake(amount, 1e6);

        assertEq(staking.get(worker).staked, short ? 0 : amount);
        assertEq(token.balanceOf(address(staking)), staking.get(worker).staked);
    }

    /// On 3.6.0 a bond that arrived short was recorded in full; its settlement would then have paid out of
    /// another proposer's bond.
    function test_aBondThatArrivesShortIsRefused() public {
        InboundFeeToken token = new InboundFeeToken();
        ProposalBonds bonds = new ProposalBonds(
            IERC20(address(token)), decisionLog, IDecisionExecutor(address(executor)), address(this), BOND, 7 days
        );
        token.mint(proposer, 2 * BOND);
        vm.prank(proposer);
        token.approve(address(bonds), type(uint256).max);
        bytes memory data = abi.encodeCall(DecisionExecutor.transfer, (proposer, 1e6));
        bytes32 subject = executor.changeSubject(address(executor), data);

        token.setFee(address(bonds), true);
        vm.prank(proposer);
        vm.expectRevert(ProposalBonds.TransferMismatch.selector);
        bonds.propose(address(executor), data, "");
        assertEq(bonds.count(), 0, "no proposal");
        assertEq(bonds.openProposal(subject), 0, "and the call is free to propose");
        assertEq(token.balanceOf(proposer), 2 * BOND);

        token.setFee(address(bonds), false);
        vm.prank(proposer);
        uint256 id = bonds.propose(address(executor), data, "");
        assertEq(bonds.get(id).bond, BOND);
        assertEq(token.balanceOf(address(bonds)), BOND, "a bond that arrives in full is held as recorded");
    }

    // A queued change runs only while the decision that queued it is the latest about its call (reported
    // 6 November 2026).

    function _adoptAndQueue(bytes memory data) internal returns (uint256 decisionId, uint256 changeId) {
        decisionId = _decide(DecisionLog.Kind.Change, executor.changeSubject(address(executor), data), YES, 9_000);
        vm.prank(brain);
        changeId = executor.queue(decisionId, address(executor), data);
    }

    /// On 3.6.0 a "keep" recorded after a change was queued did not stop it: the change ran at its eta unless the
    /// guardian vetoed it.
    function test_aNewerKeepStopsAQueuedChange() public {
        usdg.mint(address(executor), 10e6);
        bytes memory data = abi.encodeCall(DecisionExecutor.transfer, (proposer, 1e6));
        (uint256 adopted, uint256 changeId) = _adoptAndQueue(data);
        assertEq(executor.getChange(changeId).decisionId, adopted);

        _decide(DecisionLog.Kind.Change, executor.changeSubject(address(executor), data), bytes32(0), 9_000);
        vm.warp(block.timestamp + 48 hours);
        vm.expectRevert(DecisionExecutor.StaleDecision.selector);
        executor.execute(changeId);
        assertFalse(executor.getChange(changeId).executed);
        assertEq(usdg.balanceOf(proposer), 0);
    }

    /// Jev adopting the same call again supersedes the earlier adoption too: only the change the newest decision
    /// queued can run, so one call decided twice runs once. On 3.6.0 both queued copies ran.
    function test_aCallAdoptedTwiceRunsOnlyOnItsLatestDecision() public {
        usdg.mint(address(executor), 10e6);
        bytes memory data = abi.encodeCall(DecisionExecutor.transfer, (proposer, 1e6));
        (, uint256 first) = _adoptAndQueue(data);
        vm.warp(block.timestamp + 1 hours);
        (, uint256 second) = _adoptAndQueue(data);

        vm.warp(block.timestamp + 48 hours);
        vm.expectRevert(DecisionExecutor.StaleDecision.selector);
        executor.execute(first);
        executor.execute(second);
        assertEq(usdg.balanceOf(proposer), 1e6, "the call ran once");
        assertTrue(executor.getChange(second).executed);
        assertFalse(executor.getChange(first).executed);
    }

    /// Decisions about other calls, or of another kind about the same subject, leave a queued change alone.
    function test_aChangeRunsWhenNothingNewerWasDecidedAboutItsCall() public {
        usdg.mint(address(executor), 10e6);
        bytes memory data = abi.encodeCall(DecisionExecutor.transfer, (proposer, 1e6));
        (, uint256 changeId) = _adoptAndQueue(data);
        bytes32 subject = executor.changeSubject(address(executor), data);
        _decide(DecisionLog.Kind.Grade, subject, bytes32(0), 9_000);
        bytes memory otherCall = abi.encodeCall(DecisionExecutor.transfer, (proposer, 2e6));
        _decide(DecisionLog.Kind.Change, executor.changeSubject(address(executor), otherCall), bytes32(0), 9_000);

        vm.warp(block.timestamp + 48 hours);
        executor.execute(changeId);
        assertEq(usdg.balanceOf(proposer), 1e6);
    }

    /// A superseded change stays queued until it expires; it can still be vetoed, and a veto still shuts its call.
    function test_aSupersededChangeExpiresUnrunAndCanBeVetoed() public {
        bytes memory data = abi.encodeCall(DecisionExecutor.transfer, (proposer, 1e6));
        (, uint256 changeId) = _adoptAndQueue(data);
        _decide(DecisionLog.Kind.Change, executor.changeSubject(address(executor), data), bytes32(0), 9_000);

        vm.warp(block.timestamp + 48 hours + executor.GRACE_PERIOD() + 1);
        vm.expectRevert(DecisionExecutor.Expired.selector);
        executor.execute(changeId);
        vm.prank(guardian);
        executor.veto(changeId);
        assertTrue(executor.vetoed(address(executor), DecisionExecutor.transfer.selector));
    }

    // Only the side a grade went against disputes it, and only the worker's own dispute stakes it (reported
    // 6 December 2026).

    address internal poster = makeAddr("poster");
    address internal house = makeAddr("house");

    function _stakedBoard() internal returns (TaskBoard board, WorkerStaking staking) {
        TestBRAIN brainToken = new TestBRAIN(address(this), 1_000_000e18);
        staking = new WorkerStaking(IERC20(address(brainToken)), address(this), STAKE, 3 days, 2_000);
        board = new TaskBoard(
            IERC20(address(usdg)),
            decisionLog,
            new ModelRegistry(address(this)),
            staking,
            address(this),
            guardian,
            TaskBoard.Config(1_500, 8_000, 8_000, 30 minutes, 3 days, 6 hours, 6 hours, 6 hours, 1e6)
        );
        staking.setSlasher(address(board), true);
        board.setWorkerAllowed(worker, true);
        brainToken.transfer(worker, STAKE);
        vm.startPrank(worker);
        brainToken.approve(address(staking), STAKE);
        staking.stake(STAKE, 1e6);
        vm.stopPrank();
        for (uint256 i; i < 2; i++) {
            address account = i == 0 ? poster : worker;
            usdg.mint(account, 100e6);
            vm.prank(account);
            usdg.approve(address(board), type(uint256).max);
        }
    }

    /// Posted by `by`, hired to the staked worker, delivered and graded.
    function _graded(TaskBoard board, address by, bool accept) internal returns (uint256 id) {
        vm.prank(by);
        id = board.post(10e6, uint64(block.timestamp + 1 days), 0, "");
        bytes32 subject = board.subjectOf(id);
        uint256 d = _decide(DecisionLog.Kind.Hire, subject, bytes32(uint256(uint160(worker))), 9_000);
        vm.prank(brain);
        board.hire(id, d);
        vm.prank(worker);
        board.submit(id, keccak256("work"), "");
        d = _decide(DecisionLog.Kind.Grade, subject, accept ? YES : bytes32(0), 9_000);
        vm.prank(brain);
        board.grade(id, d);
    }

    function _rule(TaskBoard board, uint256 id, bool pay) internal {
        uint256 d = _decide(DecisionLog.Kind.Ruling, board.subjectOf(id), pay ? YES : bytes32(0), 9_000);
        vm.prank(brain);
        board.rule(id, d);
    }

    /// On 3.6.0 a poster could dispute a rejection first: that spent the task's one dispute, the worker's own
    /// dispute was refused, and a ruling against the work slashed nobody. A colluding poster gave a staked worker a
    /// free second look at every rejection.
    function test_aPosterCannotSpendTheDisputeOfARejection() public {
        (TaskBoard board, WorkerStaking staking) = _stakedBoard();
        uint256 id = _graded(board, poster, false);

        vm.prank(poster);
        vm.expectRevert(TaskBoard.NotDisputant.selector);
        board.dispute(id);

        vm.prank(worker);
        board.dispute(id);
        assertTrue(board.get(id).disputedByModel);
        _rule(board, id, false);
        assertEq(staking.get(worker).staked, STAKE - STAKE / 5, "the worker's own dispute, lost, is slashed");
        assertEq(usdg.balanceOf(poster), 100e6);
    }

    /// On 3.6.0 a worker that posted its own task could never be slashed: any dispute from the poster's account
    /// counted as the poster's. A rejection can now be disputed only from the worker's side, so it is the worker's.
    function test_aWorkerPostingItsOwnTaskDisputesAsTheWorker() public {
        (TaskBoard board, WorkerStaking staking) = _stakedBoard();
        uint256 id = _graded(board, worker, false);

        vm.prank(worker);
        board.dispute(id);
        assertTrue(board.get(id).disputedByModel);
        _rule(board, id, false);
        assertEq(staking.get(worker).staked, STAKE - STAKE / 5);
    }

    /// The poster disputes an acceptance; the worker cannot, and a confident refund on the poster's dispute
    /// leaves the worker's stake alone, since the worker disputed nothing.
    function test_anAcceptanceIsDisputedOnlyByThePosterAndNeverSlashes() public {
        (TaskBoard board, WorkerStaking staking) = _stakedBoard();
        uint256 id = _graded(board, poster, true);

        vm.prank(worker);
        vm.expectRevert(TaskBoard.NotDisputant.selector);
        board.dispute(id);

        vm.prank(poster);
        board.dispute(id);
        assertFalse(board.get(id).disputedByModel);
        _rule(board, id, false);
        assertEq(staking.get(worker).staked, STAKE);
        assertEq(usdg.balanceOf(poster), 100e6, "the poster's dispute refunded it");
        assertEq(staking.held(worker), 0);
    }

    /// On 3.6.0 the house disputing as the payee of a worker paid in stock counted as the worker's dispute and
    /// could slash a worker that never disputed. It still may dispute the rejection for the worker, without that.
    function test_theHouseDisputingAsPayeeDoesNotStakeTheWorker() public {
        (TaskBoard board, WorkerStaking staking) = _stakedBoard();
        PayoutPreferences payouts = new PayoutPreferences();
        board.setPayouts(payouts, house);
        vm.prank(worker);
        payouts.set(makeAddr("nvda"), makeAddr("worker-on-parent"));
        uint256 id = _graded(board, poster, false);
        assertEq(board.get(id).payee, house);

        vm.prank(house);
        board.dispute(id);
        assertFalse(board.get(id).disputedByModel);
        _rule(board, id, false);
        assertEq(staking.get(worker).staked, STAKE, "no slash: the worker did not dispute");
    }

    /// Whichever side disputes, the only slash is a confident ruling against the worker's own dispute of a rejection.
    function testFuzz_onlyTheWorkersOwnLostDisputeOfARejectionSlashes(bool accept, uint8 who, bool pay) public {
        (TaskBoard board, WorkerStaking staking) = _stakedBoard();
        PayoutPreferences payouts = new PayoutPreferences();
        board.setPayouts(payouts, house);
        bool inStock = who % 4 == 3;
        if (inStock) {
            vm.prank(worker);
            payouts.set(makeAddr("nvda"), makeAddr("worker-on-parent"));
        }
        uint256 id = _graded(board, poster, accept);
        address[3] memory sides = [poster, worker, board.get(id).payee];
        address by = sides[who % 3];

        bool allowed = accept ? by == poster : by != poster;
        vm.prank(by);
        if (!allowed) vm.expectRevert(TaskBoard.NotDisputant.selector);
        board.dispute(id);
        if (!allowed) return;
        _rule(board, id, pay);
        bool slashed = !accept && by == worker && !pay;
        assertEq(staking.get(worker).staked, slashed ? STAKE - STAKE / 5 : STAKE);
    }
}
