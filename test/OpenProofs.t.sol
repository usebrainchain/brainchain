// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {PayoutPreferences} from "../src/PayoutPreferences.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {MockERC20} from "./MockERC20.sol";

/// A board with staking, a house model, an allow-listed staked worker, a staked worker that is not allow-listed and
/// an account with no stake at all. This contract owns the DecisionLog, so it is the admin.
abstract contract OpenProofsSetup is Test {
    bytes32 internal constant YES = bytes32(uint256(1));
    bytes32 internal constant NO = bytes32(0);
    bytes32 internal constant HOUSE = keccak256("claude");
    uint128 internal constant BOUNTY = 5e6;
    uint128 internal constant STAKE = 250_000e18;
    /// The statement hash the brain and the check derive from a Lean task's pinned block, as they hash it.
    bytes32 internal constant STATEMENT =
        keccak256('{"commit":"9097e2f9d4d1e8d0c7a5b3f1e2d4c6b8a0f1e3d5","decl":"Erdos1.erdos_1","kind":"proof"}');
    bytes32 internal constant RESULT = keccak256("import FormalConjectures.ErdosProblems.1\n\ntheorem OMA.solution");
    bytes32 internal constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
    bytes32 internal constant VERDICT_TYPEHASH =
        keccak256("Verdict(uint256 taskId,address worker,bytes32 proofHash,bytes32 statementHash,bool accepted)");
    uint256 internal constant SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141;

    uint256 internal checkerKey = 0xC4ECC;
    address internal checker = vm.addr(checkerKey);
    address internal brain = makeAddr("brain");
    address internal guardian = makeAddr("guardian");
    address internal poster = makeAddr("poster");
    address internal houseAccount = makeAddr("house-account");
    address internal solver = makeAddr("solver");
    address internal staked = makeAddr("staked");
    address internal stakedOnly = makeAddr("staked-not-allowed");
    address internal feeRouter = makeAddr("fee-router");

    MockERC20 internal usdg;
    MockERC20 internal brainToken;
    DecisionLog internal decisionLog;
    ModelRegistry internal registry;
    DecisionExecutor internal executor;
    WorkerStaking internal staking;
    TaskBoard internal board;

    function setUp() public virtual {
        vm.warp(1_800_000_000);
        usdg = new MockERC20();
        brainToken = new MockERC20();
        decisionLog = new DecisionLog(address(this), brain);
        registry = new ModelRegistry(address(this));
        registry.setModel(HOUSE, houseAccount, 0.4e6, true);
        executor = new DecisionExecutor(decisionLog, IERC20(address(usdg)), guardian, 6_000, 48 hours, 5, 2e6, 10e6);
        staking = new WorkerStaking(IERC20(address(brainToken)), address(this), STAKE, 3 days, 2_000);
        board = _board(staking);
        staking.setSlasher(address(board), true);
        registry.setOwner(address(executor));
        vm.prank(guardian);
        executor.bindBoard(board);
        vm.prank(address(executor));
        board.setWorkerAllowed(staked, true);
        _stake(staked);
        _stake(stakedOnly);
        board.setVerdictSigner(checker);

        usdg.mint(poster, 1_000e6);
        vm.prank(poster);
        usdg.approve(address(board), type(uint256).max);
    }

    function _board(WorkerStaking staking_) internal returns (TaskBoard) {
        return
            new TaskBoard(
                IERC20(address(usdg)), decisionLog, registry, staking_, address(executor), guardian, _config()
            );
    }

    function _config() internal pure returns (TaskBoard.Config memory) {
        return TaskBoard.Config({
            hireThresholdBps: 7_000,
            gradeThresholdBps: 7_000,
            ruleThresholdBps: 7_000,
            minDuration: 1 hours,
            maxDuration: 7 days,
            gradeWindow: 6 hours,
            disputeWindow: 1 hours,
            ruleWindow: 6 hours,
            minBounty: 1e6
        });
    }

    function _stake(address account) internal {
        brainToken.mint(account, STAKE);
        vm.startPrank(account);
        brainToken.approve(address(staking), STAKE);
        staking.stake(STAKE, 1e6);
        vm.stopPrank();
    }

    function idOf(address account) internal pure returns (bytes32) {
        return bytes32(uint256(uint160(account)));
    }

    function postRuleGraded() internal returns (uint256 id) {
        vm.prank(poster);
        id = board.postRuleGraded(BOUNTY, uint64(block.timestamp + 1 days), keccak256("brief"), STATEMENT, "data:brief");
    }

    function postPlain() internal returns (uint256 id) {
        vm.prank(poster);
        id = board.post(BOUNTY, uint64(block.timestamp + 1 days), keccak256("brief"), "data:brief");
    }

    function decide(DecisionLog.Kind kind, uint256 id, bytes32 answer, uint16 bps) internal returns (uint256) {
        bytes32 subject = board.subjectOf(id);
        vm.prank(brain);
        return decisionLog.record(kind, subject, keccak256("input"), answer, bps, 0, "");
    }

    function hire(uint256 id, bytes32 model) internal {
        uint256 d = decide(DecisionLog.Kind.Hire, id, model, 10_000);
        vm.prank(brain);
        board.hire(id, d);
    }

    function deliver(uint256 id, address account) internal {
        vm.prank(account);
        board.submit(id, RESULT, "data:result");
    }

    /// The digest computed here from the EIP-712 rules, not read from the board, so the format is pinned.
    function digestOf(TaskBoard b, uint256 id, address worker, bytes32 proof, bytes32 statement, bool accepted)
        internal
        view
        returns (bytes32)
    {
        bytes32 domain = keccak256(
            abi.encode(DOMAIN_TYPEHASH, keccak256("BrainChain TaskBoard"), keccak256("1"), block.chainid, address(b))
        );
        bytes32 verdict = keccak256(abi.encode(VERDICT_TYPEHASH, id, worker, proof, statement, accepted));
        return keccak256(abi.encodePacked("\x19\x01", domain, verdict));
    }

    function signed(uint256 key, bytes32 digest) internal pure returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        return abi.encodePacked(r, s, v);
    }

    /// The checker's pass for `worker`'s delivery of RESULT on task `id`.
    function pass(uint256 id, address worker) internal view returns (bytes memory) {
        return signed(checkerKey, digestOf(board, id, worker, RESULT, STATEMENT, true));
    }

    function grade(uint256 id, bytes32 answer, uint16 bps) internal {
        uint256 d = decide(DecisionLog.Kind.Grade, id, answer, bps);
        vm.prank(brain);
        board.grade(id, d);
    }

    function gradeWithVerdict(uint256 id, bytes32 answer, uint16 bps, bytes memory signature) internal {
        uint256 d = decide(DecisionLog.Kind.Grade, id, answer, bps);
        vm.prank(brain);
        board.gradeWithVerdict(id, d, signature);
    }

    function rule(uint256 id, bytes32 answer, uint16 bps) internal {
        uint256 d = decide(DecisionLog.Kind.Ruling, id, answer, bps);
        vm.prank(brain);
        board.rule(id, d);
    }

    function status(uint256 id) internal view returns (TaskBoard.Status) {
        return board.get(id).status;
    }

    /// A rule-graded task hired to `account` and delivered.
    function delivered(address account) internal returns (uint256 id) {
        id = postRuleGraded();
        hire(id, idOf(account));
        deliver(id, account);
    }
}

contract OpenProofsTest is OpenProofsSetup {
    // Posting.

    function test_aRuleGradedTaskPinsItsStatementWhenPosted() public {
        vm.expectEmit(true, true, false, false, address(board));
        emit TaskBoard.RuleGraded(1, STATEMENT);
        uint256 id = postRuleGraded();
        assertEq(board.get(id).statementHash, STATEMENT);
        assertEq(board.get(id).briefHash, keccak256("brief"));
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Open));
        assertEq(usdg.balanceOf(address(board)), BOUNTY);
        assertEq(board.get(postPlain()).statementHash, bytes32(0), "a plain post is not rule-graded");
    }

    function test_aRuleGradedTaskNeedsAStatement() public {
        vm.prank(poster);
        vm.expectRevert(TaskBoard.BadStatement.selector);
        board.postRuleGraded(BOUNTY, uint64(block.timestamp + 1 days), keccak256("brief"), bytes32(0), "");
    }

    function test_noRuleGradedTaskWhileNoSignerIsSet() public {
        board.setVerdictSigner(address(0));
        vm.prank(poster);
        vm.expectRevert(TaskBoard.NoVerdictSigner.selector);
        board.postRuleGraded(BOUNTY, uint64(block.timestamp + 1 days), keccak256("brief"), STATEMENT, "");
    }

    function test_aRuleGradedPostTakesTheBoardsOtherTerms() public {
        vm.prank(guardian);
        board.setPaused(true);
        vm.prank(poster);
        vm.expectRevert(TaskBoard.IsPaused.selector);
        board.postRuleGraded(BOUNTY, uint64(block.timestamp + 1 days), keccak256("brief"), STATEMENT, "");
        vm.prank(guardian);
        board.setPaused(false);

        vm.startPrank(poster);
        vm.expectRevert(TaskBoard.BadBounty.selector);
        board.postRuleGraded(1, uint64(block.timestamp + 1 days), keccak256("brief"), STATEMENT, "");
        vm.expectRevert(TaskBoard.BadDeadline.selector);
        board.postRuleGraded(BOUNTY, uint64(block.timestamp + 1), keccak256("brief"), STATEMENT, "");
        vm.stopPrank();
    }

    // The verdict signer.

    function test_onlyTheAdminNamesTheSigner() public {
        address next = makeAddr("next-checker");
        for (uint256 i; i < 4; i++) {
            address caller = [address(executor), brain, guardian, poster][i];
            vm.prank(caller);
            vm.expectRevert(TaskBoard.NotAdmin.selector);
            board.setVerdictSigner(next);
        }
        vm.expectEmit(true, false, false, false, address(board));
        emit TaskBoard.VerdictSignerSet(next);
        board.setVerdictSigner(next);
        assertEq(board.verdictSigner(), next);
    }

    /// The brain adopts a change naming its own key as the signer; the change runs and fails, since the board's
    /// owner is not the admin. So the brain never chooses the key that checks it.
    function test_theBrainCannotNameTheSignerThroughAChange() public {
        address own = makeAddr("brains-own-key");
        bytes memory data = abi.encodeCall(TaskBoard.setVerdictSigner, (own));
        bytes32 subject = executor.changeSubject(address(board), data);
        vm.prank(brain);
        uint256 d = decisionLog.record(DecisionLog.Kind.Change, subject, 0, YES, 10_000, 0, "");
        vm.prank(brain);
        uint256 change = executor.queue(d, address(board), data);
        vm.warp(block.timestamp + 48 hours);
        vm.expectRevert(
            abi.encodeWithSelector(
                DecisionExecutor.CallFailed.selector, abi.encodeWithSelector(TaskBoard.NotAdmin.selector)
            )
        );
        executor.execute(change);
        assertEq(board.verdictSigner(), checker);
    }

    function test_aRotatedSignersVerdictNoLongerProves() public {
        uint256 id = delivered(solver);
        bytes memory old = pass(id, solver);
        uint256 nextKey = 0xBEEF;
        board.setVerdictSigner(vm.addr(nextKey));

        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, old);
        board.proveVerdict(id, signed(nextKey, digestOf(board, id, solver, RESULT, STATEMENT, true)));
        assertTrue(board.get(id).verified);
    }

    /// Clearing the signer stops every pass not yet proven: the task refunds when its grade window closes.
    function test_clearingTheSignerStopsUnprovenPasses() public {
        uint256 id = delivered(solver);
        board.setVerdictSigner(address(0));
        bytes memory signature = pass(id, solver);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, signature);
        vm.warp(block.timestamp + 6 hours + 1);
        board.finalize(id);
        assertEq(usdg.balanceOf(poster), 1_000e6);
    }

    function test_theDomainNamesThisBoardOnThisChain() public {
        bytes32 domain = keccak256(
            abi.encode(
                DOMAIN_TYPEHASH, keccak256("BrainChain TaskBoard"), keccak256("1"), block.chainid, address(board)
            )
        );
        assertEq(board.DOMAIN_SEPARATOR(), domain);
        assertEq(board.VERDICT_TYPEHASH(), VERDICT_TYPEHASH);
        assertEq(
            board.verdictDigest(7, solver, RESULT, STATEMENT, true), digestOf(board, 7, solver, RESULT, STATEMENT, true)
        );
        vm.chainId(block.chainid + 1);
        assertTrue(board.DOMAIN_SEPARATOR() != domain, "a fork's chain id moves the domain");
    }

    /// The vector the lean-check service and verifiers test against, made with viem's `signTypedData`: task 42 on a
    /// board at 0x…B0A4D on chain 274663, delivered by 0x…A11CE, for the statement and the file hashed below.
    function test_theVerdictMatchesTheVectorViemSigns() public {
        vm.chainId(274663);
        address at = 0x00000000000000000000000000000000000B0A4D;
        deployCodeTo(
            "TaskBoard.sol:TaskBoard",
            abi.encode(usdg, decisionLog, registry, staking, executor, guardian, _config()),
            at
        );
        bytes32 statementHash =
            keccak256('{"commit":"9097e2f9d4d1e8d0c7a5b3f1e2d4c6b8a0f1e3d5","decl":"Erdos1.erdos_1","kind":"proof"}');
        bytes32 proofHash = keccak256("theorem OMA.solution : True := trivial\n");
        assertEq(statementHash, 0x75fe75236472cc540928e00ccf24b3e78d7398741ffff27e915a6a409554463f);
        assertEq(proofHash, 0xfd117adc49bb237e86595c2145c45262d0fc77de007314fc81c4d662fb1c71e7);

        bytes32 digest =
            TaskBoard(at).verdictDigest(42, 0x00000000000000000000000000000000000A11cE, proofHash, statementHash, true);
        assertEq(digest, 0x7a2aadfb529781e70ce0a10128d3f939ed3b726f086321d91f0e61f7c881e16d);
        bytes memory signature =
            hex"1fcaab247b6c18ccf72cbe9773d645c17ca51ab24759f55ea1f84d806057ccc66e5b780871f4698e759984967ea92af85001d003a079d9f817d51c9cb2846f161c";
        assertEq(signed(checkerKey, digest), signature);
        assertEq(checker, 0xec5c3be186a2889af28E30f75e6d0C5968Ce5899);
    }

    // Hiring.

    function test_aRuleGradedTaskHiresAnAccountWithNoStake() public {
        uint256 id = postRuleGraded();
        uint256 d = decide(DecisionLog.Kind.Hire, id, idOf(solver), 10_000);
        vm.expectEmit(true, true, true, false, address(board));
        emit TaskBoard.WorkerHired(id, idOf(solver), d);
        vm.prank(brain);
        board.hire(id, d);

        TaskBoard.Task memory t = board.get(id);
        assertEq(uint8(t.status), uint8(TaskBoard.Status.Hired));
        assertEq(t.model, idOf(solver));
        assertFalse(t.held, "no stake to hold");
        assertEq(staking.held(solver), 0);
        assertFalse(board.workerAllowed(solver));
    }

    function test_aStakedWorkerThatIsNotAllowListedIsHiredWithoutAHold() public {
        uint256 id = postRuleGraded();
        hire(id, idOf(stakedOnly));
        assertFalse(board.get(id).held);
        assertEq(staking.held(stakedOnly), 0, "its stake stays free to withdraw");
    }

    function test_anAllowListedStakedWorkerKeepsItsHold() public {
        uint256 id = postRuleGraded();
        hire(id, idOf(staked));
        assertTrue(board.get(id).held);
        assertEq(staking.held(staked), 1);

        deliver(id, staked);
        gradeWithVerdict(id, YES, 10_000, pass(id, staked));
        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        assertEq(staking.held(staked), 0, "released when the task settles");
        assertEq(usdg.balanceOf(staked), BOUNTY);
    }

    function test_anAllowListedWorkerBelowTheMinimumIsHiredWithoutAHold() public {
        vm.prank(staked);
        staking.requestUnstake(1);
        uint256 id = postRuleGraded();
        hire(id, idOf(staked));
        assertFalse(board.get(id).held);
        assertEq(staking.held(staked), 0);
    }

    function test_aRuleGradedTaskHiresHouseModelsAsBefore() public {
        uint256 id = postRuleGraded();
        hire(id, HOUSE);
        assertFalse(board.get(id).held);

        id = postRuleGraded();
        vm.prank(address(executor));
        registry.setModel(HOUSE, houseAccount, 0.4e6, false);
        uint256 d = decide(DecisionLog.Kind.Hire, id, HOUSE, 10_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.ModelInactive.selector);
        board.hire(id, d);

        d = decide(DecisionLog.Kind.Hire, id, keccak256("unknown"), 10_000);
        vm.prank(brain);
        vm.expectRevert(ModelRegistry.UnknownModel.selector);
        board.hire(id, d);
    }

    /// The allow-list path is unchanged for every other task.
    function test_aPlainTaskStillHiresOnlyAllowListedStakedWorkers() public {
        address[2] memory refused = [solver, stakedOnly];
        for (uint256 i; i < 2; i++) {
            uint256 id = postPlain();
            uint256 d = decide(DecisionLog.Kind.Hire, id, idOf(refused[i]), 10_000);
            vm.prank(brain);
            vm.expectRevert(TaskBoard.ModelInactive.selector);
            board.hire(id, d);
        }
        uint256 plain = postPlain();
        hire(plain, idOf(staked));
        assertTrue(board.get(plain).held);
        assertEq(staking.held(staked), 1);
    }

    function test_aBoardWithoutStakingHiresAnyAccountForARuleGradedTask() public {
        board = _board(WorkerStaking(address(0)));
        board.setVerdictSigner(checker);
        vm.prank(poster);
        usdg.approve(address(board), type(uint256).max);

        uint256 plain = postPlain();
        uint256 d = decide(DecisionLog.Kind.Hire, plain, idOf(solver), 10_000);
        vm.prank(brain);
        vm.expectRevert(ModelRegistry.UnknownModel.selector);
        board.hire(plain, d);

        uint256 id = delivered(solver);
        gradeWithVerdict(id, YES, 10_000, pass(id, solver));
        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        assertEq(usdg.balanceOf(solver), BOUNTY);
    }

    function test_aRuleGradedHireStillHoldsBelowThresholdOrWithNoAnswer() public {
        uint256 id = postRuleGraded();
        uint256 d = decide(DecisionLog.Kind.Hire, id, idOf(solver), 6_999);
        vm.prank(brain);
        board.hire(id, d);
        d = decide(DecisionLog.Kind.Hire, id, bytes32(0), 10_000);
        vm.prank(brain);
        board.hire(id, d);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Open));
    }

    function test_onlyTheHiredAccountDelivers() public {
        uint256 id = postRuleGraded();
        hire(id, idOf(solver));
        vm.prank(stakedOnly);
        vm.expectRevert(TaskBoard.NotWorker.selector);
        board.submit(id, RESULT, "");
        deliver(id, solver);
        assertEq(board.get(id).payee, solver);
        assertEq(board.get(id).resultHash, RESULT);
    }

    // Grading.

    function test_aPassPaysWithTheSignersVerdict() public {
        vm.prank(address(executor));
        board.setFee(500, feeRouter);
        uint256 id = delivered(solver);
        uint256 d = decide(DecisionLog.Kind.Grade, id, YES, 10_000);
        bytes memory signature = pass(id, solver);
        vm.expectEmit(true, true, true, false, address(board));
        emit TaskBoard.VerdictProven(id, solver, checker);
        vm.prank(brain);
        board.gradeWithVerdict(id, d, signature);
        TaskBoard.Task memory t = board.get(id);
        assertTrue(t.accepted);
        assertTrue(t.verified);

        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Paid));
        assertEq(usdg.balanceOf(solver), BOUNTY - BOUNTY / 20);
        assertEq(usdg.balanceOf(feeRouter), BOUNTY / 20);
    }

    function test_aPassWithoutAVerdictIsRefused() public {
        uint256 id = delivered(solver);
        uint256 d = decide(DecisionLog.Kind.Grade, id, YES, 10_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.NoVerdict.selector);
        board.grade(id, d);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Submitted), "the brain can grade again with the verdict");
        assertFalse(board.decisionUsed(d));
    }

    function test_aFailNeedsNoSignature() public {
        uint256 id = delivered(solver);
        grade(id, NO, 10_000);
        assertFalse(board.get(id).accepted);
        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        assertEq(usdg.balanceOf(poster), 1_000e6);
    }

    function test_aYesBelowTheBarIsAFailAndNeedsNoSignature() public {
        uint256 id = delivered(solver);
        grade(id, YES, 6_999);
        assertFalse(board.get(id).accepted);
    }

    function test_aProvenPassStillNeedsTheBrainsYes() public {
        uint256 id = delivered(solver);
        gradeWithVerdict(id, NO, 10_000, pass(id, solver));
        assertTrue(board.get(id).verified);
        assertFalse(board.get(id).accepted);
        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Refunded));
    }

    function test_theWorkerCanProveItsPassBeforeTheGrade() public {
        uint256 id = delivered(solver);
        vm.prank(solver);
        board.proveVerdict(id, pass(id, solver));
        grade(id, YES, 10_000);
        assertTrue(board.get(id).accepted);
    }

    function test_aVerdictIsProvenOnlyBetweenDeliveryAndSettlement() public {
        uint256 id = postRuleGraded();
        bytes memory signature = pass(id, solver);
        vm.expectRevert(TaskBoard.BadStatus.selector);
        board.proveVerdict(id, signature);
        hire(id, idOf(solver));
        vm.expectRevert(TaskBoard.BadStatus.selector);
        board.proveVerdict(id, signature);
        vm.expectRevert(TaskBoard.BadStatus.selector);
        board.proveVerdict(id + 1, signature);

        deliver(id, solver);
        gradeWithVerdict(id, YES, 10_000, signature);
        board.proveVerdict(id, signature);
        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        vm.expectRevert(TaskBoard.BadStatus.selector);
        board.proveVerdict(id, signature);
    }

    function test_gradeWithVerdictIsForDeliveredRuleGradedTasks() public {
        uint256 plain = postPlain();
        hire(plain, HOUSE);
        deliver(plain, houseAccount);
        uint256 d = decide(DecisionLog.Kind.Grade, plain, YES, 10_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.BadStatement.selector);
        board.gradeWithVerdict(plain, d, pass(plain, houseAccount));
        vm.expectRevert(TaskBoard.BadStatement.selector);
        board.proveVerdict(plain, pass(plain, houseAccount));

        uint256 id = postRuleGraded();
        hire(id, idOf(solver));
        d = decide(DecisionLog.Kind.Grade, id, YES, 10_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.BadStatus.selector);
        board.gradeWithVerdict(id, d, pass(id, solver));
    }

    function test_onlyTheBrainGradesWithAVerdict() public {
        uint256 id = delivered(solver);
        uint256 d = decide(DecisionLog.Kind.Grade, id, YES, 10_000);
        bytes memory signature = pass(id, solver);
        vm.prank(solver);
        vm.expectRevert(TaskBoard.NotBrain.selector);
        board.gradeWithVerdict(id, d, signature);
    }

    function test_aPlainTaskGradesAsBefore() public {
        uint256 id = postPlain();
        hire(id, HOUSE);
        deliver(id, houseAccount);
        grade(id, YES, 10_000);
        assertTrue(board.get(id).accepted);
        assertFalse(board.get(id).verified);
    }

    /// The verdict names the worker; a worker paid in stock is still paid through the house.
    function test_aWorkerPaidInStockIsPaidThroughTheHouse() public {
        PayoutPreferences payouts = new PayoutPreferences();
        address house = makeAddr("house");
        vm.prank(address(executor));
        board.setPayouts(payouts, house);
        vm.prank(solver);
        payouts.set(makeAddr("stock"), solver);

        uint256 id = delivered(solver);
        assertEq(board.get(id).payee, house);
        gradeWithVerdict(id, YES, 10_000, pass(id, solver));
        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        assertEq(usdg.balanceOf(house), BOUNTY);
    }

    // What a verdict binds.

    function test_aVerdictBindsTheSignerTaskWorkerResultStatementAndPass() public {
        uint256 id = delivered(solver);
        uint256 other = delivered(solver);
        bytes[7] memory wrong = [
            signed(0xBAD, digestOf(board, id, solver, RESULT, STATEMENT, true)),
            signed(checkerKey, digestOf(board, other, solver, RESULT, STATEMENT, true)),
            signed(checkerKey, digestOf(board, id, stakedOnly, RESULT, STATEMENT, true)),
            signed(checkerKey, digestOf(board, id, solver, keccak256("another file"), STATEMENT, true)),
            signed(checkerKey, digestOf(board, id, solver, RESULT, keccak256("another statement"), true)),
            signed(checkerKey, digestOf(board, id, solver, RESULT, STATEMENT, false)),
            signed(checkerKey, keccak256(abi.encode(id, solver, RESULT, STATEMENT, true)))
        ];
        for (uint256 i; i < wrong.length; i++) {
            vm.expectRevert(TaskBoard.BadVerdict.selector);
            board.proveVerdict(id, wrong[i]);
        }
        assertFalse(board.get(id).verified);
        board.proveVerdict(id, pass(id, solver));
        assertTrue(board.get(id).verified);
    }

    /// A worker that delivers another result than the file the check passed is not paid.
    function test_aPassForAnotherResultDoesNotPay() public {
        uint256 id = postRuleGraded();
        hire(id, idOf(solver));
        vm.prank(solver);
        board.submit(id, keccak256("not the file checked"), "");
        uint256 d = decide(DecisionLog.Kind.Grade, id, YES, 10_000);
        bytes memory signature = pass(id, solver);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.gradeWithVerdict(id, d, signature);
    }

    function test_aVerdictForThisBoardDoesNotProveOnAnother() public {
        TaskBoard twin = _board(staking);
        twin.setVerdictSigner(checker);
        staking.setSlasher(address(twin), true);
        vm.prank(poster);
        usdg.approve(address(twin), type(uint256).max);
        TaskBoard home = board;
        board = twin;
        uint256 id = delivered(solver);
        board = home;
        assertEq(id, delivered(solver), "the same task id on both boards");

        bytes memory here = pass(id, solver);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        twin.proveVerdict(id, here);
        board.proveVerdict(id, here);
    }

    function test_aVerdictForThisChainDoesNotProveOnAnother() public {
        uint256 id = delivered(solver);
        bytes memory here = pass(id, solver);
        uint256 chain = block.chainid;
        vm.chainId(chain + 1);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, here);
        vm.chainId(chain);
        board.proveVerdict(id, here);
    }

    function test_aMalleatedOrMisshapenSignatureIsRefused() public {
        uint256 id = delivered(solver);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(checkerKey, digestOf(board, id, solver, RESULT, STATEMENT, true));
        bytes32 highS = bytes32(SECP256K1_N - uint256(s));
        uint8 flipped = v == 27 ? 28 : 27;
        bytes[6] memory bad = [
            abi.encodePacked(r, highS, flipped),
            abi.encodePacked(r, s, v + 2),
            abi.encodePacked(r, bytes32(uint256(s) | (uint256(v - 27) << 255))),
            abi.encodePacked(r, s, v, uint8(0)),
            abi.encodePacked(r, s),
            bytes("")
        ];
        for (uint256 i; i < bad.length; i++) {
            vm.expectRevert(TaskBoard.BadVerdict.selector);
            board.proveVerdict(id, bad[i]);
        }
        board.proveVerdict(id, abi.encodePacked(r, s, v));
    }

    // Disputes on a rule-graded task follow the side rule; a ruling pays only a proven pass.

    function test_thePosterDisputesAPassAndAConfidentRulingRefunds() public {
        uint256 id = delivered(solver);
        gradeWithVerdict(id, YES, 10_000, pass(id, solver));
        vm.prank(solver);
        vm.expectRevert(TaskBoard.NotDisputant.selector);
        board.dispute(id);
        vm.prank(poster);
        board.dispute(id);
        rule(id, NO, 9_000);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Refunded));
        assertEq(usdg.balanceOf(poster), 1_000e6);
    }

    function test_anUnsureRulingLeavesAProvenPassToPay() public {
        uint256 id = delivered(solver);
        gradeWithVerdict(id, YES, 10_000, pass(id, solver));
        vm.prank(poster);
        board.dispute(id);
        rule(id, NO, 6_999);
        assertEq(usdg.balanceOf(solver), BOUNTY);
    }

    function test_aRulingCannotPayAFailWithoutAProvenPass() public {
        uint256 id = delivered(solver);
        grade(id, NO, 10_000);
        vm.prank(poster);
        vm.expectRevert(TaskBoard.NotDisputant.selector);
        board.dispute(id);
        vm.prank(solver);
        board.dispute(id);
        assertTrue(board.get(id).disputedByModel);

        uint256 d = decide(DecisionLog.Kind.Ruling, id, YES, 10_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.NoVerdict.selector);
        board.rule(id, d);

        vm.prank(solver);
        board.proveVerdict(id, pass(id, solver));
        vm.prank(brain);
        board.rule(id, d);
        assertEq(usdg.balanceOf(solver), BOUNTY);
    }

    function test_aDisputeLeftUnruledSettlesOnTheGrade() public {
        uint256 id = delivered(solver);
        gradeWithVerdict(id, YES, 10_000, pass(id, solver));
        vm.prank(poster);
        board.dispute(id);
        vm.warp(block.timestamp + 6 hours + 1);
        board.finalize(id);
        assertEq(usdg.balanceOf(solver), BOUNTY);
    }

    /// The stake is at risk only where it was held: an open hire that disputes and loses is not slashed.
    function test_onlyAHeldStakeIsSlashed() public {
        uint256 id = delivered(stakedOnly);
        grade(id, NO, 10_000);
        vm.prank(stakedOnly);
        board.dispute(id);
        rule(id, NO, 10_000);
        assertEq(staking.get(stakedOnly).staked, STAKE, "not held, not slashed");

        id = delivered(staked);
        grade(id, NO, 10_000);
        vm.prank(staked);
        board.dispute(id);
        rule(id, NO, 10_000);
        assertEq(staking.get(staked).staked, STAKE - STAKE / 5, "held as on any task, and slashed");
        assertEq(staking.held(staked), 0);
    }

    function test_appealsPayOnlyAProvenPass() public {
        vm.prank(address(executor));
        board.setAppealConfig(TaskBoard.AppealConfig({window: 1 days, bondBps: 2_500}));
        usdg.mint(solver, BOUNTY);
        vm.prank(solver);
        usdg.approve(address(board), type(uint256).max);

        // A pass, refunded on the poster's dispute, then overturned on the worker's appeal: proven at the grade.
        uint256 id = delivered(solver);
        gradeWithVerdict(id, YES, 10_000, pass(id, solver));
        vm.prank(poster);
        board.dispute(id);
        rule(id, NO, 9_000);
        vm.prank(solver);
        board.appeal(id);
        uint256 d = decide(DecisionLog.Kind.Ruling, id, YES, 9_000);
        vm.prank(brain);
        board.ruleAppeal(id, d);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Paid));

        // A fail the ruling upheld: the appeal can overturn it only once the pass is proven.
        id = delivered(solver);
        grade(id, NO, 10_000);
        vm.prank(solver);
        board.dispute(id);
        rule(id, NO, 9_000);
        vm.prank(solver);
        board.appeal(id);
        d = decide(DecisionLog.Kind.Ruling, id, YES, 9_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.NoVerdict.selector);
        board.ruleAppeal(id, d);
        board.proveVerdict(id, pass(id, solver));
        vm.prank(brain);
        board.ruleAppeal(id, d);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Paid));

        // A ruling to pay a fail needs the pass before the ruling, so an appeal window never opens on an unproven pay.
        id = delivered(solver);
        grade(id, NO, 10_000);
        vm.prank(solver);
        board.dispute(id);
        d = decide(DecisionLog.Kind.Ruling, id, YES, 9_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.NoVerdict.selector);
        board.rule(id, d);
        vm.warp(block.timestamp + 6 hours + 1);
        board.finalize(id);
        assertEq(uint8(status(id)), uint8(TaskBoard.Status.Refunded));
    }

    // Both keys.

    /// The brain key alone hires an account it holds, has it deliver, and tries every way to pay it.
    function test_theBrainKeyAloneCannotPayItself() public {
        uint256 ownKey = 0xB0B;
        address own = vm.addr(ownKey);
        uint256 id = postRuleGraded();
        hire(id, idOf(own));
        deliver(id, own);

        uint256 d = decide(DecisionLog.Kind.Grade, id, YES, 10_000);
        vm.startPrank(brain);
        vm.expectRevert(TaskBoard.NoVerdict.selector);
        board.grade(id, d);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.gradeWithVerdict(id, d, signed(ownKey, digestOf(board, id, own, RESULT, STATEMENT, true)));
        vm.stopPrank();

        grade(id, NO, 10_000);
        vm.prank(own);
        board.dispute(id);
        d = decide(DecisionLog.Kind.Ruling, id, YES, 10_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.NoVerdict.selector);
        board.rule(id, d);

        vm.warp(block.timestamp + 6 hours + 1);
        board.finalize(id);
        assertEq(usdg.balanceOf(own), 0);
        assertEq(usdg.balanceOf(poster), 1_000e6);
    }

    /// The signer alone signs a pass for an account it holds: it cannot hire it, and its pass does not fit the
    /// worker the brain hired.
    function test_theSignerKeyAloneCannotPayItself() public {
        address own = makeAddr("signers-own-account");
        uint256 id = postRuleGraded();
        uint256 d = decide(DecisionLog.Kind.Hire, id, idOf(own), 10_000);
        vm.prank(own);
        vm.expectRevert(TaskBoard.NotBrain.selector);
        board.hire(id, d);

        uint256 other = delivered(solver);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(other, signed(checkerKey, digestOf(board, other, own, RESULT, STATEMENT, true)));
        // A pass for the hired worker's file proves, and the brain still decides: its fail refunds the poster.
        board.proveVerdict(other, pass(other, solver));
        grade(other, NO, 10_000);
        vm.warp(block.timestamp + 1 days + 1);
        board.finalize(id);
        board.finalize(other);
        assertEq(usdg.balanceOf(own), 0);
        assertEq(usdg.balanceOf(poster), 1_000e6);
    }

    // Fuzz: any change to what was signed, or any other key, fails; only the exact pass proves.

    function testFuzz_onlyTheExactPassProves(
        uint256 key,
        uint256 taskId,
        address worker,
        bytes32 proof,
        bytes32 statement,
        bool accepted
    ) public {
        key = bound(key, 1, SECP256K1_N - 1);
        uint256 id = delivered(solver);
        bool exact = key == checkerKey && taskId == id && worker == solver && proof == RESULT && statement == STATEMENT
            && accepted;
        bytes memory signature = signed(key, digestOf(board, taskId, worker, proof, statement, accepted));
        if (!exact) vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, signature);
        assertEq(board.get(id).verified, exact);
    }

    function testFuzz_aWrongSignerNeverProves(uint256 key) public {
        key = bound(key, 1, SECP256K1_N - 1);
        vm.assume(key != checkerKey);
        uint256 id = delivered(solver);
        bytes memory signature = signed(key, digestOf(board, id, solver, RESULT, STATEMENT, true));
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, signature);
    }

    function testFuzz_aPassForOneTaskDoesNotProveAnother(uint8 tasks, uint8 from, uint8 to) public {
        tasks = uint8(bound(tasks, 2, 6));
        uint256[] memory ids = new uint256[](tasks);
        for (uint256 i; i < tasks; i++) {
            ids[i] = delivered(solver);
        }
        uint256 a = ids[from % tasks];
        uint256 b = ids[to % tasks];
        bytes memory signature = pass(a, solver);
        if (a != b) vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(b, signature);
    }

    function testFuzz_aPassForOneWorkerDoesNotPayAnother(address worker) public {
        vm.assume(worker != solver);
        uint256 id = delivered(solver);
        bytes memory signature = signed(checkerKey, digestOf(board, id, worker, RESULT, STATEMENT, true));
        uint256 d = decide(DecisionLog.Kind.Grade, id, YES, 10_000);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.gradeWithVerdict(id, d, signature);
    }

    /// A settled task's pass cannot be replayed on it, nor on any later task, whatever its id.
    function testFuzz_aSpentPassDoesNotReplay(uint8 later) public {
        uint256 id = delivered(solver);
        bytes memory signature = pass(id, solver);
        gradeWithVerdict(id, YES, 10_000, signature);
        vm.warp(block.timestamp + 1 hours + 1);
        board.finalize(id);
        vm.expectRevert(TaskBoard.BadStatus.selector);
        board.proveVerdict(id, signature);

        uint256 next = id;
        for (uint256 i; i <= later % 4; i++) {
            next = delivered(solver);
        }
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(next, signature);
    }

    /// The other valid signature of the same digest (s replaced by n - s) is refused, so a pass has one encoding.
    function testFuzz_aMalleatedPassIsRefused(uint256 key) public {
        checkerKey = bound(key, 1, SECP256K1_N - 1);
        board.setVerdictSigner(vm.addr(checkerKey));
        uint256 id = delivered(solver);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(checkerKey, digestOf(board, id, solver, RESULT, STATEMENT, true));
        bytes memory twin = abi.encodePacked(r, bytes32(SECP256K1_N - uint256(s)), v == 27 ? uint8(28) : uint8(27));
        assertEq(
            ecrecover(
                digestOf(board, id, solver, RESULT, STATEMENT, true),
                v == 27 ? 28 : 27,
                r,
                bytes32(SECP256K1_N - uint256(s))
            ),
            vm.addr(checkerKey),
            "the twin recovers to the signer"
        );
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, twin);
        board.proveVerdict(id, abi.encodePacked(r, s, v));
    }

    function testFuzz_signatureBytesNeverProveWithoutTheSigner(bytes calldata signature) public {
        uint256 id = delivered(solver);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, signature);
    }

    function testFuzz_aPassOnAnotherChainDoesNotProve(uint64 chain) public {
        vm.assume(chain != block.chainid && chain != 0);
        uint256 id = delivered(solver);
        uint256 home = block.chainid;
        vm.chainId(chain);
        bytes memory there = pass(id, solver);
        vm.chainId(home);
        vm.expectRevert(TaskBoard.BadVerdict.selector);
        board.proveVerdict(id, there);
    }
}
