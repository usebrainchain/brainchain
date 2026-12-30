// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {StdInvariant} from "forge-std/StdInvariant.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {RewardDistributor} from "../src/rewards/RewardDistributor.sol";
import {TestBRAIN} from "../src/testnet/TestBRAIN.sol";
import {MockERC20} from "./MockERC20.sol";
import {MockAttestation} from "./AttestedBrain.t.sol";

/// Builds the verifier output a quote decodes to, for any key.
abstract contract QuoteBuilder is Test {
    bytes internal mrtd = _fill(48, 0x11);
    bytes internal rtmrs = _fill(144, 0x22);
    bytes internal rtmr3 = _fill(48, 0x33);

    function _fill(uint256 length, bytes1 value) internal pure returns (bytes memory out) {
        out = new bytes(length);
        for (uint256 i; i < length; ++i) {
            out[i] = value;
        }
    }

    function _output(bytes32 nonce, address key) internal view returns (bytes memory) {
        bytes memory header = new bytes(11);
        header[1] = 0x04;
        header[3] = 0x02;
        return abi.encodePacked(
            header, new bytes(136), mrtd, _fill(144, 0x00), rtmrs, rtmr3, nonce, bytes32(uint256(uint160(key)))
        );
    }
}

/// Daily re-attestation: the brain key records only while its attestation is fresh, once attestation is open.
contract ReattestationTest is QuoteBuilder {
    DecisionLog internal dlog;
    MockAttestation internal verifier;
    address internal owner = makeAddr("owner");
    address internal brainKey = makeAddr("brain");
    address internal enclaveKey = makeAddr("enclave");
    address internal otherKey = makeAddr("other");

    function setUp() public {
        vm.warp(1_800_000_000);
        dlog = new DecisionLog(owner, brainKey);
        verifier = new MockAttestation();
        vm.startPrank(owner);
        dlog.setAttestation(verifier);
        dlog.allowImage(keccak256(abi.encodePacked(mrtd, rtmrs)), true);
        dlog.allowApp(keccak256(rtmr3), true);
        vm.stopPrank();
    }

    function _attest(address key) internal {
        verifier.set(true, _output(dlog.attestationNonce(), key));
        dlog.attestBrain(hex"00");
    }

    function _record(address who) internal returns (uint256) {
        vm.prank(who);
        return dlog.record(DecisionLog.Kind.Grade, bytes32(uint256(1)), 0, bytes32(0), 9_000, 0, "");
    }

    function test_defaultsAndBounds() public view {
        assertEq(dlog.maxAttestationAge(), 25 hours);
        assertEq(dlog.MIN_ATTESTATION_AGE(), 6 hours);
        assertEq(dlog.MAX_ATTESTATION_AGE(), 7 days);
        assertEq(dlog.attestedAt(), block.timestamp, "the key named at deployment starts its window then");
    }

    function test_attestationStampsTheTime() public {
        vm.warp(block.timestamp + 3 hours);
        _attest(enclaveKey);
        assertEq(dlog.attestedAt(), block.timestamp);
        assertEq(dlog.brain(), enclaveKey);
    }

    function test_theBrainKeyRecordsUpToTheEndOfItsWindowAndNotAfter() public {
        _attest(enclaveKey);
        uint256 at = block.timestamp;
        vm.warp(at + 25 hours);
        _record(enclaveKey);
        vm.warp(at + 25 hours + 1);
        vm.expectRevert(DecisionLog.AttestationTooOld.selector);
        _record(enclaveKey);
    }

    function test_theSameKeyReattestingKeepsTheBrainAndMovesTimeAndNonce() public {
        _attest(enclaveKey);
        uint256 nonceBefore = uint256(dlog.attestationNonce());
        uint256 countBefore = dlog.attestations();
        vm.warp(block.timestamp + 24 hours);
        _attest(enclaveKey);
        assertEq(dlog.brain(), enclaveKey);
        assertEq(dlog.attestedAt(), block.timestamp);
        assertEq(dlog.attestations(), countBefore + 1);
        assertTrue(uint256(dlog.attestationNonce()) != nonceBefore);
        // The 25 hours restart from the second attestation.
        vm.warp(block.timestamp + 25 hours);
        _record(enclaveKey);
    }

    function test_aStaleKeyIsRevivedByAnyoneSubmittingItsFreshQuote() public {
        _attest(enclaveKey);
        vm.warp(block.timestamp + 26 hours);
        vm.expectRevert(DecisionLog.AttestationTooOld.selector);
        _record(enclaveKey);
        _attest(enclaveKey);
        _record(enclaveKey);
    }

    function test_aQuoteForAnotherKeyReplacesTheBrainAndTheOldKeyCannotRecord() public {
        _attest(enclaveKey);
        vm.warp(block.timestamp + 1 hours);
        _attest(otherKey);
        assertEq(dlog.brain(), otherKey);
        vm.expectRevert(DecisionLog.NotBrain.selector);
        _record(enclaveKey);
        _record(otherKey);
    }

    function test_theKeyNamedAtDeploymentMustAttestWithinItsFirstWindow() public {
        vm.warp(block.timestamp + 25 hours);
        _record(brainKey);
        vm.warp(block.timestamp + 1);
        vm.expectRevert(DecisionLog.AttestationTooOld.selector);
        _record(brainKey);
    }

    function test_setBrainClosesAttestationSoFreshnessNoLongerApplies() public {
        _attest(enclaveKey);
        vm.prank(owner);
        dlog.setBrain(otherKey);
        assertEq(address(dlog.attestation()), address(0));
        assertEq(dlog.attestedAt(), block.timestamp, "an owner-named key starts its window when named");
        vm.warp(block.timestamp + 365 days);
        _record(otherKey);
    }

    function test_reopeningAttestationHoldsAnOwnerNamedKeyToItsWindow() public {
        vm.prank(owner);
        dlog.setBrain(otherKey);
        vm.warp(block.timestamp + 30 days);
        vm.prank(owner);
        dlog.setAttestation(verifier);
        vm.expectRevert(DecisionLog.AttestationTooOld.selector);
        _record(otherKey);
        _attest(enclaveKey);
        _record(enclaveKey);
    }

    function test_onlyTheOwnerSetsTheAge() public {
        vm.expectRevert(DecisionLog.NotOwner.selector);
        dlog.setMaxAttestationAge(12 hours);
        vm.prank(brainKey);
        vm.expectRevert(DecisionLog.NotOwner.selector);
        dlog.setMaxAttestationAge(12 hours);
        vm.prank(owner);
        dlog.setMaxAttestationAge(12 hours);
        assertEq(dlog.maxAttestationAge(), 12 hours);
    }

    function test_theAgeStaysBetweenSixHoursAndSevenDays() public {
        vm.startPrank(owner);
        vm.expectRevert(DecisionLog.BadAttestationAge.selector);
        dlog.setMaxAttestationAge(6 hours - 1);
        vm.expectRevert(DecisionLog.BadAttestationAge.selector);
        dlog.setMaxAttestationAge(7 days + 1);
        vm.expectRevert(DecisionLog.BadAttestationAge.selector);
        dlog.setMaxAttestationAge(0);
        vm.expectRevert(DecisionLog.BadAttestationAge.selector);
        dlog.setMaxAttestationAge(type(uint64).max);
        dlog.setMaxAttestationAge(6 hours);
        assertEq(dlog.maxAttestationAge(), 6 hours);
        dlog.setMaxAttestationAge(7 days);
        assertEq(dlog.maxAttestationAge(), 7 days);
        vm.stopPrank();
    }

    function test_changingTheAgeMovesTheWindowOfTheCurrentAttestation() public {
        _attest(enclaveKey);
        vm.warp(block.timestamp + 10 hours);
        vm.prank(owner);
        dlog.setMaxAttestationAge(6 hours);
        vm.expectRevert(DecisionLog.AttestationTooOld.selector);
        _record(enclaveKey);
        vm.prank(owner);
        dlog.setMaxAttestationAge(12 hours);
        _record(enclaveKey);
    }

    function test_aFailedAttestationDoesNotMoveTheTime() public {
        _attest(enclaveKey);
        uint256 at = dlog.attestedAt();
        vm.warp(block.timestamp + 5 hours);
        verifier.set(false, _output(dlog.attestationNonce(), enclaveKey));
        vm.expectRevert(DecisionLog.QuoteRejected.selector);
        dlog.attestBrain(hex"00");
        verifier.set(true, _output(bytes32(0), enclaveKey));
        vm.expectRevert(DecisionLog.StaleQuote.selector);
        dlog.attestBrain(hex"00");
        assertEq(dlog.attestedAt(), at);
    }

    function test_theEventNamesTheNewAge() public {
        vm.expectEmit(false, false, false, true, address(dlog));
        emit DecisionLog.MaxAttestationAgeSet(48 hours);
        vm.prank(owner);
        dlog.setMaxAttestationAge(48 hours);
    }

    /// The key stops recording exactly when the window ends, for any age the owner may set and any attestation time.
    function testFuzz_recordFollowsTheWindow(uint64 age, uint32 sinceAttest) public {
        age = uint64(bound(age, 6 hours, 7 days));
        vm.prank(owner);
        dlog.setMaxAttestationAge(age);
        _attest(enclaveKey);
        vm.warp(block.timestamp + sinceAttest);
        if (sinceAttest <= age) {
            _record(enclaveKey);
        } else {
            vm.expectRevert(DecisionLog.AttestationTooOld.selector);
            _record(enclaveKey);
        }
    }

    function testFuzz_anyAgeOutsideTheBoundsIsRefused(uint64 age) public {
        vm.assume(age < 6 hours || age > 7 days);
        vm.prank(owner);
        vm.expectRevert(DecisionLog.BadAttestationAge.selector);
        dlog.setMaxAttestationAge(age);
        assertEq(dlog.maxAttestationAge(), 25 hours);
    }

    function testFuzz_nobodyButTheOwnerSetsTheAge(address caller, uint64 age) public {
        vm.assume(caller != owner);
        vm.prank(caller);
        vm.expectRevert(DecisionLog.NotOwner.selector);
        dlog.setMaxAttestationAge(age);
    }

    function testFuzz_reattestingKeepsTheKeyAlive(uint8 rounds, uint32 gap) public {
        gap = uint32(bound(gap, 1, 25 hours));
        _attest(enclaveKey);
        for (uint256 i; i < rounds % 20; ++i) {
            vm.warp(block.timestamp + gap);
            _attest(enclaveKey);
            assertEq(dlog.attestedAt(), block.timestamp);
        }
        _record(enclaveKey);
    }

    /// Without attestation open nothing about freshness applies, whatever the time.
    function testFuzz_withAttestationClosedTimeDoesNotMatter(uint32 later) public {
        DecisionLog closed = new DecisionLog(owner, brainKey);
        vm.warp(block.timestamp + later);
        vm.prank(brainKey);
        closed.record(DecisionLog.Kind.Grade, bytes32(uint256(1)), 0, bytes32(0), 9_000, 0, "");
    }
}

/// Random sequences of every action that touches the key's freshness.
contract ReattestationHandler is QuoteBuilder {
    DecisionLog public dlog;
    MockAttestation public verifier;
    address public owner;
    address[2] public keys;

    /// What the contract is expected to allow, tracked beside it.
    uint256 public ghostAttestedAt;
    bool public ghostOpen = true;
    uint256 public recordedStale;
    uint256 public refusedFresh;
    uint256 public records;
    /// Attestations and recoveries so far: the nonce must move with each.
    uint256 public nonceMoves;
    uint256 public recoveries;
    /// A quote captured for the nonce of its time, and the recoveries there had been by then.
    bytes internal _captured;
    uint256 internal _capturedAfter;
    uint256 public replayedAcrossRecovery;

    constructor(DecisionLog dlog_, MockAttestation verifier_, address owner_, address[2] memory keys_) {
        dlog = dlog_;
        verifier = verifier_;
        owner = owner_;
        keys = keys_;
        ghostAttestedAt = block.timestamp;
    }

    function warp(uint256 by) external {
        vm.warp(block.timestamp + bound(by, 0, 3 days));
    }

    function attest(uint256 seed) external {
        address key = keys[seed % 2];
        verifier.set(true, _output(dlog.attestationNonce(), key));
        if (address(dlog.attestation()) == address(0)) {
            vm.expectRevert(DecisionLog.NoAttestation.selector);
            dlog.attestBrain(hex"00");
            return;
        }
        dlog.attestBrain(hex"00");
        ghostAttestedAt = block.timestamp;
        ++nonceMoves;
    }

    /// Keeps a quote made for the current nonce, to be submitted later.
    function capture(uint256 seed) external {
        _captured = _output(dlog.attestationNonce(), keys[seed % 2]);
        _capturedAfter = recoveries;
    }

    /// Submits the kept quote, whatever happened since it was made.
    function replay() external {
        if (_captured.length == 0) return;
        verifier.set(true, _captured);
        try dlog.attestBrain(hex"00") {
            if (recoveries > _capturedAfter) ++replayedAcrossRecovery;
            ghostAttestedAt = block.timestamp;
            ++nonceMoves;
        } catch {}
    }

    function setAge(uint64 age) external {
        age = uint64(bound(age, 6 hours, 7 days));
        vm.prank(owner);
        dlog.setMaxAttestationAge(age);
    }

    function setAgeOutOfBounds(uint64 age) external {
        if (age >= 6 hours && age <= 7 days) age = 7 days + 1;
        vm.prank(owner);
        try dlog.setMaxAttestationAge(age) {
            revert("an age out of bounds was accepted");
        } catch {}
    }

    function setBrain(uint256 seed) external {
        vm.prank(owner);
        dlog.setBrain(keys[seed % 2]);
        ghostOpen = false;
        ghostAttestedAt = block.timestamp;
        ++nonceMoves;
        ++recoveries;
    }

    function reopen() external {
        vm.prank(owner);
        dlog.setAttestation(verifier);
        ghostOpen = true;
    }

    function record() external {
        address who = dlog.brain();
        bool fresh = !ghostOpen || block.timestamp <= ghostAttestedAt + dlog.maxAttestationAge();
        vm.prank(who);
        try dlog.record(DecisionLog.Kind.Grade, bytes32(records), 0, bytes32(0), 9_000, 0, "") {
            ++records;
            if (!fresh) ++recordedStale;
        } catch {
            if (fresh) ++refusedFresh;
        }
    }
}

contract ReattestationInvariants is StdInvariant, QuoteBuilder {
    DecisionLog internal dlog;
    ReattestationHandler internal handler;

    function setUp() public {
        vm.warp(1_800_000_000);
        address owner = makeAddr("owner");
        address[2] memory keys = [makeAddr("k0"), makeAddr("k1")];
        dlog = new DecisionLog(owner, keys[0]);
        MockAttestation verifier = new MockAttestation();
        vm.startPrank(owner);
        dlog.setAttestation(verifier);
        dlog.allowImage(keccak256(abi.encodePacked(mrtd, rtmrs)), true);
        dlog.allowApp(keccak256(rtmr3), true);
        vm.stopPrank();
        handler = new ReattestationHandler(dlog, verifier, owner, keys);
        targetContract(address(handler));
    }

    /// The owner's age never leaves its bounds.
    function invariant_theAgeStaysInBounds() public view {
        assertGe(dlog.maxAttestationAge(), 6 hours);
        assertLe(dlog.maxAttestationAge(), 7 days);
    }

    /// A key outside its window never records while attestation is open.
    function invariant_noStaleKeyEverRecords() public view {
        assertEq(handler.recordedStale(), 0);
    }

    /// A key inside its window (or with attestation closed) is never refused.
    function invariant_noFreshKeyIsRefused() public view {
        assertEq(handler.refusedFresh(), 0);
    }

    function invariant_theLogCountsEveryRecord() public view {
        assertEq(dlog.count(), handler.records());
    }

    function invariant_theStampNeverRunsAheadOfTheClock() public view {
        assertLe(dlog.attestedAt(), block.timestamp);
        assertEq(dlog.attestedAt(), handler.ghostAttestedAt());
    }

    /// Every attestation and every recovery by the owner moves the nonce.
    function invariant_theNonceMovesWithEveryAttestationAndRecovery() public view {
        assertEq(dlog.attestations(), handler.nonceMoves());
    }

    /// A quote made before the owner named a brain by hand never names a key after it.
    function invariant_noQuoteOutlivesARecovery() public view {
        assertEq(handler.replayedAcrossRecovery(), 0);
    }
}

/// Fuzz tests for the fixes of 28 November on the board, the proposal bonds' dlog lookup and the reward roots.
contract ReviewFixesFuzzTest is Test {
    bytes32 internal constant YES = bytes32(uint256(1));
    bytes32 internal constant CLAUDE = keccak256("claude");

    address internal brain = makeAddr("brain");
    address internal guardian = makeAddr("guardian");
    address internal poster = makeAddr("poster");
    address internal claude = makeAddr("claude");

    MockERC20 internal usdg;
    DecisionLog internal decisionLog;
    ModelRegistry internal registry;
    WorkerStaking internal staking;
    TaskBoard internal board;

    function setUp() public {
        vm.warp(1_800_000_000);
        usdg = new MockERC20();
        TestBRAIN brainToken = new TestBRAIN(address(this), 1_000_000e18);
        decisionLog = new DecisionLog(address(this), brain);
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
        usdg.mint(poster, 1_000e6);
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

    function _delivered() internal returns (uint256 id) {
        id = _post();
        uint256 d = _decide(DecisionLog.Kind.Hire, board.subjectOf(id), CLAUDE, 9_000);
        vm.prank(brain);
        board.hire(id, d);
        vm.prank(claude);
        board.submit(id, keccak256("work"), "");
    }

    /// A bar may be raised to any level above the current one up to 95%, and to nothing else.
    function testFuzz_barRaisesStayWithinTheCap(uint16 bps) public {
        uint256 id = _post();
        vm.prank(poster);
        if (bps <= 8_000 || bps > 9_500) {
            vm.expectRevert(TaskBoard.BadThreshold.selector);
            board.raiseGradeBar(id, bps);
        } else {
            board.raiseGradeBar(id, bps);
            assertEq(board.get(id).gradeThresholdBps, bps);
            assertLe(board.get(id).ruleThresholdBps, 9_500);
        }
    }

    /// Whenever the bar is raised, every hire decided before the raise is refused and a later one is accepted.
    function testFuzz_aHireBeforeTheRaiseIsRefusedAndOneAfterIsNot(uint16 bps, uint32 gap) public {
        bps = uint16(bound(bps, 8_001, 9_500));
        uint256 id = _post();
        uint256 early = _decide(DecisionLog.Kind.Hire, board.subjectOf(id), CLAUDE, 9_000);
        vm.warp(block.timestamp + bound(gap, 0, 1 hours));
        vm.prank(poster);
        board.raiseGradeBar(id, bps);
        vm.prank(brain);
        vm.expectRevert(TaskBoard.BadDecision.selector);
        board.hire(id, early);
        uint256 late = _decide(DecisionLog.Kind.Hire, board.subjectOf(id), CLAUDE, 9_000);
        vm.prank(brain);
        board.hire(id, late);
        assertEq(uint8(board.get(id).status), uint8(TaskBoard.Status.Hired));
    }

    /// A window closes later by exactly the time the board was paused, up to MAX_PAUSE.
    function testFuzz_aPauseMovesTheWindowByItsLengthUpToTheCap(uint32 pausedFor) public {
        pausedFor = uint32(bound(pausedFor, 1, 30 days));
        uint256 id = _delivered();
        uint256 submittedAt = block.timestamp;
        vm.prank(guardian);
        board.setPaused(true);
        vm.warp(submittedAt + pausedFor);
        vm.prank(guardian);
        board.setPaused(false);
        uint256 held = pausedFor < board.MAX_PAUSE() ? pausedFor : board.MAX_PAUSE();
        uint256 closes = submittedAt + 6 hours + held;
        vm.warp(closes);
        vm.expectRevert(TaskBoard.TooEarly.selector);
        board.finalize(id);
        vm.warp(closes + 1);
        board.finalize(id);
        assertEq(uint8(board.get(id).status), uint8(TaskBoard.Status.Refunded));
    }

    /// The decision dlog names, for any run of decisions about one subject, the one that came before each.
    function testFuzz_previousOfChainsEveryDecisionOnASubject(uint8 n, uint8 otherEvery) public {
        n = uint8(bound(n, 1, 24));
        otherEvery = uint8(bound(otherEvery, 1, 5));
        bytes32 subject = keccak256("subject");
        uint256 last;
        for (uint256 i; i < n; ++i) {
            if (i % otherEvery == 0) {
                _decide(DecisionLog.Kind.Change, keccak256("other"), YES, 9_000);
                _decide(DecisionLog.Kind.Hire, subject, YES, 9_000);
            }
            uint256 id = _decide(DecisionLog.Kind.Change, subject, YES, 9_000);
            assertEq(decisionLog.previousOf(id), last);
            assertEq(decisionLog.latestOf(subject, DecisionLog.Kind.Change), id);
            last = id;
        }
    }

    /// A root is published once, however it is retried and whatever happened to its round.
    function testFuzz_aRootIsNeverPublishedTwice(bytes32 root, uint96 amount, bool revokeFirst) public {
        amount = uint96(bound(amount, 1, 1 ether));
        RewardDistributor rd = new RewardDistributor(address(this), address(this));
        vm.deal(address(rd), 2 ether);
        uint256 round = rd.publish(root, amount, "ipfs://a");
        if (revokeFirst) rd.revoke(round);
        vm.expectRevert(abi.encodeWithSelector(RewardDistributor.AlreadyPublished.selector, round));
        rd.publish(root, amount, "ipfs://b");
        assertEq(rd.roundOf(root), round);
    }
}
