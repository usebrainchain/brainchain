// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Vm.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DeployStagedCapture} from "../script/DeployStagedCapture.s.sol";
import {IAuthCaptureEscrow} from "../src/escrow/JudgedCapture.sol";
import {StagedCapture} from "../src/escrow/StagedCapture.sol";
import {JudgedCaptureBase} from "./JudgedCapture.t.sol";
import {MockERC3009} from "./MockERC3009.sol";

/// Plans, staged payments and stage decisions, on top of JudgedCapture's payer authorizations.
abstract contract StagedCaptureBase is JudgedCaptureBase {
    StagedCapture internal staged;

    function _stage(string memory name, uint256 windows, uint120 amount)
        internal
        view
        returns (StagedCapture.Stage memory)
    {
        return StagedCapture.Stage({
            task: bytes24(keccak256(bytes(name))), windowsClose: uint48(block.timestamp + windows), amount: amount
        });
    }

    /// The full amount of the plan, due a margin after its last stage's windows close.
    function _stagedPayment(address from, uint16 bar, StagedCapture.Stage[] memory stages)
        internal
        view
        returns (IAuthCaptureEscrow.PaymentInfo memory)
    {
        uint256 total;
        uint48 last;
        for (uint256 i; i < stages.length; ++i) {
            total += stages[i].amount;
            if (stages[i].windowsClose > last) last = stages[i].windowsClose;
        }
        uint48 deadline = last + CAPTURE_MARGIN;
        return IAuthCaptureEscrow.PaymentInfo({
            operator: address(staged),
            payer: from,
            receiver: payee,
            token: token,
            maxAmount: uint120(total),
            preApprovalExpiry: uint48(block.timestamp) + 1 hours,
            authorizationExpiry: deadline,
            refundExpiry: deadline,
            minFeeBps: FEE_BPS,
            maxFeeBps: FEE_BPS,
            feeReceiver: feeRecipient,
            salt: staged.saltOf(bar, stages)
        });
    }

    function _authorizeStaged(uint256 key, IAuthCaptureEscrow.PaymentInfo memory p) internal {
        staged.authorize(p, p.maxAmount, ERC3009_COLLECTOR, _authorization(key, p));
    }

    /// A final decision about one stage; tests that need a preliminary one clear `isFinal`.
    function _stagedDecision(
        IAuthCaptureEscrow.PaymentInfo memory p,
        uint8 stage,
        bytes24 task,
        bool accepted,
        uint16 confidenceBps
    ) internal view returns (StagedCapture.Decision memory) {
        return StagedCapture.Decision({
            task: task,
            paymentInfoHash: ESCROW.getHash(p),
            stage: stage,
            accepted: accepted,
            isFinal: true,
            confidenceBps: confidenceBps,
            decisionId: DECISION_ID + stage,
            decisionLog: decisionLog
        });
    }

    function _signStaged(uint256 key, StagedCapture.Decision memory decision) internal view returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, staged.digestOf(decision));
        return abi.encodePacked(r, s, v);
    }
}

/// The real escrow, collector and token store code from Base, at their Base addresses, with a local ERC-3009 token.
abstract contract StagedCaptureSetup is StagedCaptureBase {
    MockERC3009 internal usdc;

    function setUp() public virtual {
        string memory json = vm.readFile("test/fixtures/commerce-payments-v1.1.0.json");
        vm.etch(address(ESCROW), vm.parseJsonBytes(json, ".AuthCaptureEscrow.code"));
        vm.etch(ERC3009_COLLECTOR, vm.parseJsonBytes(json, ".ERC3009PaymentCollector.code"));
        vm.etch(TOKEN_STORE, vm.parseJsonBytes(json, ".TokenStore.code"));
        usdc = new MockERC3009();
        token = address(usdc);
        staged = new StagedCapture(ESCROW, token, owner, brain, CAP);
        usdc.mint(payer, 1_000e6);
    }
}

contract StagedCaptureTest is StagedCaptureSetup {
    uint120 internal constant A0 = 4e6;
    uint120 internal constant A1 = 6e6;
    uint120 internal constant A2 = 10e6;
    uint120 internal constant TOTAL = A0 + A1 + A2;

    StagedCapture.Stage[] internal stages;
    IAuthCaptureEscrow.PaymentInfo internal p;

    function setUp() public override {
        super.setUp();
        stages.push(_stage("job 1, stage 1", 1 days, A0));
        stages.push(_stage("job 1, stage 2", 2 days, A1));
        stages.push(_stage("job 1, stage 3", 3 days, A2));
        staged.register(BAR, stages);
        p = _stagedPayment(payer, BAR, stages);
    }

    function _accept(uint8 i) internal view returns (StagedCapture.Decision memory) {
        return _stagedDecision(p, i, stages[i].task, true, 9_000);
    }

    function _refuse(uint8 i) internal view returns (StagedCapture.Decision memory) {
        return _stagedDecision(p, i, stages[i].task, false, 9_000);
    }

    function _authorized() internal {
        vm.prank(stranger);
        _authorizeStaged(payerKey, p);
    }

    function _captureStage(uint8 i) internal {
        if (block.timestamp < stages[i].windowsClose) vm.warp(stages[i].windowsClose);
        StagedCapture.Decision memory d = _accept(i);
        vm.prank(stranger);
        staged.capture(p, d, _signStaged(brainKey, d));
    }

    function _refuseStage(uint8 i) internal {
        StagedCapture.Decision memory d = _refuse(i);
        vm.prank(stranger);
        staged.refuse(p, d, _signStaged(brainKey, d));
    }

    function _fee(uint256 amount) internal pure returns (uint256) {
        return amount * FEE_BPS / 10_000;
    }

    function _rejects(bytes4 error_) internal {
        bytes memory sig = _authorization(payerKey, p);
        vm.expectRevert(error_);
        staged.check(p, p.maxAmount);
        vm.expectRevert(error_);
        staged.authorize(p, p.maxAmount, ERC3009_COLLECTOR, sig);
    }

    function _nameBrain(uint256 key) internal {
        vm.prank(owner);
        staged.queueBrain(vm.addr(key));
        vm.warp(block.timestamp + 2 days);
        staged.execute(StagedCapture.Setting.Brain);
    }

    function _hash() internal view returns (bytes32) {
        return ESCROW.getHash(p);
    }

    function test_constructorRejectsZeroAddresses() public {
        vm.expectRevert(StagedCapture.ZeroAddress.selector);
        new StagedCapture(IAuthCaptureEscrow(address(0)), token, owner, brain, CAP);
        vm.expectRevert(StagedCapture.ZeroAddress.selector);
        new StagedCapture(ESCROW, address(0), owner, brain, CAP);
        vm.expectRevert(StagedCapture.ZeroAddress.selector);
        new StagedCapture(ESCROW, token, address(0), brain, CAP);
        vm.expectRevert(StagedCapture.ZeroAddress.selector);
        new StagedCapture(ESCROW, token, owner, address(0), CAP);
    }

    function test_startsWithTheOwnerBrainAndCap() public view {
        assertEq(address(staged.escrow()), address(ESCROW));
        assertEq(staged.token(), token);
        assertEq(staged.owner(), owner);
        assertEq(staged.brain(), brain);
        assertEq(staged.cap(), CAP);
        assertEq(staged.DELAY(), 2 days);
        assertEq(staged.CAPTURE_MARGIN(), 1 days);
        assertEq(staged.MAX_STAGES(), 16);
        (, string memory name, string memory version, uint256 chainId, address verifyingContract,,) =
            staged.eip712Domain();
        assertEq(name, "StagedCapture");
        assertEq(version, "1");
        assertEq(chainId, block.chainid);
        assertEq(verifyingContract, address(staged));
    }

    function testFuzz_theSaltIsTheHashOfThePlan(uint16 bar, bytes24 task, uint48 windowsClose, uint120 amount)
        public
        view
    {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](2);
        plan[0] = StagedCapture.Stage(task, windowsClose, amount);
        plan[1] = stages[1];
        assertEq(staged.saltOf(bar, plan), uint256(keccak256(abi.encode(bar, plan))));
        assertNotEq(staged.saltOf(bar, plan), staged.saltOf(bar, stages), "another plan, another salt");
    }

    function test_digestIsTheEip712HashOfTheDecision() public view {
        StagedCapture.Decision memory d = _accept(1);
        bytes32 domain = keccak256(
            abi.encode(
                keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
                keccak256("StagedCapture"),
                keccak256("1"),
                block.chainid,
                address(staged)
            )
        );
        bytes32 structHash = keccak256(
            abi.encode(
                keccak256(
                    "Decision(bytes24 task,bytes32 paymentInfoHash,uint8 stage,bool accepted,bool isFinal,uint16 confidenceBps,uint256 decisionId,address decisionLog)"
                ),
                d.task,
                d.paymentInfoHash,
                d.stage,
                d.accepted,
                d.isFinal,
                d.confidenceBps,
                d.decisionId,
                d.decisionLog
            )
        );
        assertEq(staged.digestOf(d), keccak256(abi.encodePacked("\x19\x01", domain, structHash)));
    }

    function test_registerStoresThePlanUnderItsSalt() public {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](1);
        plan[0] = _stage("job 2", 1 days, 1e6);
        uint256 salt = staged.saltOf(7_000, plan);
        vm.expectEmit(address(staged));
        emit StagedCapture.PlanRegistered(salt, 7_000, plan);
        vm.prank(stranger);
        assertEq(staged.register(7_000, plan), salt);

        (uint16 bar, StagedCapture.Stage[] memory stored) = staged.planOf(salt);
        assertEq(bar, 7_000);
        assertEq(stored.length, 1);
        assertEq(stored[0].task, plan[0].task);
        assertEq(stored[0].windowsClose, plan[0].windowsClose);
        assertEq(stored[0].amount, 1e6);
    }

    function test_registeringAPlanAgainChangesNothing() public {
        vm.recordLogs();
        assertEq(staged.register(BAR, stages), p.salt);
        assertEq(vm.getRecordedLogs().length, 0);
        (uint16 bar, StagedCapture.Stage[] memory stored) = staged.planOf(p.salt);
        assertEq(bar, BAR);
        assertEq(stored.length, 3);
    }

    function test_anUnknownSaltHasNoPlan() public view {
        (uint16 bar, StagedCapture.Stage[] memory stored) = staged.planOf(uint256(keccak256("no plan")));
        assertEq(bar, 0);
        assertEq(stored.length, 0);
    }

    function test_registerTakesOneToSixteenStages() public {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](0);
        vm.expectRevert(StagedCapture.BadStages.selector);
        staged.register(BAR, plan);

        plan = new StagedCapture.Stage[](17);
        for (uint256 i; i < 17; ++i) {
            plan[i] = _stage(string(abi.encode("stage", i)), 1 days, 1e6);
        }
        vm.expectRevert(StagedCapture.BadStages.selector);
        staged.register(BAR, plan);

        assembly {
            mstore(plan, 16)
        }
        staged.register(BAR, plan);
    }

    function test_registerRejectsABarAboveCertainty() public {
        vm.expectRevert(StagedCapture.BadBar.selector);
        staged.register(10_001, stages);
        staged.register(10_000, stages);
    }

    function test_registerRejectsAStageWithNoTaskOrNoAmount() public {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](2);
        plan[0] = stages[0];
        plan[1] = stages[1];
        plan[1].task = 0;
        vm.expectRevert(StagedCapture.NoTask.selector);
        staged.register(BAR, plan);
        plan[1] = stages[1];
        plan[1].amount = 0;
        vm.expectRevert(StagedCapture.NoAmount.selector);
        staged.register(BAR, plan);
    }

    function test_anyoneSubmitsTheAuthorizationAndTheFullAmountIsHeld() public {
        _authorized();
        assertEq(usdc.balanceOf(payer), 1_000e6 - TOTAL);
        assertEq(usdc.balanceOf(ESCROW.getTokenStore(address(staged))), TOTAL);
        assertEq(_held(p), TOTAL);
        assertEq(staged.brainOf(_hash()), brain, "bound to the key in force");
        assertEq(staged.settled(_hash()), 0);
    }

    function test_checkReturnsThePlanAuthorizeWouldHold() public view {
        (uint16 bar, StagedCapture.Stage[] memory plan) = staged.check(p, TOTAL);
        assertEq(bar, BAR);
        assertEq(plan.length, 3);
        for (uint256 i; i < 3; ++i) {
            assertEq(plan[i].task, stages[i].task);
            assertEq(plan[i].windowsClose, stages[i].windowsClose);
            assertEq(plan[i].amount, stages[i].amount);
        }
    }

    function test_authorizeRejectsAnUnregisteredPlan() public {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](1);
        plan[0] = _stage("never registered", 1 days, TOTAL);
        p.salt = staged.saltOf(BAR, plan);
        _rejects(StagedCapture.NoPlan.selector);
        // An x402 client's usual random salt names no plan either.
        p.salt = uint256(keccak256("x402 client random bytes"));
        _rejects(StagedCapture.NoPlan.selector);
    }

    function test_authorizeRejectsAnotherOperatorOrToken() public {
        p.operator = stranger;
        _rejects(StagedCapture.WrongOperator.selector);
        p.operator = address(staged);
        p.token = address(new MockERC3009());
        vm.expectRevert(StagedCapture.WrongToken.selector);
        staged.check(p, TOTAL);
    }

    function test_authorizeRejectsAPartialHold() public {
        bytes memory sig = _authorization(payerKey, p);
        vm.expectRevert(StagedCapture.PartialHold.selector);
        staged.check(p, TOTAL - 1);
        vm.expectRevert(StagedCapture.PartialHold.selector);
        staged.authorize(p, TOTAL - 1, ERC3009_COLLECTOR, sig);
    }

    function test_authorizeRejectsAnAmountOtherThanTheStagesAddUpTo() public {
        p.maxAmount = TOTAL + 1;
        _rejects(StagedCapture.WrongTotal.selector);
        p.maxAmount = TOTAL - 1;
        _rejects(StagedCapture.WrongTotal.selector);
    }

    function test_authorizeHoldsUpToTheCapAndNoMore() public {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](2);
        plan[0] = _stage("job 3, stage 1", 1 days, uint120(CAP) - 1e6);
        plan[1] = _stage("job 3, stage 2", 2 days, 1e6);
        staged.register(BAR, plan);
        p = _stagedPayment(payer, BAR, plan);
        _authorizeStaged(payerKey, p);
        assertEq(_held(p), CAP);

        plan[1].amount += 1;
        staged.register(BAR, plan);
        p = _stagedPayment(payer, BAR, plan);
        _rejects(StagedCapture.OverCap.selector);
    }

    function test_authorizeRejectsAFeeFloorWithNowhereToGo() public {
        p.feeReceiver = address(0);
        _rejects(StagedCapture.NoFeeReceiver.selector);
    }

    function test_authorizeLeavesTheMarginAfterEveryStage() public {
        // The stages are not in time order: the second closes last.
        stages[1].windowsClose = stages[2].windowsClose + 1 hours;
        staged.register(BAR, stages);
        p = _stagedPayment(payer, BAR, stages);
        p.authorizationExpiry = stages[1].windowsClose + CAPTURE_MARGIN - 1;
        p.refundExpiry = p.authorizationExpiry;
        _rejects(StagedCapture.DeadlineTooSoon.selector);
        p.authorizationExpiry = stages[1].windowsClose + CAPTURE_MARGIN;
        p.refundExpiry = p.authorizationExpiry;
        _authorizeStaged(payerKey, p);
    }

    function test_authorizeNeedsALiveBrainKey() public {
        vm.prank(owner);
        staged.revokeBrain(brain);
        _rejects(StagedCapture.NoBrain.selector);
    }

    function test_authorizeFailsOnASignatureForAnotherPlan() public {
        bytes memory sig = _authorization(payerKey, p);
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](1);
        plan[0] = _stage("one stage for all of it", 3 days, TOTAL);
        p.salt = staged.register(BAR, plan);
        vm.expectRevert("invalid signature");
        staged.authorize(p, TOTAL, ERC3009_COLLECTOR, sig);
    }

    function test_anAuthorizationCollectsOnce() public {
        bytes memory sig = _authorization(payerKey, p);
        staged.authorize(p, TOTAL, ERC3009_COLLECTOR, sig);
        vm.expectPartialRevert(bytes4(keccak256("PaymentAlreadyCollected(bytes32)")));
        staged.authorize(p, TOTAL, ERC3009_COLLECTOR, sig);
    }

    function test_chargeIsExposedAndRefused() public {
        bytes memory sig = _authorization(payerKey, p);
        vm.expectRevert(StagedCapture.NoCharge.selector);
        staged.charge(p, TOTAL, ERC3009_COLLECTOR, sig, 0, feeRecipient);
        assertEq(usdc.balanceOf(payer), 1_000e6);
    }

    function test_anAcceptedStagePaysItsAmountLessTheFee() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory d = _accept(0);

        vm.expectEmit(address(staged));
        emit StagedCapture.Captured(_hash(), stages[0].task, DECISION_ID, 0, decisionLog, A0, _fee(A0));
        vm.prank(stranger);
        staged.capture(p, d, _signStaged(brainKey, d));

        assertEq(usdc.balanceOf(payee), A0 - _fee(A0));
        assertEq(usdc.balanceOf(feeRecipient), _fee(A0));
        assertEq(usdc.balanceOf(payer), 1_000e6 - TOTAL);
        assertEq(_held(p), A1 + A2, "the later stages stay held");
        assertEq(staged.settled(_hash()), 1);
    }

    /// Two stages accepted and one refused: the payee gets the two, the payer the third.
    function test_aThreeStageJobWithOneStageRefusedSettles() public {
        _authorized();
        _captureStage(0);
        _refuseStage(1);
        assertEq(_held(p), A1 + A2, "the refused stage waits for the last");
        assertEq(usdc.balanceOf(payer), 1_000e6 - TOTAL);

        vm.warp(stages[2].windowsClose);
        StagedCapture.Decision memory d = _accept(2);
        vm.expectEmit(address(staged));
        emit StagedCapture.Captured(_hash(), stages[2].task, DECISION_ID + 2, 2, decisionLog, A2, _fee(A2));
        vm.expectEmit(address(staged));
        emit StagedCapture.Voided(_hash(), A1);
        staged.capture(p, d, _signStaged(brainKey, d));

        assertEq(usdc.balanceOf(payee), A0 + A2 - _fee(A0) - _fee(A2));
        assertEq(usdc.balanceOf(feeRecipient), _fee(A0) + _fee(A2));
        assertEq(usdc.balanceOf(payer), 1_000e6 - A0 - A2);
        assertEq(_held(p), 0);
        assertEq(staged.settled(_hash()), 7);
    }

    function test_aRefusalEmitsItsStageAndMovesNothingUntilTheLast() public {
        _authorized();
        StagedCapture.Decision memory d = _refuse(1);
        vm.expectEmit(address(staged));
        emit StagedCapture.Refused(_hash(), stages[1].task, DECISION_ID + 1, 1, decisionLog, A1);
        staged.refuse(p, d, _signStaged(brainKey, d));
        assertEq(_held(p), TOTAL);
        assertEq(staged.settled(_hash()), 2);
    }

    function test_whenTheLastStageIsRefusedTheRestReturnsInTheSameCall() public {
        _authorized();
        _captureStage(0);
        _captureStage(1);
        StagedCapture.Decision memory d = _refuse(2);
        vm.expectEmit(address(staged));
        emit StagedCapture.Voided(_hash(), A2);
        staged.refuse(p, d, _signStaged(brainKey, d));
        assertEq(usdc.balanceOf(payer), 1_000e6 - A0 - A1);
        assertEq(_held(p), 0);
    }

    function test_everyStageRefusedReturnsTheFullAmount() public {
        _authorized();
        _refuseStage(2);
        _refuseStage(0);
        _refuseStage(1);
        assertEq(usdc.balanceOf(payer), 1_000e6);
        assertEq(usdc.balanceOf(payee), 0);
        assertEq(usdc.balanceOf(feeRecipient), 0);
        assertEq(_held(p), 0);
    }

    function test_everyStageAcceptedLeavesNothingToVoid() public {
        _authorized();
        _captureStage(0);
        _captureStage(1);
        vm.recordLogs();
        _captureStage(2);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i; i < logs.length; ++i) {
            assertNotEq(logs[i].topics[0], StagedCapture.Voided.selector);
        }
        assertEq(usdc.balanceOf(payee), TOTAL - _fee(A0) - _fee(A1) - _fee(A2));
        assertEq(_held(p), 0);
    }

    function test_stagesSettleInAnyOrder() public {
        _authorized();
        _captureStage(2);
        _refuseStage(0);
        assertEq(_held(p), A0 + A1);
        _captureStage(1);
        assertEq(usdc.balanceOf(payee), A1 + A2 - _fee(A1) - _fee(A2));
        assertEq(usdc.balanceOf(payer), 1_000e6 - A1 - A2);
    }

    function test_eachStageWaitsForItsOwnWindows() public {
        _authorized();
        StagedCapture.Decision memory first = _accept(0);
        StagedCapture.Decision memory last = _accept(2);
        bytes memory firstSig = _signStaged(brainKey, first);
        bytes memory lastSig = _signStaged(brainKey, last);

        vm.warp(stages[0].windowsClose - 1);
        vm.expectRevert(StagedCapture.WindowsOpen.selector);
        staged.capture(p, first, firstSig);

        vm.warp(stages[0].windowsClose);
        staged.capture(p, first, firstSig);
        vm.expectRevert(StagedCapture.WindowsOpen.selector);
        staged.capture(p, last, lastSig);

        vm.warp(stages[2].windowsClose);
        staged.capture(p, last, lastSig);
    }

    function test_captureAtTheBarExactly() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory d = _stagedDecision(p, 0, stages[0].task, true, BAR);
        staged.capture(p, d, _signStaged(brainKey, d));
        assertEq(_held(p), A1 + A2);
    }

    function test_captureRefusesARefusalOrAnAcceptanceBelowTheBar() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory below = _stagedDecision(p, 0, stages[0].task, true, BAR - 1);
        bytes memory sig = _signStaged(brainKey, below);
        vm.expectRevert(StagedCapture.NotAccepted.selector);
        staged.capture(p, below, sig);

        StagedCapture.Decision memory refused = _refuse(0);
        sig = _signStaged(brainKey, refused);
        vm.expectRevert(StagedCapture.NotAccepted.selector);
        staged.capture(p, refused, sig);
    }

    function test_anAcceptanceBelowTheBarRefusesTheStage() public {
        _authorized();
        StagedCapture.Decision memory d = _stagedDecision(p, 0, stages[0].task, true, BAR - 1);
        staged.refuse(p, d, _signStaged(brainKey, d));
        assertEq(staged.settled(_hash()), 1);
    }

    function test_anAcceptanceAtTheBarCannotBeRefused() public {
        _authorized();
        StagedCapture.Decision memory d = _stagedDecision(p, 0, stages[0].task, true, BAR);
        bytes memory sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.Accepted.selector);
        staged.refuse(p, d, sig);
    }

    function test_captureEndsAtTheCaptureDeadline() public {
        _authorized();
        StagedCapture.Decision memory d = _accept(0);
        bytes memory sig = _signStaged(brainKey, d);
        vm.warp(p.authorizationExpiry);
        vm.expectPartialRevert(bytes4(keccak256("AfterAuthorizationExpiry(uint48,uint48)")));
        staged.capture(p, d, sig);
    }

    function test_aStageSettlesOnce() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory accepted = _accept(0);
        bytes memory acceptance = _signStaged(brainKey, accepted);
        staged.capture(p, accepted, acceptance);
        vm.expectRevert(StagedCapture.StageSettled.selector);
        staged.capture(p, accepted, acceptance);

        StagedCapture.Decision memory refused = _refuse(0);
        bytes memory refusal = _signStaged(brainKey, refused);
        vm.expectRevert(StagedCapture.StageSettled.selector);
        staged.refuse(p, refused, refusal);

        _refuseStage(1);
        StagedCapture.Decision memory late = _accept(1);
        bytes memory lateSig = _signStaged(brainKey, late);
        vm.warp(stages[1].windowsClose);
        vm.expectRevert(StagedCapture.StageSettled.selector);
        staged.capture(p, late, lateSig);
        assertEq(_held(p), A1 + A2);
    }

    function test_aDecisionNamesItsStageAndThatStagesTask() public {
        _authorized();
        vm.warp(stages[1].windowsClose);

        // Stage 1's index with stage 0's task.
        StagedCapture.Decision memory d = _stagedDecision(p, 1, stages[0].task, true, 9_000);
        bytes memory sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.WrongTask.selector);
        staged.capture(p, d, sig);

        // A signed decision for stage 0, resubmitted as stage 1's.
        d = _accept(0);
        sig = _signStaged(brainKey, d);
        d.stage = 1;
        d.task = stages[1].task;
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.capture(p, d, sig);
        assertEq(_held(p), TOTAL);
    }

    function test_aStageOutsideThePlanIsRefused() public {
        _authorized();
        StagedCapture.Decision memory d = _stagedDecision(p, 3, stages[2].task, false, 9_000);
        bytes memory sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.NoStage.selector);
        staged.refuse(p, d, sig);
        d.stage = 255;
        sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.NoStage.selector);
        staged.capture(p, d, sig);
    }

    function test_aPlanSharedByTwoPaymentsSettlesEachApart() public {
        _authorized();
        IAuthCaptureEscrow.PaymentInfo memory second = _stagedPayment(payer, BAR, stages);
        second.preApprovalExpiry += 1;
        _authorizeStaged(payerKey, second);
        vm.warp(stages[0].windowsClose);

        StagedCapture.Decision memory d = _stagedDecision(second, 0, stages[0].task, true, 9_000);
        bytes memory sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.WrongPayment.selector);
        staged.capture(p, d, sig);
        staged.capture(second, d, sig);
        assertEq(_held(p), TOTAL, "the first payment is untouched");
        assertEq(staged.settled(_hash()), 0);
        assertEq(staged.settled(ESCROW.getHash(second)), 1);
    }

    function test_captureNeedsTheBrainKey() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory d = _accept(0);
        bytes memory sig = _signStaged(payerKey, d);
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.capture(p, d, sig);
    }

    function test_aSignatureForAnotherDeploymentDoesNotCapture() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory d = _accept(0);
        StagedCapture twin = new StagedCapture(ESCROW, token, owner, brain, CAP);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(brainKey, twin.digestOf(d));
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.capture(p, d, abi.encodePacked(r, s, v));
    }

    function test_aPaymentAuthorizedElsewhereCannotBeSettledHere() public {
        // The same terms authorized through another operator: no key is bound to it here.
        StagedCapture twin = new StagedCapture(ESCROW, token, owner, brain, CAP);
        twin.register(BAR, stages);
        IAuthCaptureEscrow.PaymentInfo memory there = _stagedPayment(payer, BAR, stages);
        there.operator = address(twin);
        twin.authorize(there, TOTAL, ERC3009_COLLECTOR, _authorization(payerKey, there));
        StagedCapture.Decision memory d = _stagedDecision(there, 0, stages[0].task, false, 9_000);
        bytes memory sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.refuse(there, d, sig);
    }

    function test_aPreliminaryDecisionMovesNothing() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory early = _accept(0);
        early.isFinal = false;
        bytes memory sig = _signStaged(brainKey, early);
        vm.expectRevert(StagedCapture.NotFinal.selector);
        staged.capture(p, early, sig);

        StagedCapture.Decision memory grade = _refuse(0);
        grade.isFinal = false;
        sig = _signStaged(brainKey, grade);
        vm.expectRevert(StagedCapture.NotFinal.selector);
        staged.refuse(p, grade, sig);
        assertEq(staged.settled(_hash()), 0, "the payee can still dispute and appeal");
    }

    function test_aConfidenceAboveCertaintyIsRefused() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory d = _stagedDecision(p, 0, stages[0].task, true, 10_001);
        bytes memory sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.BadConfidence.selector);
        staged.capture(p, d, sig);
        d.accepted = false;
        sig = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.BadConfidence.selector);
        staged.refuse(p, d, sig);
    }

    function testFuzz_eachStageCapturesOrRefusesByTheBar(
        bool[3] memory accepted,
        uint16[3] memory confidence,
        uint16 bar,
        uint256 orderSeed
    ) public {
        bar = uint16(bound(bar, 0, 10_000));
        staged.register(bar, stages);
        p = _stagedPayment(payer, bar, stages);
        _authorized();
        vm.warp(stages[2].windowsClose);

        uint8[3] memory order = orderSeed % 2 == 0 ? [uint8(0), 1, 2] : [uint8(2), 0, 1];
        uint256 paid;
        uint256 fees;
        for (uint256 k; k < 3; ++k) {
            uint8 i = order[k];
            uint16 c = uint16(bound(confidence[i], 0, 10_000));
            StagedCapture.Decision memory d = _stagedDecision(p, i, stages[i].task, accepted[i], c);
            bytes memory sig = _signStaged(brainKey, d);
            if (accepted[i] && c >= bar) {
                vm.expectRevert(StagedCapture.Accepted.selector);
                staged.refuse(p, d, sig);
                staged.capture(p, d, sig);
                paid += stages[i].amount;
                fees += _fee(stages[i].amount);
            } else {
                vm.expectRevert(StagedCapture.NotAccepted.selector);
                staged.capture(p, d, sig);
                staged.refuse(p, d, sig);
            }
        }
        assertEq(usdc.balanceOf(payee), paid - fees);
        assertEq(usdc.balanceOf(feeRecipient), fees);
        assertEq(usdc.balanceOf(payer), 1_000e6 - paid);
        assertEq(_held(p), 0);
        assertEq(staged.settled(_hash()), 7);
    }

    function test_sixteenStagesSettleOneByOne() public {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](16);
        for (uint256 i; i < 16; ++i) {
            plan[i] = _stage(string(abi.encode("long job", i)), (i + 1) * 1 hours, 1e6);
        }
        staged.register(BAR, plan);
        p = _stagedPayment(payer, BAR, plan);
        _authorized();
        vm.warp(plan[15].windowsClose);
        for (uint8 i; i < 16; ++i) {
            StagedCapture.Decision memory d = _stagedDecision(p, i, plan[i].task, i % 4 != 3, 9_000);
            if (d.accepted) staged.capture(p, d, _signStaged(brainKey, d));
            else staged.refuse(p, d, _signStaged(brainKey, d));
        }
        assertEq(usdc.balanceOf(payee), 12 * (1e6 - _fee(1e6)));
        assertEq(usdc.balanceOf(payer), 1_000e6 - 12e6);
        assertEq(_held(p), 0);
        assertEq(staged.settled(_hash()), type(uint16).max);
    }

    function test_captureWithNoFeePaysThePayeeInFull() public {
        p.minFeeBps = 0;
        p.maxFeeBps = 0;
        p.feeReceiver = address(0);
        _authorized();
        _captureStage(0);
        assertEq(usdc.balanceOf(payee), A0);
    }

    function test_captureTakesTheFeeFloorOfARange() public {
        p.minFeeBps = 100;
        p.maxFeeBps = 1_000;
        _authorized();
        _captureStage(1);
        assertEq(usdc.balanceOf(feeRecipient), uint256(A1) / 100);
        assertEq(usdc.balanceOf(payee), A1 - uint256(A1) / 100);
    }

    function test_thePayerReclaimsWhatIsHeldAfterTheDeadlineWithoutTheOperator() public {
        _authorized();
        _captureStage(0);
        vm.prank(payer);
        vm.expectPartialRevert(bytes4(keccak256("BeforeAuthorizationExpiry(uint48,uint48)")));
        ESCROW.reclaim(p);

        vm.warp(p.authorizationExpiry);
        vm.prank(payer);
        ESCROW.reclaim(p);
        assertEq(usdc.balanceOf(payer), 1_000e6 - A0);

        // Late decisions move nothing: an acceptance has passed its deadline, a refusal finds nothing held.
        StagedCapture.Decision memory d = _accept(1);
        bytes memory sig = _signStaged(brainKey, d);
        vm.expectPartialRevert(bytes4(keccak256("AfterAuthorizationExpiry(uint48,uint48)")));
        staged.capture(p, d, sig);
        _refuseStage(1);
        vm.recordLogs();
        _refuseStage(2);
        assertEq(vm.getRecordedLogs().length, 1, "the refusal alone");
        assertEq(usdc.balanceOf(payer), 1_000e6 - A0);
    }

    function test_refusalsAfterTheDeadlineStillReturnTheRest() public {
        _authorized();
        _captureStage(0);
        vm.warp(p.authorizationExpiry + 1 days);
        _refuseStage(1);
        _refuseStage(2);
        assertEq(usdc.balanceOf(payer), 1_000e6 - A0);
        assertEq(_held(p), 0);
    }

    function test_theOwnerCannotStopAReclaim() public {
        _authorized();
        vm.prank(owner);
        staged.revokeBrain(brain);
        vm.warp(p.authorizationExpiry);
        vm.prank(payer);
        ESCROW.reclaim(p);
        assertEq(usdc.balanceOf(payer), 1_000e6);
    }

    function test_aNewKeyCannotDecidePaymentsHeldBeforeIt() public {
        _authorized();
        uint256 colluderKey = uint256(keccak256("owner's colluding key"));
        _nameBrain(colluderKey);
        vm.warp(stages[0].windowsClose);

        StagedCapture.Decision memory d = _accept(0);
        bytes memory sig = _signStaged(colluderKey, d);
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.capture(p, d, sig);
        staged.capture(p, d, _signStaged(brainKey, d));
        assertEq(_held(p), A1 + A2, "the key bound at authorization still decides");
    }

    function test_aNewBrainKeyDecidesPaymentsAuthorizedAfterIt() public {
        uint256 nextKey = uint256(keccak256("next brain key"));
        vm.expectEmit(address(staged));
        emit StagedCapture.ChangeQueued(
            StagedCapture.Setting.Brain, uint160(vm.addr(nextKey)), uint64(block.timestamp + 2 days)
        );
        vm.prank(owner);
        staged.queueBrain(vm.addr(nextKey));
        vm.warp(block.timestamp + 2 days - 1);
        vm.expectRevert(StagedCapture.TooEarly.selector);
        staged.execute(StagedCapture.Setting.Brain);
        vm.warp(block.timestamp + 1);
        vm.prank(stranger);
        staged.execute(StagedCapture.Setting.Brain);
        assertEq(staged.brain(), vm.addr(nextKey));

        p = _stagedPayment(payer, BAR, stages);
        p.preApprovalExpiry = uint48(block.timestamp + 1 hours);
        _authorized();
        StagedCapture.Decision memory d = _refuse(0);
        bytes memory old = _signStaged(brainKey, d);
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.refuse(p, d, old);
        staged.refuse(p, d, _signStaged(nextKey, d));
    }

    function test_revokingTheCurrentKeyStopsItsPaymentsAndNewOnes() public {
        _authorized();
        vm.warp(stages[0].windowsClose);
        StagedCapture.Decision memory accepted = _accept(0);
        StagedCapture.Decision memory refused = _refuse(1);
        bytes memory acceptance = _signStaged(brainKey, accepted);
        bytes memory refusal = _signStaged(brainKey, refused);

        vm.expectEmit(address(staged));
        emit StagedCapture.BrainRevoked(brain);
        vm.expectEmit(address(staged));
        emit StagedCapture.BrainSet(address(0));
        vm.prank(owner);
        staged.revokeBrain(brain);
        assertEq(staged.brain(), address(0));
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.capture(p, accepted, acceptance);
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.refuse(p, refused, refusal);

        uint256 nextKey = uint256(keccak256("next brain key"));
        _nameBrain(nextKey);
        bytes memory byNextKey = _signStaged(nextKey, refused);
        vm.expectRevert(StagedCapture.NotBrain.selector);
        staged.refuse(p, refused, byNextKey);
    }

    function test_onlyTheOwnerQueuesCancelsAndRevokes() public {
        vm.startPrank(stranger);
        vm.expectRevert(StagedCapture.NotOwner.selector);
        staged.queueBrain(stranger);
        vm.expectRevert(StagedCapture.NotOwner.selector);
        staged.queueCap(1);
        vm.expectRevert(StagedCapture.NotOwner.selector);
        staged.cancel(StagedCapture.Setting.Brain);
        vm.expectRevert(StagedCapture.NotOwner.selector);
        staged.revokeBrain(brain);
        vm.stopPrank();
        vm.prank(owner);
        vm.expectRevert(StagedCapture.ZeroAddress.selector);
        staged.queueBrain(address(0));
    }

    function test_aCancelledChangeNeverTakesEffect() public {
        vm.expectRevert(StagedCapture.NothingQueued.selector);
        staged.execute(StagedCapture.Setting.Cap);
        vm.startPrank(owner);
        staged.queueBrain(stranger);
        vm.expectEmit(address(staged));
        emit StagedCapture.ChangeCancelled(StagedCapture.Setting.Brain);
        staged.cancel(StagedCapture.Setting.Brain);
        vm.expectRevert(StagedCapture.NothingQueued.selector);
        staged.cancel(StagedCapture.Setting.Brain);
        vm.stopPrank();
        vm.warp(block.timestamp + 2 days);
        vm.expectRevert(StagedCapture.NothingQueued.selector);
        staged.execute(StagedCapture.Setting.Brain);
        assertEq(staged.brain(), brain);
    }

    function test_aNewCapTakesEffectAfterTheDelayForNewPaymentsOnly() public {
        _authorized();
        vm.prank(owner);
        staged.queueCap(5e6);
        vm.expectRevert(StagedCapture.TooEarly.selector);
        staged.execute(StagedCapture.Setting.Cap);
        vm.warp(block.timestamp + 2 days);
        vm.expectEmit(address(staged));
        emit StagedCapture.CapSet(5e6);
        staged.execute(StagedCapture.Setting.Cap);

        IAuthCaptureEscrow.PaymentInfo memory big = _stagedPayment(payer, BAR, stages);
        bytes memory sig = _authorization(payerKey, big);
        vm.expectRevert(StagedCapture.OverCap.selector);
        staged.authorize(big, TOTAL, ERC3009_COLLECTOR, sig);

        _captureStage(0);
        assertEq(_held(p), A1 + A2, "a payment held before the change still settles");
    }

    function test_ownershipMovesInTwoSteps() public {
        vm.prank(stranger);
        vm.expectRevert(StagedCapture.NotOwner.selector);
        staged.transferOwnership(stranger);
        vm.prank(owner);
        vm.expectRevert(StagedCapture.ZeroAddress.selector);
        staged.transferOwnership(address(0));

        address next = makeAddr("next-safe");
        vm.prank(owner);
        staged.transferOwnership(next);
        vm.prank(stranger);
        vm.expectRevert(StagedCapture.NotPendingOwner.selector);
        staged.acceptOwnership();
        vm.prank(next);
        staged.acceptOwnership();
        assertEq(staged.owner(), next);
        assertEq(staged.pendingOwner(), address(0));
        vm.prank(owner);
        vm.expectRevert(StagedCapture.NotOwner.selector);
        staged.queueCap(1);
    }

    function test_theContractHoldsNothing() public {
        _authorized();
        assertEq(IERC20(token).balanceOf(address(staged)), 0);
        _captureStage(0);
        _refuseStage(1);
        _captureStage(2);
        assertEq(IERC20(token).balanceOf(address(staged)), 0);
    }
}

/// Runs the script's deployment without a broadcast, against the escrow code from Base.
contract DeployStagedCaptureHarness is DeployStagedCapture {
    function deploy(address owner, address brain) external returns (StagedCapture) {
        return _deploy(owner, brain);
    }
}

contract DeployStagedCaptureTest is StagedCaptureSetup {
    DeployStagedCaptureHarness internal script;

    function setUp() public override {
        super.setUp();
        script = new DeployStagedCaptureHarness();
    }

    function test_theScriptDeploysWithTheCapOfTwentyFiveUsdc() public {
        vm.chainId(8453);
        vm.expectRevert(bytes("OWNER has no code: it should be the Base Safe"));
        script.deploy(owner, brain);

        vm.etch(owner, hex"00");
        StagedCapture deployed = script.deploy(owner, brain);
        assertEq(deployed.cap(), 25e6);
        assertEq(deployed.token(), 0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913);
        assertEq(address(deployed.escrow()), address(ESCROW));
        assertEq(deployed.owner(), owner);
        assertEq(deployed.brain(), brain);
    }

    function test_theScriptTakesBaseSepoliaUsdcOnBaseSepolia() public {
        vm.chainId(84532);
        vm.etch(owner, hex"00");
        StagedCapture deployed = script.deploy(owner, brain);
        assertEq(deployed.token(), 0x036CbD53842c5426634e7929541eC2318f3dCF7e);
        assertEq(address(deployed.escrow()), address(ESCROW));
    }

    function test_theScriptRefusesAnyOtherChain() public {
        vm.etch(owner, hex"00");
        vm.expectRevert(bytes("not Base (8453) or Base Sepolia (84532): pass --rpc-url"));
        script.deploy(owner, brain);
    }
}
