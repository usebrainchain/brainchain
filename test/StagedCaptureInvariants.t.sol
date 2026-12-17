// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IAuthCaptureEscrow} from "../src/escrow/JudgedCapture.sol";
import {StagedCapture} from "../src/escrow/StagedCapture.sol";
import {MockERC3009} from "./MockERC3009.sol";
import {StagedCaptureBase, StagedCaptureSetup} from "./StagedCapture.t.sol";

contract StagedCaptureHandler is StagedCaptureBase {
    /// A held payment, and the handler's own account of it: the stages it has
    /// seen settle and what the escrow should still hold.
    struct Held {
        IAuthCaptureEscrow.PaymentInfo info;
        uint256 capAtAuthorization;
        uint256 brainKey;
        uint256 settledMask;
        uint256 modelHeld;
    }

    MockERC3009 internal immutable usdc;
    uint256[3] internal payerKeys;
    address[2] internal payees;
    uint256 internal currentBrainKey;
    uint256[] internal formerBrainKeys;
    mapping(address => bool) internal revokedKey;
    mapping(uint256 salt => StagedCapture.Stage[]) internal plans;
    mapping(uint256 salt => uint16) internal bars;

    Held[] internal payments;
    mapping(address => uint256) public expected;
    uint256 public heldSum;

    uint256 public capturedWithoutClearing;
    uint256 public capturedBeforeWindows;
    uint256 public refusedOnClearing;
    uint256 public movedOnAnUnfitDecision;
    uint256 public movedWithoutTheBoundKey;
    uint256 public movedAcrossPaymentsOrStages;
    uint256 public settledTwice;
    uint256 public capturedMoreThanHeld;
    uint256 public authorizedOverCap;
    uint256 public heldUndecidable;

    constructor(StagedCapture staged_, MockERC3009 usdc_, address owner_, uint256 brainKey_) {
        staged = staged_;
        usdc = usdc_;
        token = address(usdc_);
        owner = owner_;
        currentBrainKey = brainKey_;
        payerKeys = [uint256(keccak256("payer 0")), uint256(keccak256("payer 1")), uint256(keccak256("payer 2"))];
        payees = [makeAddr("payee 0"), makeAddr("payee 1")];
    }

    /// One draft in eight is broken so that the payment could never settle.
    function authorize(
        uint256 payerSeed,
        uint256 payeeSeed,
        uint256 planSeed,
        uint16 bar,
        uint32 margin,
        uint16 feeBps,
        uint256 unfitSeed
    ) external {
        uint256 key = payerKeys[payerSeed % 3];
        uint256 unfit = uint256(keccak256(abi.encode(unfitSeed)));
        (IAuthCaptureEscrow.PaymentInfo memory p, bool decidable) =
            _drafted(vm.addr(key), planSeed, bar, margin, unfit % 8 == 0 ? 1 + (unfit >> 3) % 4 : 0);
        p.receiver = payees[payeeSeed % 2];
        p.minFeeBps = uint16(bound(feeBps, 0, 1_000));
        p.maxFeeBps = p.minFeeBps;
        if (p.minFeeBps == 0 && feeBps % 2 == 0) p.feeReceiver = address(0);
        _hold(key, p, decidable);
    }

    function decide(
        uint256 index,
        uint256 stageSeed,
        bool accepted,
        uint16 confidence,
        bool capture,
        bool waitForWindows,
        bool preliminary
    ) external {
        if (payments.length == 0) return;
        index %= payments.length;
        Held storage h = payments[index];
        StagedCapture.Stage[] storage plan = plans[h.info.salt];
        // One draw in five names a stage past the plan's end.
        uint8 stage = uint8(stageSeed % (plan.length + (stageSeed % 5 == 0 ? 2 : 0)));
        bytes24 task = stage < plan.length ? plan[stage].task : plan[0].task;
        if (waitForWindows && stage < plan.length && block.timestamp < plan[stage].windowsClose) {
            vm.warp(plan[stage].windowsClose);
        }
        StagedCapture.Decision memory d =
            _stagedDecision(h.info, stage, task, accepted, uint16(bound(confidence, 0, 10_500)));
        d.isFinal = !preliminary;
        _apply(index, d, h.brainKey, capture);
    }

    /// A decision about one payment's stage, tried on another payment.
    function decideAcross(uint256 from, uint256 to, uint256 stageSeed, bool capture) external {
        if (payments.length == 0) return;
        Held storage a = payments[from % payments.length];
        StagedCapture.Stage[] storage plan = plans[a.info.salt];
        uint8 stage = uint8(stageSeed % plan.length);
        to %= payments.length;
        _apply(to, _stagedDecision(a.info, stage, plan[stage].task, capture, 10_000), payments[to].brainKey, capture);
    }

    /// A brain that pairs one stage's index with another stage's task, or another payment's.
    function decideMismatched(uint256 index, uint256 stageSeed, uint256 other, bool capture) external {
        if (payments.length == 0) return;
        index %= payments.length;
        Held storage h = payments[index];
        StagedCapture.Stage[] storage plan = plans[h.info.salt];
        StagedCapture.Stage[] storage otherPlan = plans[payments[other % payments.length].info.salt];
        uint8 stage = uint8(stageSeed % plan.length);
        bytes24 task = otherPlan[(stageSeed >> 8) % otherPlan.length].task;
        _apply(index, _stagedDecision(h.info, stage, task, capture, 10_000), h.brainKey, capture);
    }

    /// The owner's current key, a former key or a payer's key, on a payment bound to another key.
    function decideWithAnotherKey(uint256 index, uint256 keySeed, uint256 stageSeed, bool capture) external {
        if (payments.length == 0) return;
        index %= payments.length;
        Held storage h = payments[index];
        StagedCapture.Stage[] storage plan = plans[h.info.salt];
        uint8 stage = uint8(stageSeed % plan.length);
        uint256 key = keySeed % 3 == 0
            ? currentBrainKey
            : formerBrainKeys.length > 0 && keySeed % 3 == 1
                ? formerBrainKeys[keySeed % formerBrainKeys.length]
                : payerKeys[keySeed % 3];
        _apply(index, _stagedDecision(h.info, stage, plan[stage].task, capture, 10_000), key, capture);
    }

    /// Rare, so most of a run has a live key: one call in sixteen revokes, half of those the current key.
    function revoke(uint256 index, uint256 seed) external {
        uint256 roll = uint256(keccak256(abi.encode(seed)));
        if (roll % 16 != 0) return;
        bool current = roll % 32 == 0;
        if (payments.length == 0 && !current) return;
        uint256 key = current ? currentBrainKey : payments[index % payments.length].brainKey;
        vm.prank(owner);
        staged.revokeBrain(vm.addr(key));
        revokedKey[vm.addr(key)] = true;
    }

    function reclaim(uint256 index) external {
        if (payments.length == 0) return;
        Held storage h = payments[index % payments.length];
        vm.prank(h.info.payer);
        try ESCROW.reclaim(h.info) {
            expected[h.info.payer] += h.modelHeld;
            heldSum -= h.modelHeld;
            h.modelHeld = 0;
        } catch {}
    }

    function warp(uint32 seconds_) external {
        vm.warp(block.timestamp + bound(seconds_, 0, 1 days));
    }

    /// The owner names a new brain key or a new cap, and the delay runs out.
    function changeSetting(bool brainKey_, uint256 seed) external {
        vm.startPrank(owner);
        if (brainKey_) {
            uint256 next = uint256(keccak256(abi.encode("brain", seed))) % type(uint128).max + 1;
            staged.queueBrain(vm.addr(next));
            formerBrainKeys.push(currentBrainKey);
            currentBrainKey = next;
        } else {
            staged.queueCap(bound(seed, 0, 2 * CAP));
        }
        vm.stopPrank();
        vm.warp(block.timestamp + staged.DELAY());
        staged.execute(brainKey_ ? StagedCapture.Setting.Brain : StagedCapture.Setting.Cap);
    }

    function paymentCount() external view returns (uint256) {
        return payments.length;
    }

    function payment(uint256 i)
        external
        view
        returns (IAuthCaptureEscrow.PaymentInfo memory, uint256, address, uint256, uint256, uint256)
    {
        Held storage h = payments[i];
        return
            (h.info, h.capAtAuthorization, vm.addr(h.brainKey), h.settledMask, h.modelHeld, plans[h.info.salt].length);
    }

    function actors() external view returns (address[] memory list) {
        list = new address[](7);
        for (uint256 i; i < 3; ++i) {
            list[i] = vm.addr(payerKeys[i]);
        }
        list[3] = payees[0];
        list[4] = payees[1];
        list[5] = feeRecipient;
        list[6] = stranger;
    }

    /// A plan of one to four stages over a small set of tasks, each closing
    /// within three days and sometimes more than the cap in all, and a payment
    /// for it. `fault` 1 to 4 leaves the plan unregistered, sets a bar above
    /// 10,000, holds one unit more than the stages add up to, or leaves less
    /// than the margin after the last stage's windows.
    function _drafted(address payer_, uint256 seed, uint16 bar, uint32 margin, uint256 fault)
        internal
        returns (IAuthCaptureEscrow.PaymentInfo memory p, bool decidable)
    {
        bar = fault == 2 ? uint16(bound(bar, 10_001, type(uint16).max)) : uint16(bound(bar, 0, 10_000));
        StagedCapture.Stage[] memory stages = new StagedCapture.Stage[](1 + seed % 4);
        uint48 lastClose;
        for (uint256 i; i < stages.length; ++i) {
            uint256 r = uint256(keccak256(abi.encode(seed, i)));
            stages[i] = StagedCapture.Stage({
                task: bytes24(keccak256(abi.encode("task", r % 8))),
                windowsClose: uint48(block.timestamp + r % 3 days),
                amount: uint120(1 + (r >> 64) % (CAP / 2))
            });
            if (stages[i].windowsClose > lastClose) lastClose = stages[i].windowsClose;
        }
        if (fault != 1) _register(bar, stages);

        p = _stagedPayment(payer_, bar, stages);
        uint256 total = p.maxAmount;
        if (fault == 3) p.maxAmount += 1;
        p.authorizationExpiry =
            lastClose + uint48(fault == 4 ? bound(margin, 1 hours, 1 days - 1) : bound(margin, 1 days, 4 days));
        p.refundExpiry = p.authorizationExpiry;
        decidable = plans[p.salt].length > 0 && total == p.maxAmount
            && lastClose + staged.CAPTURE_MARGIN() <= p.authorizationExpiry;
    }

    function _register(uint16 bar, StagedCapture.Stage[] memory stages) internal {
        try staged.register(bar, stages) returns (uint256 salt) {
            if (plans[salt].length > 0) return;
            for (uint256 i; i < stages.length; ++i) {
                plans[salt].push(stages[i]);
            }
            bars[salt] = bar;
        } catch {}
    }

    function _hold(uint256 key, IAuthCaptureEscrow.PaymentInfo memory p, bool decidable) internal {
        uint256 amount = p.maxAmount;
        usdc.mint(p.payer, amount);
        expected[p.payer] += amount;
        bytes memory sig = _authorization(key, p);
        uint256 capNow = staged.cap();
        vm.prank(stranger);
        try staged.authorize(p, amount, ERC3009_COLLECTOR, sig) {
            if (amount > capNow) authorizedOverCap++;
            if (!decidable || revokedKey[vm.addr(currentBrainKey)]) heldUndecidable++;
            expected[p.payer] -= amount;
            heldSum += amount;
            payments.push(Held(p, capNow, currentBrainKey, 0, amount));
        } catch {}
    }

    function _apply(uint256 index, StagedCapture.Decision memory d, uint256 key, bool capture) internal {
        Held storage h = payments[index];
        IAuthCaptureEscrow.PaymentInfo memory p = h.info;
        StagedCapture.Stage[] storage plan = plans[p.salt];
        bytes memory sig = _signStaged(key, d);
        bool inPlan = d.stage < plan.length;
        bool sameTarget = inPlan && d.task == plan[d.stage].task && d.paymentInfoHash == ESCROW.getHash(p);
        bool fit = d.isFinal && d.confidenceBps <= 10_000;
        bool clears = d.accepted && d.confidenceBps >= bars[p.salt];
        bool boundKey = key == h.brainKey && !revokedKey[vm.addr(key)];

        vm.prank(stranger);
        if (capture) {
            try staged.capture(p, d, sig) {
                if (!clears) capturedWithoutClearing++;
                if (!fit) movedOnAnUnfitDecision++;
                if (!boundKey) movedWithoutTheBoundKey++;
                if (!sameTarget) {
                    movedAcrossPaymentsOrStages++;
                    return;
                }
                if (block.timestamp < plan[d.stage].windowsClose) capturedBeforeWindows++;
                uint256 amount = plan[d.stage].amount;
                if (amount > h.modelHeld) {
                    capturedMoreThanHeld++;
                    return;
                }
                uint256 fee = amount * p.minFeeBps / 10_000;
                expected[p.receiver] += amount - fee;
                expected[p.feeReceiver] += fee;
                h.modelHeld -= amount;
                heldSum -= amount;
                _settled(h, d.stage, plan.length);
            } catch {}
        } else {
            try staged.refuse(p, d, sig) {
                if (clears) refusedOnClearing++;
                if (!fit) movedOnAnUnfitDecision++;
                if (!boundKey) movedWithoutTheBoundKey++;
                if (!sameTarget) {
                    movedAcrossPaymentsOrStages++;
                    return;
                }
                _settled(h, d.stage, plan.length);
            } catch {}
        }
    }

    /// Marks a stage settled; once every stage is, what the payment still holds goes back to its payer.
    function _settled(Held storage h, uint8 stage, uint256 stageCount) internal {
        uint256 bit = uint256(1) << stage;
        if (h.settledMask & bit != 0) settledTwice++;
        h.settledMask |= bit;
        if (h.settledMask != (uint256(1) << stageCount) - 1) return;
        expected[h.info.payer] += h.modelHeld;
        heldSum -= h.modelHeld;
        h.modelHeld = 0;
    }
}

contract StagedCaptureInvariants is StagedCaptureSetup {
    StagedCaptureHandler internal handler;

    function setUp() public override {
        super.setUp();
        handler = new StagedCaptureHandler(staged, usdc, owner, brainKey);
        targetContract(address(handler));
    }

    /// Funds leave the escrow only to the payee, a stage at a time, on a final
    /// acceptance of that stage at or above the bar, or back to the payer.
    function invariant_fundsMoveOnlyByTheRules() public view {
        assertEq(handler.capturedWithoutClearing(), 0, "captured without an acceptance at the bar");
        assertEq(handler.capturedBeforeWindows(), 0, "captured inside the stage's windows");
        assertEq(handler.refusedOnClearing(), 0, "refused an acceptance at the bar");
        assertEq(handler.movedOnAnUnfitDecision(), 0, "moved on a preliminary or out-of-range decision");
        assertEq(handler.movedWithoutTheBoundKey(), 0, "moved without the key bound at authorization");
        assertEq(handler.capturedMoreThanHeld(), 0, "captured a stage the payment no longer held");

        address[] memory actors = handler.actors();
        for (uint256 i; i < actors.length; ++i) {
            assertEq(usdc.balanceOf(actors[i]), handler.expected(actors[i]), "an actor's balance moved off the rules");
        }
        assertEq(usdc.balanceOf(ESCROW.getTokenStore(address(staged))), handler.heldSum(), "store holds what is held");
        assertEq(usdc.balanceOf(address(staged)), 0);
        assertEq(usdc.balanceOf(ERC3009_COLLECTOR), 0);
    }

    function invariant_aDecisionSettlesOnlyItsOwnStageOnce() public view {
        assertEq(handler.movedAcrossPaymentsOrStages(), 0);
        assertEq(handler.settledTwice(), 0);
    }

    /// The contract's record of settled stages is the handler's, each payment
    /// holds what its unsettled and refused stages add up to, and a payment
    /// with every stage settled holds nothing.
    function invariant_whatIsHeldFollowsTheStages() public view {
        for (uint256 i; i < handler.paymentCount(); ++i) {
            (IAuthCaptureEscrow.PaymentInfo memory p,,, uint256 mask, uint256 modelHeld, uint256 stageCount) =
                handler.payment(i);
            bytes32 hash = ESCROW.getHash(p);
            assertEq(staged.settled(hash), mask, "settled stages");
            assertEq(_held(p), modelHeld, "held amount");
            if (mask == (uint256(1) << stageCount) - 1) assertEq(_held(p), 0, "a settled payment holds nothing");
        }
    }

    function invariant_theCapHolds() public view {
        assertEq(handler.authorizedOverCap(), 0);
        uint256 capturable;
        for (uint256 i; i < handler.paymentCount(); ++i) {
            (IAuthCaptureEscrow.PaymentInfo memory p, uint256 capAtAuthorization,,,,) = handler.payment(i);
            assertLe(p.maxAmount, capAtAuthorization, "a payment above the cap in force");
            capturable += _held(p);
        }
        assertEq(capturable, handler.heldSum(), "the escrow's own balances agree");
    }

    /// Every held payment has a registered plan that adds up to it, room to
    /// capture every stage, and a live key bound to it when it was taken.
    function invariant_everyPaymentCanBeDecided() public view {
        assertEq(handler.heldUndecidable(), 0);
        for (uint256 i; i < handler.paymentCount(); ++i) {
            (IAuthCaptureEscrow.PaymentInfo memory p,, address key,,,) = handler.payment(i);
            assertEq(staged.brainOf(ESCROW.getHash(p)), key, "bound to the key in force at authorization");
        }
    }
}
