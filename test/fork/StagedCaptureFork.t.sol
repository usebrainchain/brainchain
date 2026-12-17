// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {IAuthCaptureEscrow} from "../../src/escrow/JudgedCapture.sol";
import {StagedCapture} from "../../src/escrow/StagedCapture.sol";
import {StagedCaptureBase} from "../StagedCapture.t.sol";

// StagedCapture against the commerce-payments escrow, its ERC-3009 collector and USDC on a fork of
// Base (chain 8453) or Base Sepolia (84532), where the escrow has the same address and code. The payer
// signs a real USDC authorization. Skipped without a fork:
//   forge test --match-path test/fork/StagedCaptureFork.t.sol --fork-url https://mainnet.base.org -vv
//   forge test --match-path test/fork/StagedCaptureFork.t.sol --fork-url https://sepolia.base.org -vv
contract StagedCaptureForkTest is StagedCaptureBase {
    address constant BASE_USDC = 0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913;
    address constant SEPOLIA_USDC = 0x036CbD53842c5426634e7929541eC2318f3dCF7e;
    uint120 constant A0 = 3e6;
    uint120 constant A1 = 5e6;
    uint120 constant A2 = 12e6;

    StagedCapture.Stage[] stages;
    IAuthCaptureEscrow.PaymentInfo p;

    function setUp() public {
        if (block.chainid == 8453) token = BASE_USDC;
        else if (block.chainid == 84532) token = SEPOLIA_USDC;
        else return;
        staged = new StagedCapture(ESCROW, token, owner, brain, CAP);
        deal(token, payer, 100e6);
        stages.push(_stage("base job 1, stage 1", 1 days, A0));
        stages.push(_stage("base job 1, stage 2", 2 days, A1));
        stages.push(_stage("base job 1, stage 3", 3 days, A2));
        staged.register(BAR, stages);
        p = _stagedPayment(payer, BAR, stages);
    }

    modifier onFork() {
        vm.skip(token == address(0));
        _;
    }

    function test_theEscrowIsTheOneTheLocalTestsRun() public onFork {
        string memory json = vm.readFile("test/fixtures/commerce-payments-v1.1.0.json");
        assertEq(address(ESCROW).code, vm.parseJsonBytes(json, ".AuthCaptureEscrow.code"));
        assertEq(ERC3009_COLLECTOR.code, vm.parseJsonBytes(json, ".ERC3009PaymentCollector.code"));
        assertEq(TOKEN_STORE.code, vm.parseJsonBytes(json, ".TokenStore.code"));
    }

    function _settle(uint8 i, bool accepted) internal {
        StagedCapture.Decision memory d = _stagedDecision(p, i, stages[i].task, accepted, 9_200);
        bytes memory sig = _signStaged(brainKey, d);
        if (!accepted) return staged.refuse(p, d, sig);
        vm.warp(stages[i].windowsClose);
        staged.capture(p, d, sig);
    }

    function _fee(uint256 amount) internal pure returns (uint256) {
        return amount * FEE_BPS / 10_000;
    }

    /// Two stages accepted and one refused: one authorization, two captures and the rest back to the payer.
    function test_aThreeStageJobIsPaidStageByStage() public onFork {
        vm.prank(stranger);
        _authorizeStaged(payerKey, p);
        assertEq(IERC20(token).balanceOf(payer), 100e6 - (A0 + A1 + A2));
        assertEq(IERC20(token).balanceOf(ESCROW.getTokenStore(address(staged))), A0 + A1 + A2);

        _settle(0, true);
        assertEq(IERC20(token).balanceOf(payee), A0 - _fee(A0));
        _settle(1, false);
        assertEq(_held(p), A1 + A2, "the refused stage waits for the last");
        _settle(2, true);

        assertEq(IERC20(token).balanceOf(payee), A0 + A2 - _fee(A0) - _fee(A2));
        assertEq(IERC20(token).balanceOf(feeRecipient), _fee(A0) + _fee(A2));
        assertEq(IERC20(token).balanceOf(payer), 100e6 - A0 - A2);
        (, uint120 capturable, uint120 refundable) = ESCROW.paymentState(ESCROW.getHash(p));
        assertEq(capturable, 0);
        assertEq(refundable, A0 + A2, "captured, and refundable only by the operator, which has no refund call");
    }

    function test_anUndecidedRestIsReclaimedByThePayerAlone() public onFork {
        _authorizeStaged(payerKey, p);
        _settle(0, true);
        vm.warp(p.authorizationExpiry);
        vm.deal(payer, 0.001 ether);
        vm.prank(payer);
        ESCROW.reclaim(p);
        assertEq(IERC20(token).balanceOf(payer), 100e6 - A0);
        assertEq(_held(p), 0);
    }

    function test_anUnregisteredPlanIsNotHeld() public onFork {
        StagedCapture.Stage[] memory plan = new StagedCapture.Stage[](1);
        plan[0] = _stage("never registered", 1 days, 20e6);
        p = _stagedPayment(payer, BAR, plan);
        bytes memory sig = _authorization(payerKey, p);
        vm.expectRevert(StagedCapture.NoPlan.selector);
        staged.authorize(p, 20e6, ERC3009_COLLECTOR, sig);
        assertEq(IERC20(token).balanceOf(payer), 100e6);
    }
}
