// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {IAuthCaptureEscrow, JudgedCapture} from "../../src/escrow/JudgedCapture.sol";
import {DeployJudgedCaptureHarness, IERC3009Domain, JudgedCaptureBase} from "../JudgedCapture.t.sol";

interface IEscrowStore {
    function tokenStoreImplementation() external view returns (address);
}

interface ICollector {
    function authCaptureEscrow() external view returns (address);
}

/// JudgedCapture against the commerce-payments escrow, its ERC-3009 collector and the chain's own dollar on a fork.
/// The escrow and the collector have the same address and code on Base and Robinhood Chain, and the payer signs a
/// real authorization of the token. Each suite skips on any other chain:
///   forge test --match-path test/fork/JudgedCaptureFork.t.sol --fork-url https://mainnet.base.org -vv
///   forge test --match-path test/fork/JudgedCaptureFork.t.sol --fork-url https://rpc.mainnet.chain.robinhood.com -vv
abstract contract JudgedCaptureForkBase is JudgedCaptureBase {
    uint120 constant AMOUNT = 20e6;
    bytes24 constant TASK = bytes24(keccak256("fork order 1"));

    JudgedCapture.Terms terms;
    IAuthCaptureEscrow.PaymentInfo p;

    function _chain() internal pure virtual returns (uint256);

    function _dollar() internal pure virtual returns (address);

    function _fund(address to, uint256 amount) internal virtual;

    function setUp() public {
        if (block.chainid != _chain()) return;
        token = _dollar();
        judged = new JudgedCapture(ESCROW, token, owner, brain, CAP);
        _fund(payer, 100e6);
        terms = _terms(TASK);
        p = _payment(payer, AMOUNT, terms);
    }

    modifier onFork() {
        vm.skip(block.chainid != _chain());
        _;
    }

    function test_theLocalTestsRunTheCodeDeployedHere() public onFork {
        string memory json = vm.readFile("test/fixtures/commerce-payments-v1.1.0.json");
        assertEq(address(ESCROW).code, vm.parseJsonBytes(json, ".AuthCaptureEscrow.code"));
        assertEq(ERC3009_COLLECTOR.code, vm.parseJsonBytes(json, ".ERC3009PaymentCollector.code"));
        assertEq(TOKEN_STORE.code, vm.parseJsonBytes(json, ".TokenStore.code"));
        assertEq(IEscrowStore(address(ESCROW)).tokenStoreImplementation(), TOKEN_STORE);
        assertEq(ICollector(ERC3009_COLLECTOR).authCaptureEscrow(), address(ESCROW));
    }

    function test_theScriptDeploysForThisChainsDollar() public onFork {
        DeployJudgedCaptureHarness script = new DeployJudgedCaptureHarness();
        vm.etch(owner, hex"00");
        JudgedCapture deployed = script.deploy(owner, brain);
        assertEq(deployed.token(), _dollar());
        assertEq(deployed.cap(), CAP);
        assertEq(address(deployed.escrow()), address(ESCROW));
    }

    function test_anAcceptedTaskIsHeldThenCapturedToThePayeeWithTheFee() public onFork {
        vm.prank(stranger);
        _authorize(payerKey, p);
        assertEq(IERC20(token).balanceOf(payer), 100e6 - AMOUNT);
        assertEq(IERC20(token).balanceOf(ESCROW.getTokenStore(address(judged))), AMOUNT);

        JudgedCapture.Decision memory d = _decision(p, TASK, true, 9_100);
        bytes memory sig = _sign(brainKey, d);
        vm.expectRevert(JudgedCapture.WindowsOpen.selector);
        judged.capture(p, d, sig);

        vm.warp(terms.windowsClose);
        judged.capture(p, d, sig);
        uint256 fee = uint256(AMOUNT) * FEE_BPS / 10_000;
        assertEq(IERC20(token).balanceOf(payee), AMOUNT - fee);
        assertEq(IERC20(token).balanceOf(feeRecipient), fee);
        assertEq(_held(p), 0);
        (, uint120 capturable, uint120 refundable) = ESCROW.paymentState(ESCROW.getHash(p));
        assertEq(capturable, 0);
        assertEq(refundable, AMOUNT, "captured, and refundable only by the operator, which has no refund call");
    }

    function test_aRefusedTaskIsVoidedInFullAtOnce() public onFork {
        _authorize(payerKey, p);
        JudgedCapture.Decision memory d = _decision(p, TASK, false, 9_600);
        judged.void(p, d, _sign(brainKey, d));
        assertEq(IERC20(token).balanceOf(payer), 100e6);
        assertEq(IERC20(token).balanceOf(payee), 0);
        assertEq(_held(p), 0);
    }

    function test_aPreliminaryDecisionMovesNothing() public onFork {
        _authorize(payerKey, p);
        vm.warp(terms.windowsClose);
        JudgedCapture.Decision memory d = _decision(p, TASK, true, 9_900);
        d.isFinal = false;
        bytes memory sig = _sign(brainKey, d);
        vm.expectRevert(JudgedCapture.NotFinal.selector);
        judged.capture(p, d, sig);
        assertEq(_held(p), AMOUNT);
    }

    function test_anUndecidedTaskIsReclaimedByThePayerAlone() public onFork {
        _authorize(payerKey, p);
        vm.warp(p.authorizationExpiry);
        // The payer's own transaction, so on a fork the caller needs gas money.
        vm.deal(payer, 0.001 ether);
        vm.prank(payer);
        ESCROW.reclaim(p);
        assertEq(IERC20(token).balanceOf(payer), 100e6);
        assertEq(_held(p), 0);
    }

    function test_theCapHolds() public onFork {
        p = _payment(payer, uint120(CAP + 1), terms);
        bytes memory sig = _authorization(payerKey, p);
        vm.expectRevert(JudgedCapture.OverCap.selector);
        judged.authorize(p, CAP + 1, ERC3009_COLLECTOR, sig);
    }

    /// The decision's domain names the chain, so a decision signed for the same contract address on another chain
    /// recovers to some other key.
    function test_aDecisionSignedForAnotherChainMovesNothing() public onFork {
        _authorize(payerKey, p);
        vm.warp(terms.windowsClose);
        JudgedCapture.Decision memory d = _decision(p, TASK, true, 9_900);
        vm.chainId(_chain() == 8453 ? 4663 : 8453);
        bytes memory elsewhere = _sign(brainKey, d);
        vm.chainId(_chain());
        vm.expectRevert(JudgedCapture.NotBrain.selector);
        judged.capture(p, d, elsewhere);
        assertEq(_held(p), AMOUNT);
    }
}

contract JudgedCaptureForkTest is JudgedCaptureForkBase {
    address constant USDC = 0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913;

    function _chain() internal pure override returns (uint256) {
        return 8453;
    }

    function _dollar() internal pure override returns (address) {
        return USDC;
    }

    function _fund(address to, uint256 amount) internal override {
        deal(USDC, to, amount);
    }
}

contract JudgedCaptureRobinhoodForkTest is JudgedCaptureForkBase {
    address constant USDG = 0x5fc5360D0400a0Fd4f2af552ADD042D716F1d168;
    address constant WETH_USDG_POOL = 0x52e65B17fB6E5BA00Ed806f37Afcd2DaA50271Ca;

    function _chain() internal pure override returns (uint256) {
        return 4663;
    }

    function _dollar() internal pure override returns (address) {
        return USDG;
    }

    function _fund(address to, uint256 amount) internal override {
        vm.prank(WETH_USDG_POOL);
        IERC20(USDG).transfer(to, amount);
    }

    /// What a client needs to sign USDG's ReceiveWithAuthorization for the collector.
    function test_thePayerSignsUnderGlobalDollarsDomain() public onFork {
        bytes32 domain = keccak256(
            abi.encode(
                keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
                keccak256("Global Dollar"),
                keccak256("1"),
                4663,
                USDG
            )
        );
        assertEq(IERC3009Domain(USDG).DOMAIN_SEPARATOR(), domain);
    }
}
