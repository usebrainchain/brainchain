// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";

import {DeployErc8183Base} from "../script/DeployErc8183Base.s.sol";
import {IERC8183} from "../src/interfaces/IERC8183.sol";
import {Erc8183AppealHook} from "../src/evaluators/Erc8183AppealHook.sol";
import {Erc8183Evaluator} from "../src/evaluators/Erc8183Evaluator.sol";
import {MockERC20} from "./MockERC20.sol";

/// The parts of the reference job contract these tests drive beyond IERC8183.
interface IReferenceJobContract is IERC8183 {
    function createJob(
        address provider,
        address evaluator,
        uint48 expiredAt,
        string calldata description,
        address hook,
        uint256 providerAgentId
    ) external returns (uint256);
    function setBudget(uint256 jobId, address token, uint256 amount, bytes calldata optParams) external;
    function settleClaim(uint256 jobId, uint256 cumulativeAmount, bytes32 deliverable, bytes calldata optParams)
        external;
    function claimRefund(uint256 jobId) external;
    function setHookWhitelist(address hook, bool status) external;
    function upgradeToAndCall(address implementation, bytes calldata data) external payable;
    function hasRole(bytes32 role, address account) external view returns (bool);
    function ADMIN_ROLE() external view returns (bytes32);
    function DEFAULT_ADMIN_ROLE() external view returns (bytes32);
}

/// The deployment script's contracts against the reference ERC-8183 job contract itself, built from
/// erc-8183/base-contracts at 142e669 (the fixture the script deploys), behind its proxy, with the Safe's calls made
/// as the script prints them. The other ERC-8183 suites run against a reduced copy; this one checks that the
/// deployed reference behaves as that copy does on every path the evaluator and hook rely on, milestone claims
/// included, which the copy leaves out.
contract Erc8183ReferenceTest is Test {
    uint256 internal constant BRAIN_KEY = 0xB4A1;
    uint256 internal constant BUDGET = 10e6;
    bytes32 internal constant DELIVERABLE = keccak256("the result");

    DeployErc8183Base internal script;
    DeployErc8183Base.Deployment internal d;
    IReferenceJobContract internal jobs;
    Erc8183Evaluator internal evaluator;
    Erc8183AppealHook internal hook;
    MockERC20 internal usdc;
    address internal brain = vm.addr(BRAIN_KEY);
    address internal safe = makeAddr("safe");
    address internal client = makeAddr("client");
    address internal provider = makeAddr("provider");
    address internal stranger = makeAddr("stranger");
    uint256 internal nextDecisionId = 1;

    function setUp() public {
        vm.etch(0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913, address(new MockERC20()).code);
        usdc = MockERC20(0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913);
        script = new DeployErc8183Base();
        d = script.deploy(safe, brain);
        jobs = IReferenceJobContract(d.jobs);
        evaluator = Erc8183Evaluator(d.evaluator);
        hook = Erc8183AppealHook(d.hook);

        DeployErc8183Base.Call[] memory calls = script.safeCalls(d);
        for (uint256 i; i < calls.length; ++i) {
            vm.prank(safe);
            (bool ok,) = calls[i].to.call(calls[i].data);
            assertTrue(ok, calls[i].what);
        }
        vm.warp(block.timestamp + script.DELAY());
        vm.prank(stranger);
        evaluator.acceptHook(d.hook);

        address[2] memory parties = [client, provider];
        for (uint256 i; i < 2; ++i) {
            usdc.mint(parties[i], 100e6);
            vm.startPrank(parties[i]);
            usdc.approve(d.jobs, type(uint256).max);
            usdc.approve(d.hook, type(uint256).max);
            vm.stopPrank();
        }
    }

    function test_theContractsAreTheSafesAtThePredictedAddresses() public view {
        DeployErc8183Base.Deployment memory p = script.predict(safe, brain);
        assertEq(p.implementation, d.implementation);
        assertEq(p.jobs, d.jobs);
        assertEq(p.evaluator, d.evaluator);
        assertEq(p.hook, d.hook);
        script.checkDeployment(d, safe, brain);
        assertTrue(script.ready(d));
        assertFalse(jobs.hasRole(jobs.ADMIN_ROLE(), address(script)));
        assertFalse(jobs.hasRole(jobs.DEFAULT_ADMIN_ROLE(), address(script)));
    }

    function test_aStoppedDeploymentResumes() public {
        DeployErc8183Base.Deployment memory again = script.deploy(safe, brain);
        assertEq(again.jobs, d.jobs);
        assertEq(again.hook, d.hook);
    }

    function test_aNewBrainKeyMovesOnlyTheEvaluatorAndHook() public {
        DeployErc8183Base.Deployment memory other = script.predict(safe, makeAddr("next-brain"));
        assertEq(other.implementation, d.implementation);
        assertEq(other.jobs, d.jobs);
        assertTrue(other.evaluator != d.evaluator && other.hook != d.hook);
    }

    function test_onlyTheSafeAdministersTheJobContract() public {
        vm.startPrank(stranger);
        vm.expectRevert();
        jobs.setHookWhitelist(stranger, true);
        vm.expectRevert();
        jobs.upgradeToAndCall(d.implementation, "");
        vm.stopPrank();
        vm.prank(safe);
        jobs.setHookWhitelist(d.hook, true);
    }

    function test_unappealedAcceptancePaysTheProviderAfterTheWindow() public {
        uint256 id = _submitted(BUDGET);
        _decide(id, false, true, 9_000);
        uint256 window = script.WINDOW();
        vm.expectRevert(Erc8183AppealHook.WindowOpen.selector);
        evaluator.finalize(d.jobs, id);
        vm.warp(block.timestamp + window + 1);
        vm.prank(stranger);
        evaluator.finalize(d.jobs, id);
        assertEq(uint8(jobs.getJob(id).status), uint8(IERC8183.JobStatus.Completed));
        assertEq(usdc.balanceOf(provider), 100e6 + BUDGET);
        assertEq(usdc.balanceOf(d.jobs), 0);
    }

    function test_aReversedAppealRefundsTheClientAndItsBond() public {
        uint256 id = _submitted(BUDGET);
        _decide(id, false, true, 9_000);
        vm.prank(client);
        hook.appeal(id);
        assertEq(usdc.balanceOf(d.hook), 1e6);
        _decide(id, true, false, 9_000);
        assertEq(uint8(jobs.getJob(id).status), uint8(IERC8183.JobStatus.Rejected));
        assertEq(usdc.balanceOf(client), 100e6);
        assertEq(usdc.balanceOf(provider), 100e6);
        assertEq(usdc.balanceOf(d.hook), 0);
    }

    function test_aConfirmedAppealPaysTheBondToTheSideThatWon() public {
        uint256 id = _submitted(BUDGET);
        _decide(id, false, false, 9_000);
        vm.prank(provider);
        hook.appeal(id);
        _decide(id, true, false, 9_000);
        assertEq(uint8(jobs.getJob(id).status), uint8(IERC8183.JobStatus.Rejected));
        assertEq(usdc.balanceOf(client), 100e6 + script.BOND());
        assertEq(usdc.balanceOf(provider), 100e6 - script.BOND());
        assertEq(usdc.balanceOf(d.hook), 0);
    }

    function test_aBudgetOverTwentyFiveUsdcIsRefused() public {
        uint256 cap = script.CAP();
        bytes memory pinned = _pinned();
        uint256 id = _created();
        vm.prank(provider);
        jobs.setBudget(id, address(usdc), cap + 1, "");
        vm.prank(client);
        vm.expectRevert(Erc8183AppealHook.OverCap.selector);
        jobs.fund(id, address(usdc), cap + 1, pinned);

        vm.prank(provider);
        jobs.setBudget(id, address(usdc), cap, "");
        vm.prank(client);
        jobs.fund(id, address(usdc), cap, pinned);
        assertEq(usdc.balanceOf(d.jobs), cap);
    }

    function test_fundingNeedsTheTermsPinned() public {
        bytes memory higherBond = abi.encode(5e6, script.WINDOW(), script.RULING_PERIOD());
        uint256 id = _created();
        vm.prank(provider);
        jobs.setBudget(id, address(usdc), BUDGET, "");
        vm.startPrank(client);
        vm.expectRevert(Erc8183AppealHook.TermsNotPinned.selector);
        jobs.fund(id, address(usdc), BUDGET, "");
        vm.expectRevert(Erc8183AppealHook.TermsChanged.selector);
        jobs.fund(id, address(usdc), BUDGET, higherBond);
        vm.stopPrank();
    }

    /// The reference lets a client pay part of a funded job before delivery, which the reduced copy leaves out:
    /// the hook lets it through, and the decision then settles what is left.
    function test_aMilestonePaidBeforeDeliveryLeavesTheRestToTheDecision() public {
        bytes memory pinned = _pinned();
        uint256 id = _created();
        vm.prank(provider);
        jobs.setBudget(id, address(usdc), BUDGET, "");
        vm.prank(client);
        jobs.fund(id, address(usdc), BUDGET, pinned);
        vm.prank(client);
        jobs.settleClaim(id, 4e6, keccak256("first part"), "");
        assertEq(usdc.balanceOf(provider), 100e6 + 4e6);
        vm.prank(provider);
        jobs.submit(id, DELIVERABLE, "");

        _decide(id, false, false, 9_000);
        vm.warp(block.timestamp + script.WINDOW() + 1);
        evaluator.finalize(d.jobs, id);
        assertEq(uint8(jobs.getJob(id).status), uint8(IERC8183.JobStatus.Rejected));
        assertEq(usdc.balanceOf(client), 100e6 - 4e6);
        assertEq(usdc.balanceOf(d.jobs), 0);
    }

    /// A job on this job contract without the hook is a plain escrow: the evaluator never decides it.
    function test_aJobWithoutTheHookIsNeverJudged() public {
        vm.prank(client);
        uint256 id = jobs.createJob(provider, d.evaluator, uint48(block.timestamp + 4 days), "brief", address(0), 0);
        vm.prank(provider);
        jobs.setBudget(id, address(usdc), 50e6, "");
        vm.prank(client);
        jobs.fund(id, address(usdc), 50e6, "");
        vm.prank(provider);
        jobs.submit(id, DELIVERABLE, "");
        Erc8183Evaluator.Decision memory dec = _decision(id, false, true, 9_000);
        bytes memory signature = _sign(dec);
        vm.expectRevert(Erc8183Evaluator.WrongHook.selector);
        evaluator.decide(dec, signature);
    }

    function test_aJobExpiresToItsClientWhenNoDecisionComes() public {
        uint256 id = _submitted(BUDGET);
        vm.warp(uint256(jobs.getJob(id).expiredAt) + 1 hours);
        jobs.claimRefund(id);
        assertEq(usdc.balanceOf(client), 100e6);
    }

    function _created() internal returns (uint256 id) {
        vm.prank(client);
        id = jobs.createJob(provider, d.evaluator, uint48(block.timestamp + 4 days), "brief", d.hook, 0);
    }

    function _submitted(uint256 budget) internal returns (uint256 id) {
        bytes memory pinned = _pinned();
        id = _created();
        vm.prank(provider);
        jobs.setBudget(id, address(usdc), budget, "");
        vm.prank(client);
        jobs.fund(id, address(usdc), budget, pinned);
        vm.prank(provider);
        jobs.submit(id, DELIVERABLE, "");
    }

    function _pinned() internal view returns (bytes memory) {
        return abi.encode(script.BOND(), script.WINDOW(), script.RULING_PERIOD());
    }

    function _decision(uint256 id, bool appeal, bool accept, uint16 confidenceBps)
        internal
        returns (Erc8183Evaluator.Decision memory)
    {
        return Erc8183Evaluator.Decision({
            jobContract: d.jobs,
            jobId: id,
            deliverable: DELIVERABLE,
            appeal: appeal,
            accept: accept,
            confidenceBps: confidenceBps,
            logChainId: 274663,
            decisionLog: 0x53e0137e45C8bAc1018802aD36060cDda3B159F0,
            decisionId: nextDecisionId++
        });
    }

    function _sign(Erc8183Evaluator.Decision memory dec) internal view returns (bytes memory) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(BRAIN_KEY, evaluator.hashDecision(dec));
        return abi.encodePacked(r, s, v);
    }

    function _decide(uint256 id, bool appeal, bool accept, uint16 confidenceBps) internal {
        Erc8183Evaluator.Decision memory dec = _decision(id, appeal, accept, confidenceBps);
        vm.prank(stranger);
        evaluator.decide(dec, _sign(dec));
    }
}
