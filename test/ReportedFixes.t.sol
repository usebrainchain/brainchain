// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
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
}
