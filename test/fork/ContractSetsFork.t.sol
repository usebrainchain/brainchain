// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DeployContractSets} from "../../script/DeployContractSets.s.sol";
import {ContractSets} from "../../src/ContractSets.sol";
import {GuardianGate} from "../../src/GuardianGate.sol";
import {TaskBoard} from "../../src/TaskBoard.sol";
import {ProposalBonds} from "../../src/flywheel/ProposalBonds.sol";
import {ContractSetsBase} from "../ContractSetsBase.sol";

/// Takes the set live on BrainChain through an upgrade: a bonded proposal on its own ProposalBonds, the decision on its
/// DecisionLog, the 48-hour wait and the switch. Skips unless BRAINCHAIN_RPC is set:
///   BRAINCHAIN_RPC=https://rpc.usebrainchain.com forge test --match-path test/fork/ContractSetsFork.t.sol -vv
contract ContractSetsForkTest is ContractSetsBase {
    TaskBoard constant BOARD = TaskBoard(0xf72857aABB25Fe1393b57d2356A090A7000ED13e);
    ProposalBonds constant BONDS = ProposalBonds(0xfEFE2AEd07a28792fe395B07235c3d949be808f0);

    ContractSets internal sets;
    ContractSets.ContractSet internal live;
    ContractSets.ContractSet internal next;
    GuardianGate internal gate;

    function setUp() public {
        string memory rpc = vm.envOr("BRAINCHAIN_RPC", string(""));
        if (bytes(rpc).length == 0) vm.skip(true);
        vm.createSelectFork(rpc);
        DeployContractSets script = new DeployContractSets();
        live = script.setOf(BOARD, BONDS);
        sets = new ContractSets("3.6.0", live);
        gate = live.gate;
        next = _deploySet(
            Terms(
                live.log.owner(),
                live.log.brain(),
                gate.safe(),
                gate.watcher(),
                BOARD.token(),
                BONDS.token(),
                live.executor.changeThresholdBps(),
                live.executor.timelock()
            )
        );
    }

    function test_theLiveSetIsReplacedByABondedProposal() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        sets.check(u);

        address proposer = makeAddr("proposer");
        uint128 bond = BONDS.bond();
        IERC20 token = BONDS.token();
        deal(address(token), proposer, bond);
        vm.startPrank(proposer);
        token.approve(address(BONDS), bond);
        uint256 proposal = BONDS.propose(address(sets), _call(u), "");
        vm.stopPrank();

        uint256 decisionId = _decide(sets, u, YES, 9_300);
        BONDS.settle(proposal, decisionId);
        assertEq(token.balanceOf(proposer), bond);

        sets.queue(decisionId, u);
        skip(live.executor.timelock() - 1);
        vm.expectRevert(ContractSets.NotReady.selector);
        sets.adopt(u);
        skip(1);
        vm.expectRevert(abi.encodeWithSelector(ContractSets.Miswired.selector, address(next.gate)));
        sets.adopt(u);
        _seatGate(next);
        sets.adopt(u);
        assertEq(address(sets.current().set.board), address(next.board));
    }

    function test_theLiveWatcherVetoes() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        bytes32 subject = sets.queue(_decide(sets, u, YES, 9_300), u);
        vm.prank(gate.watcher());
        sets.veto(subject, "the evidence does not match");
        skip(live.executor.timelock());
        vm.expectRevert(ContractSets.VetoStands.selector);
        sets.adopt(u);
        address admin = live.log.owner();
        vm.prank(admin);
        sets.clearVeto();
        vm.expectRevert(ContractSets.NotQueued.selector);
        sets.adopt(u);
    }
}
