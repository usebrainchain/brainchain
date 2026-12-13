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
import {MockERC20} from "./MockERC20.sol";

/// Allow-listing goes through ProposalBonds only as the worker's own application, in its exact encoding.
/// On 3.6.0 anyone could bond setWorkerAllowed(worker, true), hold the worker's application for the whole
/// window and take the bond back, since the brain never decides a third party's allow.
contract ApplicationBindingTest is Test {
    bytes32 internal constant YES = bytes32(uint256(1));
    uint128 internal constant BOND = 62_500e18;

    address internal brain = makeAddr("brain");
    address internal guardian = makeAddr("guardian");
    address internal worker = makeAddr("worker");
    address internal attacker = makeAddr("attacker");

    TestBRAIN internal brainToken;
    DecisionLog internal decisionLog;
    DecisionExecutor internal executor;
    ModelRegistry internal registry;
    TaskBoard internal board;
    ProposalBonds internal bonds;

    function setUp() public {
        MockERC20 usdg = new MockERC20();
        brainToken = new TestBRAIN(address(this), 1_000_000e18);
        decisionLog = new DecisionLog(address(this), brain);
        executor = new DecisionExecutor(decisionLog, IERC20(address(usdg)), guardian, 6_000, 48 hours, 5, 2e6, 10e6);
        registry = new ModelRegistry(address(this));
        WorkerStaking staking = new WorkerStaking(IERC20(address(brainToken)), address(this), 250_000e18, 3 days, 2_000);
        board = new TaskBoard(
            IERC20(address(usdg)),
            decisionLog,
            registry,
            staking,
            address(this),
            guardian,
            TaskBoard.Config(1_500, 8_000, 8_000, 30 minutes, 3 days, 6 hours, 6 hours, 6 hours, 1e6)
        );
        registry.setOwner(address(executor));
        board.setOwner(address(executor));
        vm.prank(guardian);
        executor.bindBoard(board);
        bonds = new ProposalBonds(
            IERC20(address(brainToken)), decisionLog, IDecisionExecutor(address(executor)), address(this), BOND, 7 days
        );
        _fund(worker);
        _fund(attacker);
    }

    function _fund(address who) internal {
        brainToken.transfer(who, BOND);
        vm.prank(who);
        brainToken.approve(address(bonds), BOND);
    }

    function _allow(address account, bool allowed) internal pure returns (bytes memory) {
        return abi.encodeCall(TaskBoard.setWorkerAllowed, (account, allowed));
    }

    function _propose(address who, address target, bytes memory data) internal returns (uint256 id) {
        vm.prank(who);
        id = bonds.propose(target, data, "");
    }

    function _expectRefused(address who, address target, bytes memory data, bytes4 error) internal {
        vm.prank(who);
        vm.expectRevert(error);
        bonds.propose(target, data, "");
    }

    /// The brain adopts the call, the bond is settled on that decision, and the change runs after the timelock.
    function _adoptAndRun(uint256 id, bytes memory data) internal {
        bytes32 subject = executor.changeSubject(address(board), data);
        vm.prank(brain);
        uint256 d = decisionLog.record(DecisionLog.Kind.Change, subject, 0, YES, 9_000, 0, "");
        bonds.settle(id, d);
        vm.prank(brain);
        uint256 changeId = executor.queue(d, address(board), data);
        vm.warp(block.timestamp + 48 hours);
        executor.execute(changeId);
    }

    function test_aThirdPartyCannotProposeAWorkersApplication() public {
        _expectRefused(attacker, address(board), _allow(worker, true), ProposalBonds.NotOwnApplication.selector);
        assertEq(brainToken.balanceOf(attacker), BOND, "nothing was bonded");

        uint256 id = _propose(worker, address(board), _allow(worker, true));
        assertEq(bonds.openProposal(executor.changeSubject(address(board), _allow(worker, true))), id);
    }

    function test_aWorkerAppliesAndIsAllowedOnceAdopted() public {
        bytes memory data = _allow(worker, true);
        uint256 id = _propose(worker, address(board), data);
        assertEq(brainToken.balanceOf(worker), 0);

        _adoptAndRun(id, data);
        assertEq(uint8(bonds.get(id).state), uint8(ProposalBonds.State.Returned));
        assertEq(brainToken.balanceOf(worker), BOND, "an adopted application gets its bond back");
        assertTrue(board.workerAllowed(worker));
    }

    function test_anyoneCanProposeARevocation() public {
        _adoptAndRun(_propose(worker, address(board), _allow(worker, true)), _allow(worker, true));

        bytes memory data = _allow(worker, false);
        uint256 id = _propose(attacker, address(board), data);
        _adoptAndRun(id, data);
        assertEq(brainToken.balanceOf(attacker), BOND);
        assertFalse(board.workerAllowed(worker));
    }

    function test_paddedOrReEncodedAllowListCallsAreRefused() public {
        bytes memory exact = _allow(worker, true);

        // The board runs a padded allow as the exact one, so a padded third-party allow would reach the same result.
        vm.prank(address(executor));
        (bool ran,) = address(board).call(bytes.concat(exact, bytes1(0)));
        assertTrue(ran && board.workerAllowed(worker));

        bytes4 notExact = ProposalBonds.NotExactCall.selector;
        uint256 dirty = (uint256(1) << 160) | uint160(worker);
        bytes4 sel = TaskBoard.setWorkerAllowed.selector;

        _expectRefused(attacker, address(board), bytes.concat(exact, bytes1(0)), notExact);
        _expectRefused(attacker, address(board), bytes.concat(exact, bytes32(0)), notExact);
        _expectRefused(worker, address(board), bytes.concat(exact, bytes1(0)), notExact);
        _expectRefused(attacker, address(board), abi.encodePacked(sel, dirty, uint256(1)), notExact);
        _expectRefused(worker, address(board), abi.encodePacked(sel, dirty, uint256(1)), notExact);
        _expectRefused(worker, address(board), abi.encodePacked(sel, uint256(uint160(worker)), uint256(2)), notExact);
        _expectRefused(
            worker, address(board), abi.encodePacked(sel, uint256(uint160(worker)), type(uint256).max), notExact
        );
        _expectRefused(attacker, address(board), abi.encodePacked(sel), notExact);
        _expectRefused(attacker, address(board), abi.encodePacked(sel, uint256(uint160(worker))), notExact);
        _expectRefused(worker, address(board), _cut(exact, 67), notExact);
        _expectRefused(attacker, address(board), bytes.concat(_allow(worker, false), bytes1(0)), notExact);

        // Only the board has the function, and the check does not depend on which target is named.
        _expectRefused(attacker, address(executor), exact, ProposalBonds.NotOwnApplication.selector);
        _expectRefused(attacker, address(registry), exact, ProposalBonds.NotOwnApplication.selector);
        _expectRefused(attacker, makeAddr("anything"), exact, ProposalBonds.NotOwnApplication.selector);
    }

    /// Whatever follows the selector, a proposal opens exactly when the brain would decide it: the exact
    /// setWorkerAllowed(proposer, true), or the exact setWorkerAllowed(account, false). `shape` picks bits
    /// above the address, trailing bytes and a cut, so the 68-byte forms come up as often as the odd ones.
    function testFuzz_anAllowListCallOpensOnlyInTheFormTheBrainDecides(
        bool own,
        address account,
        uint96 high,
        uint8 flag,
        bytes calldata extra,
        uint8 shape,
        uint16 cut
    ) public {
        if (own) account = attacker;
        uint256 word = uint160(account);
        if (shape & 1 != 0) word |= uint256(high) << 160;
        uint256 allowed = [uint256(0), 1, 2, type(uint256).max - flag][flag % 4];
        bytes memory data = abi.encodePacked(TaskBoard.setWorkerAllowed.selector, word, allowed);
        if (shape & 2 != 0) data = bytes.concat(data, extra);
        if (shape & 4 != 0) data = _cut(data, 4 + uint256(cut) % (data.length - 3));

        bool exact = data.length == 68 && word >> 160 == 0 && allowed <= 1;
        bool opens = exact && (allowed == 0 || account == attacker);
        if (exact) assertEq(data, _allow(account, allowed == 1));

        vm.prank(attacker);
        (bool ok, bytes memory ret) =
            address(bonds).call(abi.encodeCall(ProposalBonds.propose, (makeAddr("target"), data, "")));
        assertEq(ok, opens);
        if (!ok) {
            bytes4 expected = exact ? ProposalBonds.NotOwnApplication.selector : ProposalBonds.NotExactCall.selector;
            assertEq(bytes4(ret), expected);
        }
    }

    function _cut(bytes memory data, uint256 length) internal pure returns (bytes memory out) {
        out = new bytes(length);
        for (uint256 i; i < length; ++i) {
            out[i] = data[i];
        }
    }
}
