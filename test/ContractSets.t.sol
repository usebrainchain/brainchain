// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {ContractSets} from "../src/ContractSets.sol";
import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {GuardianGate, IGuardedBoard, IGuardedExecutor} from "../src/GuardianGate.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {IDecisionExecutor, ProposalBonds} from "../src/flywheel/ProposalBonds.sol";
import {TestBRAIN} from "../src/testnet/TestBRAIN.sol";
import {ContractSetsBase} from "./ContractSetsBase.sol";
import {MockERC20} from "./MockERC20.sol";

contract ContractSetsTest is ContractSetsBase {
    address internal admin = makeAddr("admin timelock");
    address internal brain = makeAddr("brain");
    address internal safe = makeAddr("safe");
    address internal watcher = makeAddr("watcher");
    address internal proposer = makeAddr("proposer");
    address internal stranger = makeAddr("stranger");

    MockERC20 internal usdg;
    TestBRAIN internal brainToken;
    Terms internal terms;
    ContractSets.ContractSet internal first;
    ContractSets.ContractSet internal next;
    ContractSets internal sets;

    function setUp() public {
        vm.warp(1_790_000_000);
        usdg = new MockERC20();
        brainToken = new TestBRAIN(address(this), 1_000_000e18);
        terms = Terms(admin, brain, safe, watcher, IERC20(address(usdg)), IERC20(address(brainToken)), 6_000, 48 hours);
        first = _deploySet(terms);
        _seatGate(first);
        sets = new ContractSets("3.7.0", first);
        next = _deploySet(terms);
        _seatGate(next);
    }

    function _queued(ContractSets.Upgrade memory u) internal returns (bytes32) {
        return sets.queue(_decide(sets, u, YES, 9_500), u);
    }

    function _adopted(ContractSets.Upgrade memory u) internal returns (uint256) {
        _queued(u);
        skip(48 hours);
        return sets.adopt(u);
    }

    function _miswired(address account) internal {
        vm.expectRevert(abi.encodeWithSelector(ContractSets.Miswired.selector, account));
    }

    function test_startsOnTheSetItIsGiven() public view {
        ContractSets.Adopted memory a = sets.current();
        assertEq(sets.admin(), admin);
        assertEq(sets.count(), 1);
        assertEq(address(a.set.board), address(first.board));
        assertEq(a.release, "3.7.0");
        assertEq(a.since, block.timestamp);
        assertEq(a.decisionId, 0);
    }

    /// A bonded proposal through the current set's own ProposalBonds, to the next set being current.
    function test_aBondedProposalReplacesTheSet() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        sets.check(u);

        brainToken.transfer(proposer, 100e18);
        vm.startPrank(proposer);
        brainToken.approve(address(first.bonds), 100e18);
        uint256 proposal = first.bonds.propose(address(sets), _call(u), "data:application/json;base64,e30=");
        vm.stopPrank();
        assertEq(first.bonds.get(proposal).subject, sets.subjectOf(u), "the bond and the contract name one subject");

        uint256 decisionId = _decide(sets, u, YES, 9_200);
        first.bonds.settle(proposal, decisionId);
        assertEq(brainToken.balanceOf(proposer), 100e18, "an adopted proposal's bond comes back");

        vm.prank(stranger);
        bytes32 subject = sets.queue(decisionId, u);
        (uint64 eta,) = sets.pending(subject);
        assertEq(eta, block.timestamp + 48 hours);

        skip(48 hours - 1);
        vm.expectRevert(ContractSets.NotReady.selector);
        sets.adopt(u);

        skip(1);
        vm.expectEmit(address(sets));
        emit ContractSets.SetAdopted(1, decisionId, address(next.board), "3.8.0");
        vm.prank(stranger);
        assertEq(sets.adopt(u), 1);

        ContractSets.Adopted memory a = sets.current();
        assertEq(address(a.set.board), address(next.board));
        assertEq(a.release, "3.8.0");
        assertEq(a.decisionId, decisionId);
        assertEq(a.evidenceHash, u.evidenceHash);
        assertEq(address(sets.setAt(0).set.board), address(first.board), "the set before it stays on record");

        vm.expectRevert(ContractSets.SameSet.selector);
        sets.check(u);
        vm.expectRevert(ContractSets.UnknownSet.selector);
        sets.setAt(2);
    }

    function test_theExecutorRefusesTheCallSoOnlyThisContractRunsIt() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        uint256 decisionId = _decide(sets, u, YES, 9_500);
        vm.prank(brain);
        vm.expectRevert(DecisionExecutor.ForbiddenTarget.selector);
        first.executor.queue(decisionId, address(sets), _call(u));
    }

    function test_refusesAnUpgradeWithoutEvidence() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        u.evidenceHash = 0;
        vm.expectRevert(ContractSets.NoEvidence.selector);
        sets.check(u);
        u = _upgradeTo(next, "3.8.0");
        u.evidenceURI = "";
        vm.expectRevert(ContractSets.NoEvidence.selector);
        sets.check(u);
    }

    function test_refusesCodeThatIsNotTheCodeProposed() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        address[7] memory accounts = [
            address(next.log),
            address(next.executor),
            address(next.board),
            address(next.models),
            address(next.staking),
            address(next.bonds),
            address(next.gate)
        ];
        for (uint256 i; i < 7; ++i) {
            bytes memory code = accounts[i].code;
            vm.etch(accounts[i], bytes.concat(code, hex"00"));
            vm.expectRevert(abi.encodeWithSelector(ContractSets.CodeMismatch.selector, accounts[i]));
            sets.check(u);
            vm.etch(accounts[i], code);
        }
        sets.check(u);

        u.set.log = DecisionLog(stranger);
        u.code.log = sha256("");
        vm.expectRevert(abi.encodeWithSelector(ContractSets.CodeMismatch.selector, stranger));
        sets.check(u);
    }

    function test_codeChangedDuringTheWaitStopsTheUpgrade() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        _queued(u);
        skip(48 hours);
        vm.etch(address(next.board), bytes.concat(address(next.board).code, hex"00"));
        vm.expectRevert(abi.encodeWithSelector(ContractSets.CodeMismatch.selector, address(next.board)));
        sets.adopt(u);
    }

    function test_onlyAConfidentYesIsQueued() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        uint256 low = _decide(sets, u, YES, 8_999);
        vm.expectRevert(ContractSets.BelowThreshold.selector);
        sets.queue(low, u);
        uint256 no = _decide(sets, u, 0, 10_000);
        vm.expectRevert(ContractSets.BelowThreshold.selector);
        sets.queue(no, u);
        vm.expectRevert(ContractSets.StaleDecision.selector);
        sets.queue(low, u);
        sets.queue(_decide(sets, u, YES, 9_000), u);
    }

    function test_aHigherExecutorThresholdRaisesTheBar() public {
        terms.changeThresholdBps = 9_500;
        ContractSets.ContractSet memory strict = _deploySet(terms);
        _seatGate(strict);
        sets = new ContractSets("3.7.0", strict);
        ContractSets.ContractSet memory after_ = _deploySet(terms);
        _seatGate(after_);
        ContractSets.Upgrade memory u = _upgradeTo(after_, "3.8.0");
        uint256 decisionId = _decide(sets, u, YES, 9_499);
        vm.expectRevert(ContractSets.BelowThreshold.selector);
        sets.queue(decisionId, u);
        sets.queue(_decide(sets, u, YES, 9_500), u);
    }

    function test_aDecisionCoversOneExactUpgrade() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        uint256 decisionId = _decide(sets, u, YES, 9_500);

        ContractSets.Upgrade memory other = _upgradeTo(next, "3.8.0");
        other.evidenceHash = sha256("another evidence file");
        vm.expectRevert(ContractSets.BadDecision.selector);
        sets.queue(decisionId, other);

        bytes32 subject = sets.subjectOf(u);
        vm.prank(brain);
        uint256 grade = first.log.record(DecisionLog.Kind.Grade, subject, 0, YES, 10_000, 0, "");
        vm.expectRevert(ContractSets.BadDecision.selector);
        sets.queue(grade, u);

        sets.queue(decisionId, u);
        vm.expectRevert(ContractSets.DecisionUsed.selector);
        sets.queue(decisionId, u);
        vm.expectRevert(ContractSets.NotQueued.selector);
        sets.adopt(other);
    }

    function test_anOldDecisionIsNotQueued() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        uint256 decisionId = _decide(sets, u, YES, 9_500);
        uint256 snapshot = vm.snapshotState();
        skip(14 days);
        sets.queue(decisionId, u);
        vm.revertToState(snapshot);
        skip(14 days + 1);
        vm.expectRevert(ContractSets.StaleDecision.selector);
        sets.queue(decisionId, u);
    }

    function test_aQueuedUpgradeExpires() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        _queued(u);
        skip(48 hours + 14 days + 1);
        vm.expectRevert(ContractSets.Expired.selector);
        sets.adopt(u);
        _adopted(u);
        assertEq(sets.currentId(), 1, "a new decision starts a new wait");
    }

    function test_aVetoClosesEveryUpgradeUntilTheAdminClearsIt() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        ContractSets.ContractSet memory third = _deploySet(terms);
        _seatGate(third);
        ContractSets.Upgrade memory other = _upgradeTo(third, "3.8.1");
        bytes32 subject = _queued(u);
        _queued(other);

        vm.prank(stranger);
        vm.expectRevert(ContractSets.NotGuardian.selector);
        sets.veto(subject, "");
        vm.prank(brain);
        vm.expectRevert(ContractSets.NotGuardian.selector);
        sets.veto(subject, "");
        vm.prank(watcher);
        vm.expectRevert(ContractSets.NotQueued.selector);
        sets.veto(bytes32(0), "");

        vm.expectEmit(address(sets));
        emit ContractSets.Vetoed(subject, watcher, "the proofs are for other code");
        vm.prank(watcher);
        sets.veto(subject, "the proofs are for other code");

        skip(48 hours);
        vm.expectRevert(ContractSets.VetoStands.selector);
        sets.adopt(u);
        vm.expectRevert(ContractSets.VetoStands.selector);
        sets.adopt(other);
        uint256 again = _decide(sets, u, YES, 10_000);
        vm.expectRevert(ContractSets.VetoStands.selector);
        sets.queue(again, u);

        vm.prank(safe);
        vm.expectRevert(ContractSets.NotAdmin.selector);
        sets.clearVeto();
        vm.prank(admin);
        sets.clearVeto();
        vm.expectRevert(ContractSets.NotQueued.selector);
        sets.adopt(u);
        assertEq(sets.adopt(other), 1, "one the guardian did not veto runs once the admin reopens upgrades");
    }

    function test_theSafeAndTheSeatedGuardianCanVeto() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        uint256 snapshot = vm.snapshotState();
        bytes32 subject = _queued(u);
        vm.prank(safe);
        sets.veto(subject, "");
        assertTrue(sets.vetoStands());

        vm.revertToState(snapshot);
        address key = makeAddr("guardian key");
        subject = _queued(u);
        vm.prank(admin);
        first.executor.setGuardian(key);
        vm.prank(watcher);
        vm.expectRevert(ContractSets.NotGuardian.selector);
        sets.veto(subject, "");
        vm.prank(key);
        sets.veto(subject, "");
        assertTrue(sets.vetoStands());
    }

    function test_aDecisionFromBeforeTheSetWasAdoptedCountsForNothing() public {
        ContractSets.ContractSet memory third = _deploySet(terms);
        _seatGate(third);
        ContractSets.Upgrade memory later = _upgradeTo(third, "3.9.0");
        // The next set's log answers on an upgrade before that set is current.
        bytes32 early = next.executor.changeSubject(address(sets), _call(later));
        vm.prank(brain);
        uint256 decisionId = next.log.record(DecisionLog.Kind.Change, early, 0, YES, 10_000, 0, "");

        _adopted(_upgradeTo(next, "3.8.0"));
        assertEq(sets.subjectOf(later), early);
        vm.expectRevert(ContractSets.StaleDecision.selector);
        sets.queue(decisionId, later);
    }

    function test_anUpgradeQueuedUnderOneSetLapsesWithIt() public {
        ContractSets.ContractSet memory third = _deploySet(terms);
        _seatGate(third);
        ContractSets.Upgrade memory other = _upgradeTo(third, "3.8.1");
        _queued(other);
        _adopted(_upgradeTo(next, "3.8.0"));
        vm.expectRevert(ContractSets.NotQueued.selector);
        sets.adopt(other);
    }

    function test_refusesASetThatWeakensTheRulesForTheNextChange() public {
        terms.timelock = 48 hours - 1;
        ContractSets.Upgrade memory quick = _upgradeTo(_deploySet(terms), "3.8.0");
        vm.expectRevert(ContractSets.WeakerRules.selector);
        sets.check(quick);
        terms.timelock = 48 hours;
        terms.changeThresholdBps = 5_999;
        ContractSets.Upgrade memory loose = _upgradeTo(_deploySet(terms), "3.8.0");
        vm.expectRevert(ContractSets.WeakerRules.selector);
        sets.check(loose);
    }

    function test_refusesASetUnderAnotherAdminOrSafe() public {
        terms.admin = stranger;
        ContractSets.ContractSet memory s = _deploySet(terms);
        ContractSets.Upgrade memory u = _upgradeTo(s, "3.8.0");
        _miswired(address(s.log));
        sets.check(u);

        terms.admin = admin;
        terms.safe = stranger;
        s = _deploySet(terms);
        u = _upgradeTo(s, "3.8.0");
        _miswired(address(s.gate));
        sets.check(u);
    }

    function test_followsTheSafeTheAdminSeats() public {
        address newSafe = makeAddr("new safe");
        GuardianGate gate = new GuardianGate(
            newSafe, IGuardedExecutor(address(first.executor)), IGuardedBoard(address(first.board)), watcher
        );
        vm.prank(admin);
        first.executor.setGuardian(address(gate));
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        _miswired(address(next.gate));
        sets.check(u);
        terms.safe = newSafe;
        sets.check(_upgradeTo(_deploySet(terms), "3.8.0"));
    }

    /// Each seat and binding a set is checked for, broken one at a time.
    function test_refusesAMiswiredSet() public {
        ContractSets.ContractSet memory other = _deploySet(terms);
        _refused(address(next.executor), "decisions()", address(other.log));
        _refused(address(next.executor), "board()", address(other.board));
        _refused(address(next.executor), "models()", address(other.models));
        _refused(address(next.board), "owner()", stranger);
        _refused(address(next.board), "decisions()", address(other.log));
        _refused(address(next.board), "models()", address(other.models));
        _refused(address(next.board), "staking()", address(other.staking));
        _refused(address(next.models), "owner()", stranger);
        _refused(address(next.staking), "owner()", stranger);
        _refused(address(next.bonds), "owner()", stranger);
        _refused(address(next.bonds), "decisions()", address(other.log));
        _refused(address(next.bonds), "executor()", address(other.executor));
        _refused(address(next.gate), "executor()", address(other.executor));
        _refused(address(next.gate), "board()", address(other.board));
        sets.check(_upgradeTo(next, "3.8.0"));
    }

    function _refused(address account, string memory getter, address answer) internal {
        vm.mockCall(account, abi.encodeWithSignature(getter), abi.encode(answer));
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        _miswired(account);
        sets.check(u);
        vm.clearMockedCalls();
    }

    /// On testnet the executor owns the stake and bond terms.
    function test_acceptsStakeAndBondTermsOwnedByTheExecutor() public {
        next.bonds = new ProposalBonds(
            IERC20(address(brainToken)),
            next.log,
            IDecisionExecutor(address(next.executor)),
            address(next.executor),
            100e18,
            7 days
        );
        vm.prank(admin);
        next.staking.setOwner(address(next.executor));
        sets.check(_upgradeTo(next, "3.8.0"));
    }

    function test_refusesASetWithAChangeAlreadyQueued() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        _queued(u);
        bytes memory data = abi.encodeCall(TaskBoard.setFee, (1_000, stranger));
        bytes32 subject = next.executor.changeSubject(address(next.board), data);
        vm.startPrank(brain);
        uint256 decisionId = next.log.record(DecisionLog.Kind.Change, subject, 0, YES, 10_000, 0, "");
        next.executor.queue(decisionId, address(next.board), data);
        vm.stopPrank();
        skip(48 hours);
        vm.expectRevert(ContractSets.ChangesQueued.selector);
        sets.adopt(u);
    }

    function test_theSeatsMustBeFilledWhenItRuns() public {
        ContractSets.ContractSet memory s = _deploySet(terms);
        vm.prank(admin);
        s.staking.setSlasher(address(s.board), false);
        ContractSets.Upgrade memory u = _upgradeTo(s, "3.8.0");
        _queued(u);
        skip(48 hours);
        _miswired(address(s.gate));
        sets.adopt(u);
        _seatGate(s);
        _miswired(address(s.staking));
        sets.adopt(u);
        vm.prank(admin);
        s.staking.setSlasher(address(s.board), true);
        assertEq(sets.adopt(u), 1);
    }

    function test_theGateMustHoldBothGuardianSeats() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        _queued(u);
        skip(48 hours);
        address[2] memory seats = [address(next.executor), address(next.board)];
        for (uint256 i; i < 2; ++i) {
            vm.mockCall(seats[i], abi.encodeWithSignature("guardian()"), abi.encode(stranger));
            _miswired(address(next.gate));
            sets.adopt(u);
            vm.clearMockedCalls();
        }
        assertEq(sets.adopt(u), 1);
    }

    function test_aBrainKeyTheDeployerChoseIsRefused() public {
        terms.brain = stranger;
        ContractSets.ContractSet memory s = _deploySet(terms);
        _seatGate(s);
        ContractSets.Upgrade memory u = _upgradeTo(s, "3.8.0");
        _queued(u);
        skip(48 hours);
        _miswired(address(s.log));
        sets.adopt(u);

        uint256 snapshot = vm.snapshotState();
        vm.prank(admin);
        s.log.setBrain(brain);
        assertEq(sets.adopt(u), 1, "the current brain may decide for the next set");

        vm.revertToState(snapshot);
        vm.mockCall(address(s.log), abi.encodeWithSignature("attestations()"), abi.encode(1));
        assertEq(sets.adopt(u), 1, "so may a key an allowed enclave attested");
    }

    function test_theAdminReturnsToAnAdoptedSet() public {
        ContractSets.Upgrade memory u = _upgradeTo(next, "3.8.0");
        _adopted(u);
        vm.prank(safe);
        vm.expectRevert(ContractSets.NotAdmin.selector);
        sets.restore(0);
        vm.startPrank(admin);
        vm.expectRevert(ContractSets.SameSet.selector);
        sets.restore(1);
        vm.expectRevert(ContractSets.UnknownSet.selector);
        sets.restore(2);
        skip(1 hours);
        sets.restore(0);
        vm.stopPrank();
        assertEq(address(sets.current().set.board), address(first.board));
        assertEq(sets.current().since, block.timestamp);
        assertEq(sets.count(), 2);

        // The decision that adopted the set the admin left cannot bring it back.
        vm.expectRevert(ContractSets.NotQueued.selector);
        sets.adopt(u);
        vm.expectRevert(ContractSets.DecisionUsed.selector);
        sets.queue(1, u);
        assertEq(_adopted(u), 2, "a new decision can");
    }

    function test_theFirstSetMustBeWiredAndGuarded() public {
        ContractSets.ContractSet memory s = _deploySet(terms);
        _miswired(address(s.gate));
        new ContractSets("3.7.0", s);
        _seatGate(s);
        s.bonds = first.bonds;
        _miswired(address(first.bonds));
        new ContractSets("3.7.0", s);
    }
}
