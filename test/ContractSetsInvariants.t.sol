// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {StdInvariant} from "forge-std/StdInvariant.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {ContractSets} from "../src/ContractSets.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {TestBRAIN} from "../src/testnet/TestBRAIN.sol";
import {ContractSetsBase} from "./ContractSetsBase.sol";
import {MockERC20} from "./MockERC20.sol";

/// The brain decides on six candidate sets, two of which must never be adopted (a shorter timelock, another admin).
/// Anyone queues and runs any of them with any decision, the guardian vetoes, the admin clears vetoes and goes back,
/// and time passes. Every success is held to the rules here, apart from the contract's own checks.
contract ContractSetsHandler is ContractSetsBase {
    uint256 internal constant CANDIDATES = 6;

    ContractSets public immutable sets;
    address public immutable admin;
    address public immutable watcher;

    ContractSets.Upgrade[CANDIDATES] internal _upgrades;
    mapping(bytes32 => uint256[]) internal _decisions;
    mapping(bytes32 => uint256) internal _readyAt;
    mapping(bytes32 => uint256) internal _queuedWith;
    mapping(address => uint256) internal _currentSince;

    uint256 public expectedId;
    uint256 public badQueue;
    uint256 public badAdopt;
    uint256 public badPower;
    uint256 public adoptions;

    constructor(ContractSets sets_, ContractSets.Upgrade[] memory upgrades, address watcher_) {
        sets = sets_;
        admin = sets_.admin();
        watcher = watcher_;
        for (uint256 i; i < CANDIDATES; ++i) {
            _upgrades[i] = upgrades[i];
        }
        _currentSince[address(sets_.current().set.log)] = block.timestamp;
    }

    function decide(uint256 which, bool yes, uint256 confidence) external {
        ContractSets.Upgrade memory u = _upgrades[which % CANDIDATES];
        bytes32 subject = sets.subjectOf(u);
        _decisions[subject].push(_decide(sets, u, yes ? YES : bytes32(0), uint16(bound(confidence, 8_500, 10_000))));
    }

    function queue(uint256 which, uint256 pick) external {
        ContractSets.Upgrade memory u = _upgrades[which % CANDIDATES];
        bytes32 subject = sets.subjectOf(u);
        uint256[] storage about = _decisions[subject];
        if (about.length == 0) return;
        uint256 decisionId = about[pick % about.length];
        ContractSets.ContractSet memory s = sets.current().set;
        DecisionLog.Decision memory d = s.log.get(decisionId);
        try sets.queue(decisionId, u) {
            if (
                d.answer != YES || d.confidenceBps < 9_000 || decisionId != about[about.length - 1]
                    || d.recordedAt < _currentSince[address(s.log)] || _queuedWith[subject] == decisionId
                    || sets.vetoStands() || which % CANDIDATES > 3
            ) badQueue++;
            _queuedWith[subject] = decisionId;
            _readyAt[subject] = block.timestamp + s.executor.timelock();
        } catch {}
    }

    function adopt(uint256 which) external {
        ContractSets.Upgrade memory u = _upgrades[which % CANDIDATES];
        bytes32 subject = sets.subjectOf(u);
        bool vetoed = sets.vetoStands();
        try sets.adopt(u) returns (uint256 id) {
            uint256 readyAt = _readyAt[subject];
            if (readyAt == 0 || block.timestamp < readyAt || block.timestamp > readyAt + 14 days || vetoed) badAdopt++;
            _readyAt[subject] = 0;
            expectedId = id;
            _currentSince[address(u.set.log)] = block.timestamp;
            adoptions++;
        } catch {}
    }

    function veto(uint256 which, bool asWatcher) external {
        bytes32 subject = sets.subjectOf(_upgrades[which % CANDIDATES]);
        vm.prank(asWatcher ? watcher : makeAddr("stranger"));
        try sets.veto(subject, "") {
            if (!asWatcher) badPower++;
            _readyAt[subject] = 0;
        } catch {}
    }

    function clearVeto(bool asAdmin) external {
        vm.prank(asAdmin ? admin : watcher);
        try sets.clearVeto() {
            if (!asAdmin) badPower++;
        } catch {}
    }

    function restore(uint256 id, uint256 seed) external {
        // One call in four comes from the admin, so adoptions build on each other more often than they are undone.
        bool asAdmin = seed % 4 == 0;
        vm.prank(asAdmin ? admin : watcher);
        id = id % (sets.count() + 1);
        try sets.restore(id) {
            if (!asAdmin) badPower++;
            expectedId = id;
            _currentSince[address(sets.current().set.log)] = block.timestamp;
        } catch {}
    }

    function wait(uint256 time) external {
        skip(bound(time, 1 hours, 3 days));
    }

    /// The whole path in one call, so runs reach sets adopted from adopted sets.
    function carry(uint256 which) external {
        ContractSets.Upgrade memory u = _upgrades[which % CANDIDATES];
        bytes32 subject = sets.subjectOf(u);
        _decisions[subject].push(_decide(sets, u, YES, 9_500));
        this.queue(which % CANDIDATES, _decisions[subject].length - 1);
        skip(48 hours);
        this.adopt(which % CANDIDATES);
    }
}

contract ContractSetsInvariantsTest is StdInvariant, ContractSetsBase {
    ContractSets internal sets;
    ContractSetsHandler internal handler;
    address internal admin = makeAddr("admin timelock");
    address internal safe = makeAddr("safe");

    function setUp() public {
        vm.warp(1_790_000_000);
        Terms memory terms = Terms(
            admin,
            makeAddr("brain"),
            safe,
            makeAddr("watcher"),
            IERC20(address(new MockERC20())),
            IERC20(address(new TestBRAIN(address(this), 1_000_000e18))),
            6_000,
            48 hours
        );
        ContractSets.ContractSet memory first = _deploySet(terms);
        _seatGate(first);
        sets = new ContractSets("3.7.0", first);

        ContractSets.Upgrade[] memory upgrades = new ContractSets.Upgrade[](6);
        for (uint256 i; i < 6; ++i) {
            if (i == 4) terms.timelock = 24 hours;
            if (i == 5) (terms.timelock, terms.admin) = (48 hours, makeAddr("another admin"));
            ContractSets.ContractSet memory s = _deploySet(terms);
            _seatGate(s);
            upgrades[i] = _upgradeTo(s, string.concat("3.8.", vm.toString(i)));
        }
        handler = new ContractSetsHandler(sets, upgrades, makeAddr("watcher"));
        targetContract(address(handler));
    }

    function invariant_onlyTheLatestConfidentYesIsQueued() public view {
        assertEq(handler.badQueue(), 0);
    }

    function invariant_everySetWaitsInPublicUnvetoed() public view {
        assertEq(handler.badAdopt(), 0);
    }

    function invariant_onlyTheGuardianVetoesAndOnlyTheAdminClearsOrRestores() public view {
        assertEq(handler.badPower(), 0);
        assertEq(sets.currentId(), handler.expectedId(), "nothing else moves the current set");
        assertEq(sets.count(), handler.adoptions() + 1);
    }

    function invariant_theOwnersAndTheRulesCarryOver() public view {
        ContractSets.ContractSet memory s = sets.current().set;
        assertEq(s.log.owner(), admin);
        assertEq(s.gate.safe(), safe);
        assertEq(s.executor.guardian(), address(s.gate));
        assertGe(s.executor.timelock(), 48 hours);
        assertGe(s.executor.changeThresholdBps(), 6_000);
    }
}
