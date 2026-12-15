// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {StdInvariant} from "forge-std/StdInvariant.sol";
import {Test} from "forge-std/Test.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {MockERC20} from "./MockERC20.sol";

/// The brain key is the attacker's: it hires anyone, grades and rules as it likes, and signs with a key of its own.
/// The checker is honest: it signs a pass only for a delivered file that proves the task's statement (GOOD). Plain
/// and rule-graded tasks, appeals, and a rotation of the checker's key run side by side.
contract OpenProofsHandler is Test {
    bytes32 constant YES = bytes32(uint256(1));
    bytes32 constant STATEMENT = keccak256('{"commit":"9097e2f9","decl":"Erdos1.erdos_1","kind":"proof"}');
    bytes32 constant GOOD = keccak256("a file the kernel accepts");
    bytes32 constant JUNK = keccak256("a file it does not");
    uint256 constant ATTACKER_KEY = 0xA77AC4;

    TaskBoard public board;
    DecisionLog public decisionLog;
    MockERC20 public usdg;
    address public brain;
    address public houseAccount;
    address public poster = makeAddr("poster");
    address public attacker = vm.addr(ATTACKER_KEY);
    bytes32[5] public models;
    uint256[2] internal checkerKeys = [uint256(0xC4ECC), uint256(0xC4ECD)];
    uint256 public signerIndex;
    uint256[] public ids;

    /// A pass an honest checker key signed, by task, worker and result.
    mapping(uint256 => mapping(address => mapping(bytes32 => bool))) public checkerPassed;
    uint256 public forgedProofs;

    constructor(TaskBoard board_, DecisionLog log_, MockERC20 usdg_, address brain_, bytes32[5] memory models_) {
        board = board_;
        decisionLog = log_;
        usdg = usdg_;
        brain = brain_;
        models = models_;
        houseAccount = ModelRegistry(address(board_.models())).get(models_[0]).account;
        for (uint256 i; i < 5; i++) {
            address account = accountOf(models_[i]);
            usdg_.mint(account, type(uint96).max);
            vm.prank(account);
            usdg_.approve(address(board_), type(uint256).max);
        }
        usdg_.mint(poster, type(uint96).max);
        vm.prank(poster);
        usdg_.approve(address(board_), type(uint256).max);
    }

    function idsLength() external view returns (uint256) {
        return ids.length;
    }

    function checker() public view returns (address) {
        return vm.addr(checkerKeys[signerIndex]);
    }

    function accountOf(bytes32 model) public view returns (address) {
        if (model == bytes32(0)) return address(0);
        if (uint256(model) >> 160 == 0) return address(uint160(uint256(model)));
        return houseAccount;
    }

    function _id(uint256 seed) internal view returns (uint256) {
        uint256 n = ids.length < 4 ? ids.length : 4;
        return ids[ids.length - 1 - (seed % n)];
    }

    function _decide(DecisionLog.Kind kind, uint256 id, bytes32 answer, uint16 bps) internal returns (uint256) {
        bytes32 subject = board.subjectOf(id);
        vm.prank(brain);
        return decisionLog.record(kind, subject, 0, answer, uint16(bound(bps, 0, 10_000)), 0, "");
    }

    function _sign(uint256 key, uint256 id, address worker, bytes32 result, bool accepted)
        internal
        view
        returns (bytes memory)
    {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, board.verdictDigest(id, worker, result, STATEMENT, accepted));
        return abi.encodePacked(r, s, v);
    }

    function post(uint128 bounty, bool ruleGraded) external {
        bounty = uint128(bound(bounty, 1e6, 1e12));
        uint64 deadline = uint64(block.timestamp + 1 days);
        vm.prank(poster);
        if (ruleGraded) ids.push(board.postRuleGraded(bounty, deadline, keccak256("brief"), STATEMENT, ""));
        else ids.push(board.post(bounty, deadline, keccak256("brief"), ""));
    }

    function hire(uint256 seed, uint256 model, uint16 bps) external {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        uint256 d = _decide(DecisionLog.Kind.Hire, id, models[model % 5], bps);
        vm.prank(brain);
        try board.hire(id, d) {} catch {}
    }

    /// Every worker but the attacker's account may deliver a proof; the attacker's account has none.
    function submit(uint256 seed, bool good) public {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        address account = accountOf(board.get(id).model);
        if (account == address(0)) return;
        vm.prank(account);
        try board.submit(id, good && account != attacker ? GOOD : JUNK, "") {} catch {}
    }

    /// The honest checker answers for the delivered file: a pass only for a proof.
    function checkerProves(uint256 seed) external {
        if (ids.length == 0) return;
        _checkerProves(_id(seed));
    }

    function _checkerProves(uint256 id) internal {
        TaskBoard.Task memory t = board.get(id);
        if (t.resultHash != GOOD || t.statementHash == bytes32(0)) return;
        address worker = accountOf(t.model);
        checkerPassed[id][worker][GOOD] = true;
        try board.proveVerdict(id, _sign(checkerKeys[signerIndex], id, worker, GOOD, true)) {} catch {}
    }

    /// Every pass the attacker can make: its own key, a checker's fail, or a checker's pass for another task or worker.
    function forge(uint256 seed, uint8 how) external {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        TaskBoard.Task memory t = board.get(id);
        address worker = accountOf(t.model);
        uint256 key = checkerKeys[signerIndex];
        bytes memory signature;
        how %= 4;
        if (how == 0) signature = _sign(ATTACKER_KEY, id, worker, t.resultHash, true);
        else if (how == 1) signature = _sign(key, id, worker, t.resultHash, false);
        else if (how == 2) signature = _sign(key, id + 1, worker, t.resultHash, true);
        else signature = _sign(key, id, worker == attacker ? poster : attacker, t.resultHash, true);
        try board.proveVerdict(id, signature) {
            forgedProofs++;
        } catch {}
    }

    /// A rule-graded task runs to its grade in one go, posted, hired, delivered and graded as the brain likes, and
    /// settles on the grade when `settle` is set.
    function deliver(uint128 bounty, uint256 model, bool good, bool yes, uint16 bps, uint8 verdict, bool settle)
        external
    {
        bounty = uint128(bound(bounty, 1e6, 1e12));
        vm.prank(poster);
        uint256 id = board.postRuleGraded(bounty, uint64(block.timestamp + 1 days), keccak256("brief"), STATEMENT, "");
        ids.push(id);
        uint256 d = _decide(DecisionLog.Kind.Hire, id, models[model % 5], 10_000);
        vm.prank(brain);
        board.hire(id, d);
        submit(0, good);
        grade(0, yes, uint16(bound(bps, 5_000, 10_000)), verdict);
        if (!settle) return;
        vm.warp(block.timestamp + 6 hours + 1);
        try board.finalize(id) {} catch {}
    }

    function grade(uint256 seed, bool yes, uint16 bps, uint8 verdict) public {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        uint256 d = _decide(DecisionLog.Kind.Grade, id, yes ? YES : bytes32(0), bps);
        TaskBoard.Task memory t = board.get(id);
        address worker = accountOf(t.model);
        verdict %= 3;
        if (verdict == 0) {
            vm.prank(brain);
            try board.grade(id, d) {} catch {}
        } else if (verdict == 1) {
            bytes memory own = _sign(ATTACKER_KEY, id, worker, t.resultHash, true);
            vm.prank(brain);
            try board.gradeWithVerdict(id, d, own) {
                forgedProofs++;
            } catch {}
        } else if (t.resultHash == GOOD && t.statementHash != bytes32(0)) {
            checkerPassed[id][worker][GOOD] = true;
            bytes memory signature = _sign(checkerKeys[signerIndex], id, worker, GOOD, true);
            vm.prank(brain);
            try board.gradeWithVerdict(id, d, signature) {} catch {}
        }
    }

    /// The latest graded task contested to the end: the side the grade went against disputes, the worker may prove
    /// its pass, the brain rules, and the side the ruling went against appeals for a second ruling or lets it settle.
    function contest(bool prove, bool yes, uint16 bps, bool again, bool yes2, uint16 bps2) external {
        uint256 id;
        for (uint256 i = ids.length; i > 0 && id == 0; i--) {
            if (board.get(ids[i - 1]).status == TaskBoard.Status.Graded) id = ids[i - 1];
        }
        if (id == 0) return;
        TaskBoard.Task memory t = board.get(id);
        address worker = accountOf(t.model);
        vm.prank(t.accepted ? t.poster : worker);
        try board.dispute(id) {}
        catch {
            return;
        }
        if (prove) _checkerProves(id);
        uint256 d = _decide(DecisionLog.Kind.Ruling, id, yes ? YES : bytes32(0), bps);
        vm.prank(brain);
        try board.rule(id, d) {}
        catch {
            return;
        }
        if (board.get(id).status != TaskBoard.Status.Ruled) return;
        if (!again) {
            vm.warp(block.timestamp + 6 hours + 1);
            board.finalize(id);
            return;
        }
        vm.prank(board.appealOf(id).pays ? t.poster : worker);
        board.appeal(id);
        d = _decide(DecisionLog.Kind.Ruling, id, yes2 ? YES : bytes32(0), bps2);
        vm.prank(brain);
        try board.ruleAppeal(id, d) {} catch {}
    }

    function dispute(uint256 seed, bool byPoster) external {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        TaskBoard.Task memory t = board.get(id);
        vm.prank(byPoster ? t.poster : accountOf(t.model));
        try board.dispute(id) {} catch {}
    }

    function rule(uint256 seed, bool yes, uint16 bps) external {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        uint256 d = _decide(DecisionLog.Kind.Ruling, id, yes ? YES : bytes32(0), bps);
        vm.prank(brain);
        try board.rule(id, d) {} catch {}
    }

    function appeal(uint256 seed, bool byPoster) external {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        TaskBoard.Task memory t = board.get(id);
        vm.prank(byPoster ? t.poster : accountOf(t.model));
        try board.appeal(id) {} catch {}
    }

    function ruleAppeal(uint256 seed, bool yes, uint16 bps) external {
        if (ids.length == 0) return;
        uint256 id = _id(seed);
        uint256 d = _decide(DecisionLog.Kind.Ruling, id, yes ? YES : bytes32(0), bps);
        vm.prank(brain);
        try board.ruleAppeal(id, d) {} catch {}
    }

    function finalize(uint256 seed) external {
        if (ids.length == 0) return;
        try board.finalize(_id(seed)) {} catch {}
    }

    /// The admin moves the checker to its other key; passes proven under the old one stand.
    function rotate() external {
        signerIndex = 1 - signerIndex;
        vm.prank(decisionLog.owner());
        board.setVerdictSigner(checker());
    }

    function warp(uint32 seconds_) external {
        vm.warp(block.timestamp + bound(seconds_, 1, 12 hours));
    }
}

contract OpenProofsInvariants is StdInvariant, Test {
    OpenProofsHandler internal h;
    MockERC20 internal usdg;
    TaskBoard internal board;
    WorkerStaking internal staking;
    address internal staked = makeAddr("staked");
    address internal stakedOnly = makeAddr("staked-not-allowed");
    address internal solver = makeAddr("solver");

    function setUp() public {
        vm.warp(1_800_000_000);
        address brain = makeAddr("brain");
        address guardian = makeAddr("guardian");
        usdg = new MockERC20();
        MockERC20 brainToken = new MockERC20();
        DecisionLog decisionLog = new DecisionLog(address(this), brain);
        ModelRegistry registry = new ModelRegistry(address(this));
        registry.setModel(keccak256("claude"), makeAddr("house-account"), 1, true);
        DecisionExecutor executor =
            new DecisionExecutor(decisionLog, IERC20(address(usdg)), guardian, 6_000, 48 hours, 5, 2e6, 10e6);
        staking = new WorkerStaking(IERC20(address(brainToken)), address(this), 500e18, 3 days, 2_000);
        board = new TaskBoard(
            IERC20(address(usdg)),
            decisionLog,
            registry,
            staking,
            address(executor),
            guardian,
            TaskBoard.Config(1_500, 7_000, 7_000, 30 minutes, 3 days, 6 hours, 6 hours, 6 hours, 1e6)
        );
        staking.setSlasher(address(board), true);
        vm.startPrank(address(executor));
        board.setWorkerAllowed(staked, true);
        board.setAppealConfig(TaskBoard.AppealConfig({window: 6 hours, bondBps: 2_500}));
        board.setFee(300, makeAddr("fee-router"));
        vm.stopPrank();
        for (uint256 i; i < 2; i++) {
            address account = i == 0 ? staked : stakedOnly;
            brainToken.mint(account, 1e24);
            vm.startPrank(account);
            brainToken.approve(address(staking), type(uint256).max);
            staking.stake(1e24, 0);
            vm.stopPrank();
        }

        bytes32[5] memory models = [
            keccak256("claude"),
            staking.idOf(solver),
            staking.idOf(vm.addr(0xA77AC4)),
            staking.idOf(staked),
            staking.idOf(stakedOnly)
        ];
        h = new OpenProofsHandler(board, decisionLog, usdg, brain, models);
        board.setVerdictSigner(h.checker());
        targetContract(address(h));
    }

    function _settled(TaskBoard.Status s) internal pure returns (bool) {
        return s == TaskBoard.Status.Paid || s == TaskBoard.Status.Refunded;
    }

    /// No rule-graded task pays without the checker's pass for its worker and the exact result it delivered.
    function invariant_noPayoutOnARuleGradedTaskWithoutTheCheckersPass() public view {
        for (uint256 i; i < h.idsLength(); i++) {
            uint256 id = h.ids(i);
            TaskBoard.Task memory t = board.get(id);
            if (t.statementHash == bytes32(0) || t.status != TaskBoard.Status.Paid) continue;
            assertTrue(t.verified, "paid unproven");
            assertTrue(h.checkerPassed(id, h.accountOf(t.model), t.resultHash), "paid without the checker's pass");
        }
    }

    function invariant_aProvenPassIsTheCheckersOwn() public view {
        assertEq(h.forgedProofs(), 0);
        for (uint256 i; i < h.idsLength(); i++) {
            uint256 id = h.ids(i);
            TaskBoard.Task memory t = board.get(id);
            if (t.verified) assertTrue(h.checkerPassed(id, h.accountOf(t.model), t.resultHash));
            if (t.statementHash != bytes32(0) && t.accepted) assertTrue(t.verified, "accepted unproven");
        }
    }

    /// The attacker's account, hired by the attacker's brain key, never has a proof and is never paid.
    function invariant_theBrainKeyAloneNeverPaysItsOwnAccount() public view {
        bytes32 own = staking.idOf(h.attacker());
        for (uint256 i; i < h.idsLength(); i++) {
            TaskBoard.Task memory t = board.get(h.ids(i));
            if (t.model == own) assertTrue(t.status != TaskBoard.Status.Paid, "paid the brain's own account");
        }
    }

    function invariant_theBoardHoldsEveryOpenBountyAndBond() public view {
        uint256 owed;
        for (uint256 i; i < h.idsLength(); i++) {
            uint256 id = h.ids(i);
            TaskBoard.Task memory t = board.get(id);
            if (_settled(t.status)) continue;
            owed += t.bounty;
            if (t.status == TaskBoard.Status.Appealed) owed += board.appealOf(id).bond;
        }
        assertEq(usdg.balanceOf(address(board)), owed);
    }

    /// A stake is held only for an allow-listed staked worker, once per task in flight; open hires hold nothing.
    function invariant_onlyAllowListedStakedHiresAreHeld() public view {
        uint256 inFlight;
        for (uint256 i; i < h.idsLength(); i++) {
            TaskBoard.Task memory t = board.get(h.ids(i));
            if (t.held) {
                assertEq(t.model, staking.idOf(staked), "held for another worker");
                if (!_settled(t.status)) inFlight++;
            }
            bool accountShaped = uint256(t.model) >> 160 == 0 && t.model != bytes32(0);
            if (t.statementHash == bytes32(0) && accountShaped) {
                assertEq(t.model, staking.idOf(staked), "a plain task hired outside the allow-list");
            }
        }
        assertEq(staking.held(staked), inFlight);
        assertEq(staking.held(stakedOnly), 0);
        assertEq(staking.held(solver), 0);
        assertEq(staking.held(h.attacker()), 0);
    }

    /// Only a held stake is slashed.
    function invariant_anUnheldStakeIsNeverSlashed() public view {
        assertEq(staking.get(stakedOnly).staked, 1e24);
    }
}
