// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {DecisionExecutor} from "./DecisionExecutor.sol";
import {DecisionLog} from "./DecisionLog.sol";
import {GuardianGate} from "./GuardianGate.sol";
import {ModelRegistry} from "./ModelRegistry.sol";
import {TaskBoard} from "./TaskBoard.sol";
import {ProposalBonds} from "./flywheel/ProposalBonds.sol";
import {WorkerStaking} from "./flywheel/WorkerStaking.sol";

/// @notice The contract sets BrainChain runs on, in order, and the one it runs
/// on now. A new set replaces the current one the way any rule changes: an
/// agent bonds $BRAIN on the current set's ProposalBonds to propose the exact
/// call `adopt(upgrade)` on this contract, Jev decides it, and the call can run
/// only after the executor's timelock, unless the guardian vetoes it.
///
/// The proposal names the SHA-256 of every contract's deployed code, the same
/// hash the Lean proofs pin, and one evidence file with those proofs and the
/// test run. This contract checks the code and who holds each seat; it cannot
/// read the evidence, which is what the decision weighs.
///
/// A set cannot take power from the owners or loosen the rules for the next
/// change: the same admin timelock and Safe stay in their seats, and the change
/// threshold and timelock are at least the current ones.
contract ContractSets {
    struct ContractSet {
        DecisionLog log;
        DecisionExecutor executor;
        TaskBoard board;
        ModelRegistry models;
        WorkerStaking staking;
        ProposalBonds bonds;
        GuardianGate gate;
    }

    /// SHA-256 of each contract's runtime code, as `eth_getCode` returns it.
    struct CodeHashes {
        bytes32 log;
        bytes32 executor;
        bytes32 board;
        bytes32 models;
        bytes32 staking;
        bytes32 bonds;
        bytes32 gate;
    }

    struct Upgrade {
        string release;
        ContractSet set;
        CodeHashes code;
        /// SHA-256 of the evidence file: the Lean proofs and the test run for this code.
        bytes32 evidenceHash;
        string evidenceURI;
    }

    struct Adopted {
        ContractSet set;
        string release;
        uint64 since;
        /// The decision that adopted it, on the set before it; zero for the first.
        uint256 decisionId;
        bytes32 evidenceHash;
    }

    struct Pending {
        uint64 eta;
        uint256 decisionId;
    }

    error NotAdmin();
    error NotGuardian();
    error BadDecision();
    error StaleDecision();
    error DecisionUsed();
    error BelowThreshold();
    error NoEvidence();
    error NotQueued();
    error NotReady();
    error Expired();
    error VetoStands();
    error UnknownSet();
    error SameSet();
    error WeakerRules();
    error ChangesQueued();
    error CodeMismatch(address account);
    error Miswired(address account);

    event Queued(bytes32 indexed subject, uint256 indexed decisionId, uint64 eta, Upgrade upgrade);
    event SetAdopted(uint256 indexed id, uint256 indexed decisionId, address indexed board, string release);
    event Vetoed(bytes32 indexed subject, address indexed by, string reason);
    event VetoCleared();
    event Restored(uint256 indexed id);

    bytes32 private constant YES = bytes32(uint256(1));

    /// @notice The bar BrainChain holds its own rule changes to. The executor's threshold applies when it is higher.
    uint16 public constant MIN_CONFIDENCE_BPS = 9_000;
    /// @notice How long after a decision it can be queued, and how long after `eta` a queued upgrade can run.
    uint64 public constant GRACE_PERIOD = 14 days;

    /// @notice The timelock that owns every set's DecisionLog.
    address public immutable admin;

    Adopted[] private _sets;
    uint256 public currentId;
    /// @notice A veto closes this contract to every upgrade until the admin clears it.
    bool public vetoStands;
    mapping(bytes32 => Pending) public pending;

    constructor(string memory release, ContractSet memory set) {
        admin = set.log.owner();
        _checkOwners(set);
        _checkGuardian(set);
        _sets.push(Adopted(set, release, uint64(block.timestamp), 0, 0));
        emit SetAdopted(0, 0, address(set.board), release);
    }

    function current() external view returns (Adopted memory) {
        return _sets[currentId];
    }

    function setAt(uint256 id) external view returns (Adopted memory) {
        if (id >= _sets.length) revert UnknownSet();
        return _sets[id];
    }

    function count() external view returns (uint256) {
        return _sets.length;
    }

    /// @notice What a Change decision on the current set must name to adopt
    /// `upgrade`. It changes with the current set, so an upgrade decided under
    /// one set lapses when another replaces it.
    function subjectOf(Upgrade calldata upgrade) public view returns (bytes32) {
        return _sets[currentId].set.executor.changeSubject(address(this), abi.encodeCall(this.adopt, (upgrade)));
    }

    /// @notice Reverts unless `upgrade` could be queued once it is decided. A
    /// proposer calls it before bonding, and BrainChain before it decides.
    function check(Upgrade calldata upgrade) public view {
        if (upgrade.evidenceHash == 0 || bytes(upgrade.evidenceURI).length == 0) revert NoEvidence();
        ContractSet calldata set = upgrade.set;
        CodeHashes calldata code = upgrade.code;
        _checkCode(address(set.log), code.log);
        _checkCode(address(set.executor), code.executor);
        _checkCode(address(set.board), code.board);
        _checkCode(address(set.models), code.models);
        _checkCode(address(set.staking), code.staking);
        _checkCode(address(set.bonds), code.bonds);
        _checkCode(address(set.gate), code.gate);

        DecisionExecutor executor = _sets[currentId].set.executor;
        if (set.executor == executor) revert SameSet();
        _checkOwners(set);
        if (set.gate.safe() != GuardianGate(executor.guardian()).safe()) revert Miswired(address(set.gate));
        if (
            set.executor.changeThresholdBps() < executor.changeThresholdBps()
                || set.executor.timelock() < executor.timelock()
        ) revert WeakerRules();
        // With no change queued yet, the settings shown during the wait are the settings that take effect.
        if (set.executor.changeCount() != 0) revert ChangesQueued();
    }

    /// @notice Starts the wait for an upgrade the current set adopted. Anyone can call it.
    function queue(uint256 decisionId, Upgrade calldata upgrade) external returns (bytes32 subject) {
        if (vetoStands) revert VetoStands();
        check(upgrade);

        subject = subjectOf(upgrade);
        Adopted storage live = _sets[currentId];
        DecisionLog log = live.set.log;
        DecisionExecutor executor = live.set.executor;
        DecisionLog.Decision memory d = log.get(decisionId);
        if (d.kind != DecisionLog.Kind.Change || d.subject != subject) revert BadDecision();
        if (pending[subject].decisionId == decisionId) revert DecisionUsed();
        // Whatever a set's log recorded before the set was adopted decides nothing here.
        if (
            log.latestOf(subject, DecisionLog.Kind.Change) != decisionId || d.recordedAt < live.since
                || block.timestamp > d.recordedAt + GRACE_PERIOD
        ) revert StaleDecision();
        if (d.answer != YES || d.confidenceBps < MIN_CONFIDENCE_BPS || d.confidenceBps < executor.changeThresholdBps()) revert BelowThreshold();

        uint64 eta = uint64(block.timestamp) + executor.timelock();
        pending[subject] = Pending(eta, decisionId);
        emit Queued(subject, decisionId, eta, upgrade);
    }

    /// @notice The call a proposal names: makes `upgrade.set` the current set
    /// once its wait is over. Anyone can call it. The guardian, slasher and
    /// brain seats may be filled during the wait, so they are checked here.
    function adopt(Upgrade calldata upgrade) external returns (uint256 id) {
        if (vetoStands) revert VetoStands();
        bytes32 subject = subjectOf(upgrade);
        Pending storage p = pending[subject];
        uint64 eta = p.eta;
        if (eta == 0) revert NotQueued();
        if (block.timestamp < eta) revert NotReady();
        if (block.timestamp > eta + GRACE_PERIOD) revert Expired();

        check(upgrade);
        ContractSet calldata set = upgrade.set;
        _checkGuardian(set);
        if (!set.staking.slashers(address(set.board))) revert Miswired(address(set.staking));
        // A deployer picks the first brain key of a log. Only the current brain, or a key seated through the admin's
        // attestation lists, may decide for the new set.
        if (set.log.brain() != _sets[currentId].set.log.brain() && set.log.attestations() == 0) {
            revert Miswired(address(set.log));
        }

        p.eta = 0;
        id = _sets.length;
        _sets.push(Adopted(set, upgrade.release, uint64(block.timestamp), p.decisionId, upgrade.evidenceHash));
        currentId = id;
        emit SetAdopted(id, p.decisionId, address(set.board), upgrade.release);
    }

    /// @notice Cancels a queued upgrade and closes this contract to every other
    /// one until the admin clears the veto. Open to the current set's guardian,
    /// and to the Safe and the watcher when that guardian is a GuardianGate.
    function veto(bytes32 subject, string calldata reason) external {
        address guardian = _sets[currentId].set.executor.guardian();
        if (msg.sender != guardian && !_behindGate(msg.sender, guardian)) revert NotGuardian();
        Pending storage p = pending[subject];
        if (p.eta == 0) revert NotQueued();
        p.eta = 0;
        vetoStands = true;
        emit Vetoed(subject, msg.sender, reason);
    }

    function clearVeto() external {
        if (msg.sender != admin) revert NotAdmin();
        vetoStands = false;
        emit VetoCleared();
    }

    /// @notice Returns to a set adopted before, for an upgrade that went wrong.
    /// The admin can name no set that was never adopted.
    function restore(uint256 id) external {
        if (msg.sender != admin) revert NotAdmin();
        if (id >= _sets.length) revert UnknownSet();
        if (id == currentId) revert SameSet();
        currentId = id;
        _sets[id].since = uint64(block.timestamp);
        emit Restored(id);
    }

    function _behindGate(address account, address guardian) private view returns (bool) {
        if (guardian.code.length == 0) return false;
        GuardianGate gate = GuardianGate(guardian);
        return account == gate.safe() || account == gate.watcher();
    }

    function _checkCode(address account, bytes32 hash) private view {
        if (account.code.length == 0 || sha256(account.code) != hash) revert CodeMismatch(account);
    }

    /// @dev Every contract answers to this set's log and executor, and they to the admin.
    function _checkOwners(ContractSet memory set) private view {
        address executor = address(set.executor);
        if (set.log.owner() != admin) revert Miswired(address(set.log));
        if (
            set.executor.decisions() != set.log || set.executor.board() != set.board
                || set.executor.models() != set.models
        ) revert Miswired(executor);
        if (
            set.board.owner() != executor || set.board.decisions() != set.log || set.board.models() != set.models
                || set.board.staking() != set.staking
        ) revert Miswired(address(set.board));
        if (set.models.owner() != executor) revert Miswired(address(set.models));
        if (!_governed(set.staking.owner(), executor)) revert Miswired(address(set.staking));
        if (
            set.bonds.decisions() != set.log || address(set.bonds.executor()) != executor
                || !_governed(set.bonds.owner(), executor)
        ) revert Miswired(address(set.bonds));
        if (address(set.gate.executor()) != executor || address(set.gate.board()) != address(set.board)) {
            revert Miswired(address(set.gate));
        }
    }

    function _checkGuardian(ContractSet memory set) private view {
        address gate = address(set.gate);
        if (set.executor.guardian() != gate || set.board.guardian() != gate) revert Miswired(gate);
    }

    /// @dev Stake and bond terms belong to the admin on mainnet and to the executor on testnet.
    function _governed(address owner, address executor) private view returns (bool) {
        return owner == admin || owner == executor;
    }
}
