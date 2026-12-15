// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";
import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";

import {DecisionLog} from "../DecisionLog.sol";
import {TaskBoard} from "../TaskBoard.sol";

interface IDecisionExecutor {
    function changeThresholdBps() external view returns (uint16);
    function changeSubject(address target, bytes calldata data) external view returns (bytes32);
}

/// @notice Anyone can propose a chain change by bonding $BRAIN. When Jev
/// decides, the bond is returned if the change was adopted above the change
/// threshold and burned otherwise. A proposal is settled on Jev's latest
/// decision about the call recorded inside its window, whatever is decided
/// about the call after it, and each decision settles one proposal. A proposal
/// Jev never decides on in time is returned after the window. One call has at
/// most one open proposal, so a decision inside the window is that proposal's.
/// Allow-listing a worker is that worker's own application: nobody else can
/// propose it, so nobody else can hold its slot. Anyone can propose a revocation.
contract ProposalBonds is ReentrancyGuard {
    using SafeERC20 for IERC20;

    enum State {
        None,
        Open,
        Returned,
        Burned
    }

    struct Proposal {
        address proposer;
        uint128 bond;
        uint64 createdAt;
        State state;
        bytes32 subject;
        /// The decision window and the adoption bar in force when the call was proposed; later admin changes do not move them.
        uint64 deadline;
        uint16 thresholdBps;
        /// The log's decision count when the call was proposed: only a later decision can decide it.
        uint64 proposedAfter;
    }

    error NotOwner();
    error ZeroAddress();
    error BadState();
    error BadDecision();
    error StaleDecision();
    error DecisionUsed();
    error TooEarly();
    error Decided();
    error BadConfig();
    error AlreadyProposed(uint256 id);
    error NotOwnApplication();
    error NotExactCall();
    error TransferMismatch();

    event Proposed(
        uint256 indexed id, address indexed proposer, address indexed target, bytes data, uint128 bond, string uri
    );
    event Settled(uint256 indexed id, uint256 indexed decisionId, bool adopted);
    event Expired(uint256 indexed id);
    event ConfigSet(uint128 bond, uint64 decideWithin);

    address public constant BURN = 0x000000000000000000000000000000000000dEaD;
    bytes32 private constant YES = bytes32(uint256(1));

    IERC20 public immutable token;
    DecisionLog public immutable decisions;
    IDecisionExecutor public immutable executor;
    address public immutable owner;
    uint128 public bond;
    uint64 public decideWithin;

    uint256 public count;
    mapping(uint256 => Proposal) private _proposals;
    mapping(uint256 => bool) public decisionUsed;
    /// @notice The open proposal for each subject, or zero.
    mapping(bytes32 => uint256) public openProposal;

    constructor(
        IERC20 token_,
        DecisionLog decisions_,
        IDecisionExecutor executor_,
        address owner_,
        uint128 bond_,
        uint64 decideWithin_
    ) {
        if (
            address(token_) == address(0) || address(decisions_) == address(0) || address(executor_) == address(0)
                || owner_ == address(0)
        ) {
            revert ZeroAddress();
        }
        token = token_;
        decisions = decisions_;
        executor = executor_;
        owner = owner_;
        _setConfig(bond_, decideWithin_);
    }

    /// @notice Proposes the exact call `target.data` and bonds the current bond, which must arrive in full: every
    /// settlement pays out the bond recorded, so a bond that arrived short would be paid from other proposers' bonds.
    function propose(address target, bytes calldata data, string calldata uri)
        external
        nonReentrant
        returns (uint256 id)
    {
        if (target == address(0)) revert ZeroAddress();
        if (data.length >= 4 && bytes4(data[:4]) == TaskBoard.setWorkerAllowed.selector) _checkAllowListing(data);
        bytes32 subject = executor.changeSubject(target, data);
        if (openProposal[subject] != 0) revert AlreadyProposed(openProposal[subject]);
        id = ++count;
        openProposal[subject] = id;
        uint128 amount = bond;
        _proposals[id] = Proposal(
            msg.sender,
            amount,
            uint64(block.timestamp),
            State.Open,
            subject,
            uint64(block.timestamp) + decideWithin,
            executor.changeThresholdBps(),
            uint64(decisions.count())
        );
        uint256 before = token.balanceOf(address(this));
        token.safeTransferFrom(msg.sender, address(this), amount);
        if (token.balanceOf(address(this)) - before != amount) revert TransferMismatch();
        emit Proposed(id, msg.sender, target, data, amount, uri);
    }

    /// @notice Settles a proposal on Jev's latest change decision about its call
    /// recorded inside its window. Anyone can call it.
    function settle(uint256 id, uint256 decisionId) external nonReentrant {
        Proposal storage p = _proposals[id];
        if (p.state != State.Open) revert BadState();
        if (decisionUsed[decisionId]) revert DecisionUsed();
        DecisionLog.Decision memory d = decisions.get(decisionId);
        if (
            d.kind != DecisionLog.Kind.Change || d.subject != p.subject || decisionId <= p.proposedAfter
                || d.recordedAt > p.deadline
        ) revert BadDecision();
        if (_decisionOf(p) != decisionId) revert StaleDecision();
        decisionUsed[decisionId] = true;

        bool adopted = d.answer == YES && d.confidenceBps >= p.thresholdBps;
        p.state = adopted ? State.Returned : State.Burned;
        delete openProposal[p.subject];
        token.safeTransfer(adopted ? p.proposer : BURN, p.bond);
        emit Settled(id, decisionId, adopted);
    }

    /// @notice Returns the bond of a proposal Jev did not decide on in time. A
    /// proposal with a decision recorded inside its window is settled on that
    /// decision instead, so a "keep" cannot be dodged by expiring first, nor by
    /// a later decision about the same call.
    function expire(uint256 id) external nonReentrant {
        Proposal storage p = _proposals[id];
        if (p.state != State.Open) revert BadState();
        if (block.timestamp <= p.deadline) revert TooEarly();
        if (_decisionOf(p) != 0) revert Decided();
        p.state = State.Returned;
        delete openProposal[p.subject];
        token.safeTransfer(p.proposer, p.bond);
        emit Expired(id);
    }

    function get(uint256 id) external view returns (Proposal memory) {
        return _proposals[id];
    }

    function setConfig(uint128 bond_, uint64 decideWithin_) external {
        if (msg.sender != owner) revert NotOwner();
        _setConfig(bond_, decideWithin_);
    }

    /// @dev The proposal's decision: the latest about its call recorded inside its window, or zero. Decisions
    /// about the call recorded after the deadline are stepped back over, so none of them can displace it.
    function _decisionOf(Proposal storage p) private view returns (uint256 id) {
        id = decisions.latestOf(p.subject, DecisionLog.Kind.Change);
        while (id > p.proposedAfter && decisions.get(id).recordedAt > p.deadline) id = decisions.previousOf(id);
        return id > p.proposedAfter ? id : 0;
    }

    /// @dev Jev decides an allow-list call only in its exact encoding: setWorkerAllowed(proposer, true), the
    /// worker's own application, or setWorkerAllowed(account, false) from anyone. Every other form is refused, so
    /// trailing bytes or bits above the address cannot carry an allow for someone else. The selector is matched on
    /// any target: the board is the only one of the executor's targets that has it, and the check does not wait
    /// for the executor to be bound to its board.
    function _checkAllowListing(bytes calldata data) private view {
        if (data.length != 68) revert NotExactCall();
        uint256 account = uint256(bytes32(data[4:36]));
        uint256 allowed = uint256(bytes32(data[36:68]));
        if (account >> 160 != 0 || allowed > 1) revert NotExactCall();
        if (allowed == 1 && address(uint160(account)) != msg.sender) revert NotOwnApplication();
    }

    function _setConfig(uint128 bond_, uint64 decideWithin_) private {
        if (bond_ == 0 || decideWithin_ == 0) revert BadConfig();
        bond = bond_;
        decideWithin = decideWithin_;
        emit ConfigSet(bond_, decideWithin_);
    }
}
