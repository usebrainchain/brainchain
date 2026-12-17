// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {ECDSA} from "@openzeppelin/contracts/utils/cryptography/ECDSA.sol";
import {EIP712} from "@openzeppelin/contracts/utils/cryptography/EIP712.sol";

import {IAuthCaptureEscrow} from "./JudgedCapture.sol";

/// @notice The x402 auth-capture operator (`operatorType: "custom"`) for
/// staged work BrainChain judges: one payment, held in full, paid out stage by
/// stage. Each stage is its own task on BrainChain, with its own amount and
/// its own windows. A stage's amount goes to the payee on the final decision
/// about that stage, signed by the brain key, that accepts it at or above the
/// payer's bar, once that stage's windows have closed. A final decision that
/// does not settles the stage with nothing paid. Once every stage is settled,
/// what is still held goes back to the payer in the same call. Whatever is
/// held at the capture deadline the payer can reclaim through the escrow,
/// which this contract cannot block.
///
/// The payer's terms are a plan: the bar, and each stage's task, amount and
/// the time its windows close. Anyone registers a plan by its contents, and
/// the payment's salt is the plan's hash, so the payer's own signature fixes
/// it. `authorize` refuses a payment whose plan is not registered, does not
/// add up to the amount held, or leaves a stage no time to be captured.
///
/// Brain keys, the cap and ownership work as in JudgedCapture: each payment is
/// decided by the key in force when it was authorized, the owner names a key
/// for later payments with `DELAY` of notice, and can revoke any key at once.
contract StagedCapture is EIP712 {
    struct Stage {
        /// The task this stage's work is graded under, as the seller named it.
        bytes24 task;
        /// When this stage's dispute and appeal windows close; it captures no earlier.
        uint48 windowsClose;
        /// What an accepted stage pays, fee included.
        uint120 amount;
    }

    struct Plan {
        /// The lowest confidence, in basis points, at which an acceptance captures.
        uint16 barBps;
        Stage[] stages;
    }

    /// @notice What the brain key signs about one stage of one payment.
    struct Decision {
        bytes24 task;
        /// `escrow.getHash(paymentInfo)`.
        bytes32 paymentInfoHash;
        /// The stage's index in the plan.
        uint8 stage;
        bool accepted;
        /// Signed once per stage, after the stage's last appeal window on
        /// BrainChain has closed. Nothing else can capture or refuse it.
        bool isFinal;
        uint16 confidenceBps;
        /// The decision's id in the BrainChain DecisionLog at `decisionLog`.
        uint256 decisionId;
        address decisionLog;
    }

    enum Setting {
        Brain,
        Cap
    }

    struct Change {
        uint256 value;
        uint64 readyAt;
    }

    error NotOwner();
    error NotPendingOwner();
    error ZeroAddress();
    error WrongOperator();
    error WrongToken();
    error PartialHold();
    error OverCap();
    error NoFeeReceiver();
    error NoBrain();
    error NoPlan();
    error BadStages();
    error NoTask();
    error NoAmount();
    error BadBar();
    error WrongTotal();
    error DeadlineTooSoon();
    error NoCharge();
    error NotFinal();
    error BadConfidence();
    error NoStage();
    error WrongTask();
    error WrongPayment();
    error NotBrain();
    error StageSettled();
    error NotAccepted();
    error Accepted();
    error WindowsOpen();
    error NothingQueued();
    error TooEarly();

    event PlanRegistered(uint256 indexed salt, uint16 barBps, Stage[] stages);
    event Captured(
        bytes32 indexed paymentInfoHash,
        bytes24 indexed task,
        uint256 indexed decisionId,
        uint8 stage,
        address decisionLog,
        uint256 amount,
        uint256 fee
    );
    event Refused(
        bytes32 indexed paymentInfoHash,
        bytes24 indexed task,
        uint256 indexed decisionId,
        uint8 stage,
        address decisionLog,
        uint256 amount
    );
    event Voided(bytes32 indexed paymentInfoHash, uint256 amount);
    event ChangeQueued(Setting indexed setting, uint256 value, uint64 readyAt);
    event ChangeCancelled(Setting indexed setting);
    event BrainSet(address indexed brain);
    event BrainRevoked(address indexed brain);
    event CapSet(uint256 cap);
    event OwnershipTransferStarted(address indexed owner, address indexed pendingOwner);
    event OwnerSet(address indexed owner);

    bytes32 public constant DECISION_TYPEHASH = keccak256(
        "Decision(bytes24 task,bytes32 paymentInfoHash,uint8 stage,bool accepted,bool isFinal,uint16 confidenceBps,uint256 decisionId,address decisionLog)"
    );
    /// @notice Notice the owner gives before a new brain key or cap takes effect.
    uint256 public constant DELAY = 2 days;
    /// @notice The least time a payment leaves between any stage's
    /// `windowsClose` and its capture deadline, as in JudgedCapture.
    uint256 public constant CAPTURE_MARGIN = 1 days;
    /// @notice The most stages a plan may have.
    uint256 public constant MAX_STAGES = 16;

    IAuthCaptureEscrow public immutable escrow;
    /// @notice The only token accepted; `cap` is in its units.
    address public immutable token;

    address public owner;
    address public pendingOwner;
    /// @notice The key that decides payments authorized from now on. Zero after it is revoked.
    address public brain;
    /// @notice The largest payment `authorize` accepts, all stages together.
    uint256 public cap;
    mapping(Setting => Change) public pending;
    /// @notice The key that decides each payment, fixed when it was authorized.
    mapping(bytes32 paymentInfoHash => address) public brainOf;
    mapping(address => bool) public revoked;
    /// @notice Bit `i` is set once stage `i` of the payment is settled.
    mapping(bytes32 paymentInfoHash => uint256) public settled;
    mapping(uint256 salt => Plan) private _plans;

    constructor(IAuthCaptureEscrow escrow_, address token_, address owner_, address brain_, uint256 cap_)
        EIP712("StagedCapture", "1")
    {
        if (address(escrow_) == address(0) || token_ == address(0) || owner_ == address(0) || brain_ == address(0)) {
            revert ZeroAddress();
        }
        escrow = escrow_;
        token = token_;
        owner = owner_;
        cap = cap_;
        emit OwnerSet(owner_);
        emit CapSet(cap_);
        _nameBrain(brain_);
    }

    /// @notice Stores a plan under its salt, the hash a payer signs. Anyone may
    /// register one, typically the seller when it quotes the job; registering
    /// a plan already stored changes nothing.
    function register(uint16 barBps, Stage[] calldata stages) external returns (uint256 salt) {
        salt = saltOf(barBps, stages);
        Plan storage plan = _plans[salt];
        if (plan.stages.length != 0) return salt;
        if (stages.length == 0 || stages.length > MAX_STAGES) revert BadStages();
        if (barBps > 10_000) revert BadBar();
        for (uint256 i; i < stages.length; ++i) {
            if (stages[i].task == 0) revert NoTask();
            if (stages[i].amount == 0) revert NoAmount();
            plan.stages.push(stages[i]);
        }
        plan.barBps = barBps;
        emit PlanRegistered(salt, barBps, stages);
    }

    /// @notice Collects the payer's signed authorization into the escrow, in
    /// full, and binds the payment to the current brain key. Anyone may submit
    /// it. This is the collect call an x402 facilitator relays.
    function authorize(
        IAuthCaptureEscrow.PaymentInfo calldata paymentInfo,
        uint256 amount,
        address tokenCollector,
        bytes calldata collectorData
    ) external {
        check(paymentInfo, amount);
        brainOf[escrow.getHash(paymentInfo)] = brain;
        escrow.authorize(paymentInfo, amount, tokenCollector, collectorData);
    }

    /// @notice A judged payment is held until it is decided, so there is no
    /// charge. The scheme has `custom` operators expose the selector; this one
    /// refuses it.
    function charge(IAuthCaptureEscrow.PaymentInfo calldata, uint256, address, bytes calldata, uint256, address)
        external
        pure
    {
        revert NoCharge();
    }

    /// @notice Pays one stage's amount to the payee, less the fee at the
    /// payer's floor (`minFeeBps`) to the payer's `feeReceiver`. Needs a final
    /// acceptance of that stage at or above the bar, after the stage's windows
    /// close and before the capture deadline. Anyone may submit it.
    function capture(
        IAuthCaptureEscrow.PaymentInfo calldata paymentInfo,
        Decision calldata decision,
        bytes calldata signature
    ) external {
        (bytes32 hash, Stage memory stage, bool clears) = _settle(paymentInfo, decision, signature);
        if (!clears) revert NotAccepted();
        if (block.timestamp < stage.windowsClose) revert WindowsOpen();

        uint256 fee = uint256(stage.amount) * paymentInfo.minFeeBps / 10_000;
        escrow.capture(paymentInfo, stage.amount, fee, paymentInfo.feeReceiver);
        emit Captured(hash, stage.task, decision.decisionId, decision.stage, decision.decisionLog, stage.amount, fee);
        _returnRest(paymentInfo, hash);
    }

    /// @notice Settles one stage with nothing paid, on a final decision that
    /// does not clear the bar: a refusal, or an acceptance below it. No wait.
    /// The stage's amount stays held until every stage is settled, then goes
    /// back to the payer with the rest. Anyone may submit it.
    function refuse(
        IAuthCaptureEscrow.PaymentInfo calldata paymentInfo,
        Decision calldata decision,
        bytes calldata signature
    ) external {
        (bytes32 hash, Stage memory stage, bool clears) = _settle(paymentInfo, decision, signature);
        if (clears) revert Accepted();

        emit Refused(hash, stage.task, decision.decisionId, decision.stage, decision.decisionLog, stage.amount);
        _returnRest(paymentInfo, hash);
    }

    /// @notice Reverts unless `authorize` would accept this payment: the rules
    /// here, before the escrow's own. A seller calls it before settling, with
    /// the payment the payer signed and the amount it will submit.
    function check(IAuthCaptureEscrow.PaymentInfo calldata paymentInfo, uint256 amount)
        public
        view
        returns (uint16 barBps, Stage[] memory stages)
    {
        if (paymentInfo.operator != address(this)) revert WrongOperator();
        if (paymentInfo.token != token) revert WrongToken();
        // A smaller hold would spend the payer's single-use authorization on less than it signed for.
        if (amount != paymentInfo.maxAmount) revert PartialHold();
        if (amount > cap) revert OverCap();
        // Capture always takes the payer's fee floor, which needs somewhere to go.
        if (paymentInfo.minFeeBps != 0 && paymentInfo.feeReceiver == address(0)) revert NoFeeReceiver();
        if (brain == address(0) || revoked[brain]) revert NoBrain();

        (barBps, stages) = planOf(paymentInfo.salt);
        if (stages.length == 0) revert NoPlan();
        uint256 total;
        for (uint256 i; i < stages.length; ++i) {
            total += stages[i].amount;
            if (uint256(stages[i].windowsClose) + CAPTURE_MARGIN > paymentInfo.authorizationExpiry) {
                revert DeadlineTooSoon();
            }
        }
        // Every stage's amount must be held for it, and nothing beyond them.
        if (total != amount) revert WrongTotal();
    }

    /// @notice The salt a payer signs for a plan.
    function saltOf(uint16 barBps, Stage[] memory stages) public pure returns (uint256) {
        return uint256(keccak256(abi.encode(barBps, stages)));
    }

    /// @notice The plan registered under `salt`; no stages if there is none.
    function planOf(uint256 salt) public view returns (uint16 barBps, Stage[] memory stages) {
        Plan storage plan = _plans[salt];
        return (plan.barBps, plan.stages);
    }

    /// @notice The EIP-712 digest the brain key signs for `decision`.
    function digestOf(Decision calldata decision) public view returns (bytes32) {
        return _hashTypedDataV4(keccak256(abi.encode(DECISION_TYPEHASH, decision)));
    }

    function queueBrain(address next) external {
        if (next == address(0)) revert ZeroAddress();
        _queue(Setting.Brain, uint160(next));
    }

    function queueCap(uint256 next) external {
        _queue(Setting.Cap, next);
    }

    function cancel(Setting setting) external {
        if (msg.sender != owner) revert NotOwner();
        if (pending[setting].readyAt == 0) revert NothingQueued();
        delete pending[setting];
        emit ChangeCancelled(setting);
    }

    /// @notice Applies a queued change once its notice has run. Anyone may call
    /// it. A new key decides only payments authorized after it.
    function execute(Setting setting) external {
        Change memory change = pending[setting];
        if (change.readyAt == 0) revert NothingQueued();
        if (block.timestamp < change.readyAt) revert TooEarly();
        delete pending[setting];
        if (setting == Setting.Brain) {
            _nameBrain(address(uint160(change.value)));
        } else {
            cap = change.value;
            emit CapSet(change.value);
        }
    }

    /// @notice Stops a key at once, for good: the stages of payments bound to
    /// it can no longer be captured or refused, and their payers reclaim what
    /// is held at the deadline. Revoking the current key also stops new
    /// payments until a key is named.
    function revokeBrain(address key) external {
        if (msg.sender != owner) revert NotOwner();
        revoked[key] = true;
        emit BrainRevoked(key);
        if (key == brain) {
            brain = address(0);
            emit BrainSet(address(0));
        }
    }

    function transferOwnership(address pendingOwner_) external {
        if (msg.sender != owner) revert NotOwner();
        if (pendingOwner_ == address(0)) revert ZeroAddress();
        pendingOwner = pendingOwner_;
        emit OwnershipTransferStarted(owner, pendingOwner_);
    }

    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert NotPendingOwner();
        owner = msg.sender;
        pendingOwner = address(0);
        emit OwnerSet(msg.sender);
    }

    /// @dev Ties a final decision to one unsettled stage of this payment and
    /// to the key bound to it, and marks the stage settled.
    function _settle(
        IAuthCaptureEscrow.PaymentInfo calldata paymentInfo,
        Decision calldata decision,
        bytes calldata signature
    ) private returns (bytes32 hash, Stage memory stage, bool clears) {
        if (!decision.isFinal) revert NotFinal();
        if (decision.confidenceBps > 10_000) revert BadConfidence();
        Plan storage plan = _plans[paymentInfo.salt];
        if (decision.stage >= plan.stages.length) revert NoStage();
        stage = plan.stages[decision.stage];
        if (decision.task != stage.task) revert WrongTask();
        hash = escrow.getHash(paymentInfo);
        if (decision.paymentInfoHash != hash) revert WrongPayment();
        address signer = ECDSA.recover(digestOf(decision), signature);
        if (signer != brainOf[hash] || revoked[signer]) revert NotBrain();

        uint256 bit = uint256(1) << decision.stage;
        if (settled[hash] & bit != 0) revert StageSettled();
        settled[hash] |= bit;
        clears = decision.accepted && decision.confidenceBps >= plan.barBps;
    }

    /// @dev Once every stage is settled, voids what is still held: the
    /// amounts of the stages that were refused.
    function _returnRest(IAuthCaptureEscrow.PaymentInfo calldata paymentInfo, bytes32 hash) private {
        if (settled[hash] != (uint256(1) << _plans[paymentInfo.salt].stages.length) - 1) return;
        (, uint120 held,) = escrow.paymentState(hash);
        // Nothing is left after a reclaim, or when every stage was captured.
        if (held == 0) return;
        escrow.void(paymentInfo);
        emit Voided(hash, held);
    }

    function _queue(Setting setting, uint256 value) private {
        if (msg.sender != owner) revert NotOwner();
        uint64 readyAt = uint64(block.timestamp + DELAY);
        pending[setting] = Change(value, readyAt);
        emit ChangeQueued(setting, value, readyAt);
    }

    function _nameBrain(address brain_) private {
        brain = brain_;
        emit BrainSet(brain_);
    }
}
