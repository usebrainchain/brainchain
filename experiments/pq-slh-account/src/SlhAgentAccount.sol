// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";
import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";

interface ISlhVerifier {
    function verifyDigest(bytes calldata key, bytes calldata signature, bytes32 payload) external view returns (bool);
}

interface IPQTaskBoard {
    function token() external view returns (IERC20);
    function post(uint128 bounty, uint64 deadline, bytes32 briefHash, string calldata briefURI)
        external
        returns (uint256 id);
}

/// @notice Local SLH-DSA-SHA2-192s agent account experiment.
/// Every authority change and every token outflow requires an SLH-DSA signature over one
/// canonical 32-byte intent digest. The root key and every session key use the same suite;
/// any other suite identifier is rejected before the verifier is called. There is no
/// classical signature path, no msg.sender authority, no upgrade and no delegatecall.
contract SlhAgentAccount is ReentrancyGuard {
    using SafeERC20 for IERC20;

    /// Root-signed session policy.
    struct Grant {
        bytes32 suite;
        bytes32 keyHash;
        uint128 perPostCap;
        uint128 totalCap;
        uint64 validAfter;
        uint64 validUntil;
    }

    struct Delegation {
        bytes32 suite;
        bytes32 keyHash;
        uint128 perPostCap;
        uint128 totalCap;
        uint128 spent;
        uint64 validAfter;
        uint64 validUntil;
        uint64 nonce;
        uint64 epoch;
        bool revoked;
    }

    struct Post {
        uint128 bounty;
        uint64 deadline;
        bytes32 briefHash;
        string briefURI;
    }

    /// Intent header restated by the relayer, checked before any hashing, plus the proof.
    struct Auth {
        bytes32 suite;
        uint64 epoch;
        uint64 nonce;
        uint64 expiry;
        bytes key;
        bytes signature;
    }

    /// The canonical intent. Every field is one ABI word; the digest is
    /// keccak256(abi.encode(INTENT_TYPEHASH, intent)) and is the 32-byte FIPS 205 message.
    struct Intent {
        bytes32 suite;
        bytes32 context;
        uint256 chainId;
        address account;
        uint64 epoch;
        bytes32 grant;
        bytes32 keyHash;
        uint64 nonce;
        uint64 expiry;
        address target;
        bytes4 selector;
        bytes32 argsHash;
        uint256 spendCap;
    }

    error UnsupportedChain();
    error UnsupportedSuite(bytes32 suite);
    error SuiteMismatch();
    error BadConfiguration();
    error BadGrant();
    error UnknownGrant();
    error GrantExists();
    error GrantRevoked();
    error StaleEpoch();
    error GrantNotActive();
    error Expired();
    error BadNonce();
    error BadKey();
    error BadSignature();
    error VerifierChanged();
    error CapExceeded();
    error BadSpend();
    error SpendExceeded();
    error BadRecipient();
    error DuplicateTask();
    error CallFailed();

    event Authorized(
        bytes32 indexed id,
        bytes32 indexed keyHash,
        bytes32 suite,
        uint128 perPostCap,
        uint128 totalCap,
        uint64 validAfter,
        uint64 validUntil,
        uint64 epoch
    );
    event Revoked(bytes32 indexed id, bytes32 indexed digest);
    event EpochAdvanced(uint64 indexed epoch, bytes32 indexed digest);
    event Posted(bytes32 indexed id, uint256 indexed taskId, bytes32 indexed digest, uint128 bounty, uint256 spendCap);
    event Withdrawn(address indexed to, uint256 amount, bytes32 indexed digest);

    uint256 public constant KEY_BYTES = 48;
    uint256 public constant SIGNATURE_BYTES = 16_224;
    uint256 public constant LOCAL_CHAIN_ID = 31337;
    uint256 public constant TESTNET_CHAIN_ID = 274630;
    string public constant SUITE = "SLH-DSA-SHA2-192s";
    string public constant SIGNATURE_CONTEXT = "brainchain.slh-dsa-sha2-192s.local.v1";
    bytes32 public constant SUITE_ID = keccak256(bytes(SUITE));
    bytes32 public constant CONTEXT_HASH = keccak256(bytes(SIGNATURE_CONTEXT));
    /// Runtime Keccak-256 of the pinned SlhDsaSha2192sCapped verifier (no immutables). It refuses any
    /// signature whose WOTS+ walk exceeds 3,300 chain steps, which bounds every action's gas.
    bytes32 public constant VERIFIER_RUNTIME_HASH = 0xd2c675b38642340d04677c2860631f619f16b09f7675131886cb92967d3afa64;
    bytes32 public constant INTENT_TYPEHASH = keccak256(
        "BrainchainSlhIntentV1(bytes32 suite,bytes32 context,uint256 chainId,address account,uint64 epoch,bytes32 grant,bytes32 keyHash,uint64 nonce,uint64 expiry,address target,bytes4 selector,bytes32 argsHash,uint256 spendCap)"
    );

    ISlhVerifier public immutable verifier;
    IPQTaskBoard public immutable board;
    IERC20 public immutable token;
    bytes32 public immutable ownerSuite;
    bytes32 public immutable ownerKeyHash;
    uint256 public immutable chainId;

    uint64 public ownerNonce;
    uint64 public authorizationEpoch;
    mapping(bytes32 => Delegation) public delegations;
    mapping(uint256 => bytes32) public posted;

    constructor(address verifier_, address board_, bytes32 ownerSuite_, bytes32 ownerKeyHash_) {
        if (block.chainid != LOCAL_CHAIN_ID && block.chainid != TESTNET_CHAIN_ID) revert UnsupportedChain();
        if (ownerSuite_ != SUITE_ID) revert UnsupportedSuite(ownerSuite_);
        if (verifier_.codehash != VERIFIER_RUNTIME_HASH || board_.code.length == 0 || ownerKeyHash_ == bytes32(0)) {
            revert BadConfiguration();
        }
        IERC20 token_ = IPQTaskBoard(board_).token();
        if (address(token_).code.length == 0) revert BadConfiguration();
        verifier = ISlhVerifier(verifier_);
        board = IPQTaskBoard(board_);
        token = token_;
        ownerSuite = ownerSuite_;
        ownerKeyHash = ownerKeyHash_;
        chainId = block.chainid;
    }

    // Root actions -------------------------------------------------------------------------

    /// The grant id is the digest of the root intent that created it.
    function authorize(Grant calldata grant, Auth calldata auth) external nonReentrant returns (bytes32 id) {
        if (grant.suite != SUITE_ID) revert UnsupportedSuite(grant.suite);
        if (
            grant.keyHash == bytes32(0) || grant.keyHash == ownerKeyHash || grant.perPostCap == 0
                || grant.totalCap < grant.perPostCap || grant.validUntil <= grant.validAfter
                || grant.validUntil < block.timestamp
        ) revert BadGrant();
        _rootPrecheck(auth);
        id = _digest(_rootIntent(auth, address(this), this.authorize.selector, keccak256(abi.encode(grant)), 0));
        if (delegations[id].keyHash != bytes32(0)) revert GrantExists();
        _verify(id, auth);
        ownerNonce++;
        uint64 epoch = authorizationEpoch;
        delegations[id] = Delegation(
            grant.suite, grant.keyHash, grant.perPostCap, grant.totalCap, 0, grant.validAfter, grant.validUntil, 0,
            epoch, false
        );
        emit Authorized(
            id, grant.keyHash, grant.suite, grant.perPostCap, grant.totalCap, grant.validAfter, grant.validUntil, epoch
        );
    }

    function revoke(bytes32 id, Auth calldata auth) external nonReentrant {
        Delegation storage delegation = delegations[id];
        if (delegation.keyHash == bytes32(0)) revert UnknownGrant();
        if (delegation.revoked) revert GrantRevoked();
        _rootPrecheck(auth);
        bytes32 digest = _digest(_rootIntent(auth, address(this), this.revoke.selector, keccak256(abi.encode(id)), 0));
        _verify(digest, auth);
        ownerNonce++;
        delegation.revoked = true;
        emit Revoked(id, digest);
    }

    /// Advances the authorization epoch; every grant from an earlier epoch stops working.
    function revokeAll(Auth calldata auth) external nonReentrant {
        _rootPrecheck(auth);
        bytes32 digest = _digest(_rootIntent(auth, address(this), this.revokeAll.selector, keccak256(""), 0));
        _verify(digest, auth);
        ownerNonce++;
        uint64 epoch = ++authorizationEpoch;
        emit EpochAdvanced(epoch, digest);
    }

    function withdraw(address to, uint256 amount, Auth calldata auth) external nonReentrant {
        if (to == address(0) || to == address(this)) revert BadRecipient();
        if (amount == 0) revert BadSpend();
        _rootPrecheck(auth);
        bytes memory data = abi.encodeCall(IERC20.transfer, (to, amount));
        bytes32 digest = _digest(_rootIntent(auth, address(token), IERC20.transfer.selector, _argsHash(data), amount));
        _verify(digest, auth);
        ownerNonce++;
        uint256 before = token.balanceOf(address(this));
        bytes memory result = _call(address(token), data);
        if (result.length != 0 && (result.length != 32 || abi.decode(result, (uint256)) != 1)) revert CallFailed();
        _checkOutflow(before, amount);
        emit Withdrawn(to, amount, digest);
    }

    // Session action -----------------------------------------------------------------------

    function postTask(bytes32 id, Post calldata task, uint256 spendCap, Auth calldata auth)
        external
        nonReentrant
        returns (uint256 taskId)
    {
        _checkChain();
        if (auth.suite != SUITE_ID) revert UnsupportedSuite(auth.suite);
        Delegation storage delegation = delegations[id];
        if (delegation.keyHash == bytes32(0)) revert UnknownGrant();
        if (delegation.suite != auth.suite) revert SuiteMismatch();
        if (delegation.revoked) revert GrantRevoked();
        uint64 epoch = authorizationEpoch;
        if (delegation.epoch != epoch || auth.epoch != epoch) revert StaleEpoch();
        if (block.timestamp < delegation.validAfter || block.timestamp > delegation.validUntil) {
            revert GrantNotActive();
        }
        if (block.timestamp > auth.expiry) revert Expired();
        if (auth.nonce != delegation.nonce) revert BadNonce();
        if (task.bounty == 0 || task.bounty > spendCap) revert BadSpend();
        if (spendCap > delegation.perPostCap || spendCap > delegation.totalCap - delegation.spent) {
            revert CapExceeded();
        }
        _checkProofShape(delegation.keyHash, auth);
        bytes memory data = abi.encodeCall(IPQTaskBoard.post, (task.bounty, task.deadline, task.briefHash, task.briefURI));
        bytes32 digest = _digest(
            Intent(
                SUITE_ID,
                CONTEXT_HASH,
                block.chainid,
                address(this),
                epoch,
                id,
                delegation.keyHash,
                auth.nonce,
                auth.expiry,
                address(board),
                IPQTaskBoard.post.selector,
                _argsHash(data),
                spendCap
            )
        );
        _verify(digest, auth);
        delegation.nonce = auth.nonce + 1;
        delegation.spent += uint128(spendCap);

        uint256 before = token.balanceOf(address(this));
        token.forceApprove(address(board), task.bounty);
        bytes memory result = _call(address(board), data);
        token.forceApprove(address(board), 0);
        _checkOutflow(before, spendCap);
        if (result.length != 32) revert CallFailed();
        taskId = abi.decode(result, (uint256));
        if (posted[taskId] != bytes32(0)) revert DuplicateTask();
        posted[taskId] = id;
        emit Posted(id, taskId, digest, task.bounty, spendCap);
    }

    // Canonical intent -----------------------------------------------------------------------

    function hashIntent(Intent memory intent) public pure returns (bytes32) {
        return keccak256(abi.encode(INTENT_TYPEHASH, intent));
    }

    // Internal -------------------------------------------------------------------------------

    function _rootPrecheck(Auth calldata auth) private view {
        _checkChain();
        if (auth.suite != SUITE_ID) revert UnsupportedSuite(auth.suite);
        if (auth.suite != ownerSuite) revert SuiteMismatch();
        if (auth.epoch != authorizationEpoch) revert StaleEpoch();
        if (block.timestamp > auth.expiry) revert Expired();
        if (auth.nonce != ownerNonce) revert BadNonce();
        _checkProofShape(ownerKeyHash, auth);
    }

    function _rootIntent(Auth calldata auth, address target, bytes4 selector, bytes32 argsHash, uint256 spendCap)
        private
        view
        returns (Intent memory)
    {
        return Intent(
            SUITE_ID, CONTEXT_HASH, block.chainid, address(this), auth.epoch, bytes32(0), ownerKeyHash, auth.nonce,
            auth.expiry, target, selector, argsHash, spendCap
        );
    }

    function _checkProofShape(bytes32 keyHash, Auth calldata auth) private pure {
        if (auth.key.length != KEY_BYTES || keccak256(auth.key) != keyHash) revert BadKey();
        if (auth.signature.length != SIGNATURE_BYTES) revert BadSignature();
    }

    function _verify(bytes32 digest, Auth calldata auth) private view {
        if (address(verifier).codehash != VERIFIER_RUNTIME_HASH) revert VerifierChanged();
        if (!verifier.verifyDigest(auth.key, auth.signature, digest)) revert BadSignature();
    }

    function _digest(Intent memory intent) private pure returns (bytes32) {
        return hashIntent(intent);
    }

    /// keccak256 of the call arguments exactly as sent, i.e. calldata without its selector.
    function _argsHash(bytes memory data) private pure returns (bytes32 result) {
        assembly ("memory-safe") {
            result := keccak256(add(data, 36), sub(mload(data), 4))
        }
    }

    function _call(address target, bytes memory data) private returns (bytes memory result) {
        bool ok;
        (ok, result) = target.call(data);
        if (!ok) {
            assembly ("memory-safe") {
                revert(add(result, 32), mload(result))
            }
        }
    }

    function _checkOutflow(uint256 before, uint256 spendCap) private view {
        uint256 afterBalance = token.balanceOf(address(this));
        if (before > afterBalance && before - afterBalance > spendCap) revert SpendExceeded();
    }

    function _checkChain() private view {
        if (block.chainid != chainId) revert UnsupportedChain();
    }
}
