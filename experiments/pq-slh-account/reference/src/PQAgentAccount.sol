// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";
import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";

interface IPQVerifier {
    function verify(bytes calldata expandedKey, bytes32 digest, bytes calldata signature) external view returns (bytes4);
}

interface IPQTaskBoard {
    function token() external view returns (IERC20);
    function post(uint128 bounty, uint64 deadline, bytes32 briefHash, string calldata briefURI)
        external
        returns (uint256 id);
}

contract PQAgentAccount is ReentrancyGuard {
    using SafeERC20 for IERC20;

    struct Grant {
        bytes32 keyHash;
        uint128 perPostCap;
        uint128 totalCap;
        uint64 validAfter;
        uint64 validUntil;
    }

    struct Delegation {
        bytes32 keyHash;
        uint128 perPostCap;
        uint128 totalCap;
        uint128 spent;
        uint64 validAfter;
        uint64 validUntil;
        uint256 nonce;
        bool revoked;
    }

    error UnsupportedChain();
    error BadConfiguration();
    error BadGrant();
    error UnknownGrant();
    error GrantExists();
    error GrantRevoked();
    error GrantNotActive();
    error Expired();
    error BadNonce();
    error BadKey();
    error BadSignature();
    error VerifierChanged();
    error CapExceeded();
    error BadRecipient();
    error DuplicateTask();

    event Authorized(
        bytes32 indexed id,
        bytes32 indexed keyHash,
        uint128 perPostCap,
        uint128 totalCap,
        uint64 validAfter,
        uint64 validUntil
    );
    event Revoked(bytes32 indexed id);
    event Posted(bytes32 indexed id, uint256 indexed taskId, bytes32 indexed digest, uint128 bounty);
    event Withdrawn(address indexed to, uint256 amount);

    uint256 public constant EXPANDED_KEY_BYTES = 38_112;
    uint256 public constant SIGNATURE_BYTES = 3_309;
    bytes32 public constant DOMAIN_TYPEHASH =
        keccak256("BrainchainPQAgentAccountV1_MLDSA65(uint256 chainId,address account,address board,address token)");
    bytes32 public constant AUTHORIZE_TYPEHASH = keccak256(
        "Authorize(bytes32 keyHash,uint128 perPostCap,uint128 totalCap,uint64 validAfter,uint64 validUntil,uint256 nonce,uint64 expiry)"
    );
    bytes32 public constant REVOKE_TYPEHASH = keccak256("Revoke(bytes32 id,uint256 nonce,uint64 expiry)");
    bytes32 public constant WITHDRAW_TYPEHASH =
        keccak256("Withdraw(address to,uint256 amount,uint256 nonce,uint64 expiry)");
    bytes32 public constant POST_TYPEHASH = keccak256(
        "Post(bytes32 id,uint128 bounty,uint64 deadline,bytes32 briefHash,bytes32 briefURIHash,uint256 nonce,uint64 expiry)"
    );

    IPQVerifier public immutable verifier;
    bytes32 public immutable verifierCodeHash;
    IPQTaskBoard public immutable board;
    IERC20 public immutable token;
    bytes32 public immutable ownerKeyHash;
    uint256 public ownerNonce;

    mapping(bytes32 => Delegation) public delegations;
    mapping(uint256 => bytes32) public posted;

    constructor(address verifier_, address board_, bytes32 ownerKeyHash_) {
        _checkChain();
        if (verifier_.code.length == 0 || board_.code.length == 0 || ownerKeyHash_ == bytes32(0)) {
            revert BadConfiguration();
        }
        IERC20 token_ = IPQTaskBoard(board_).token();
        if (address(token_).code.length == 0) revert BadConfiguration();
        verifier = IPQVerifier(verifier_);
        verifierCodeHash = verifier_.codehash;
        board = IPQTaskBoard(board_);
        token = token_;
        ownerKeyHash = ownerKeyHash_;
    }

    function authorize(Grant calldata grant, uint256 nonce, uint64 expiry, bytes calldata key, bytes calldata signature)
        external
        nonReentrant
        returns (bytes32 id)
    {
        if (
            grant.keyHash == bytes32(0) || grant.perPostCap == 0 || grant.totalCap < grant.perPostCap
                || grant.validUntil <= grant.validAfter || grant.validUntil < block.timestamp
        ) revert BadGrant();
        id = authorizeDigest(grant, nonce, expiry);
        if (delegations[id].keyHash != bytes32(0)) revert GrantExists();
        _owner(id, nonce, expiry, key, signature);
        delegations[id] = Delegation(
            grant.keyHash, grant.perPostCap, grant.totalCap, 0, grant.validAfter, grant.validUntil, 0, false
        );
        emit Authorized(id, grant.keyHash, grant.perPostCap, grant.totalCap, grant.validAfter, grant.validUntil);
    }

    function revoke(bytes32 id, uint256 nonce, uint64 expiry, bytes calldata key, bytes calldata signature)
        external
        nonReentrant
    {
        Delegation storage delegation = delegations[id];
        if (delegation.keyHash == bytes32(0)) revert UnknownGrant();
        if (delegation.revoked) revert GrantRevoked();
        _owner(revokeDigest(id, nonce, expiry), nonce, expiry, key, signature);
        delegation.revoked = true;
        emit Revoked(id);
    }

    function withdraw(
        address to,
        uint256 amount,
        uint256 nonce,
        uint64 expiry,
        bytes calldata key,
        bytes calldata signature
    ) external nonReentrant {
        if (to == address(0) || to == address(this)) revert BadRecipient();
        _owner(withdrawDigest(to, amount, nonce, expiry), nonce, expiry, key, signature);
        token.safeTransfer(to, amount);
        emit Withdrawn(to, amount);
    }

    function postTask(
        bytes32 id,
        uint128 bounty,
        uint64 deadline,
        bytes32 briefHash,
        string calldata briefURI,
        uint256 nonce,
        uint64 expiry,
        bytes calldata key,
        bytes calldata signature
    ) external nonReentrant returns (uint256 taskId) {
        Delegation storage delegation = delegations[id];
        if (delegation.keyHash == bytes32(0)) revert UnknownGrant();
        if (delegation.revoked) revert GrantRevoked();
        if (block.timestamp < delegation.validAfter || block.timestamp > delegation.validUntil) {
            revert GrantNotActive();
        }
        _checkExpiry(expiry);
        if (nonce != delegation.nonce) revert BadNonce();
        if (bounty == 0 || bounty > delegation.perPostCap || bounty > delegation.totalCap - delegation.spent) {
            revert CapExceeded();
        }
        bytes32 digest = postDigest(id, bounty, deadline, briefHash, briefURI, nonce, expiry);
        _verify(delegation.keyHash, digest, key, signature);
        delegation.nonce++;
        delegation.spent += bounty;

        token.forceApprove(address(board), bounty);
        taskId = board.post(bounty, deadline, briefHash, briefURI);
        token.forceApprove(address(board), 0);
        if (posted[taskId] != bytes32(0)) revert DuplicateTask();
        posted[taskId] = id;
        emit Posted(id, taskId, digest, bounty);
    }

    function authorizeDigest(Grant calldata grant, uint256 nonce, uint64 expiry) public view returns (bytes32) {
        return _digest(
            keccak256(
                abi.encode(
                    AUTHORIZE_TYPEHASH,
                    grant.keyHash,
                    grant.perPostCap,
                    grant.totalCap,
                    grant.validAfter,
                    grant.validUntil,
                    nonce,
                    expiry
                )
            )
        );
    }

    function revokeDigest(bytes32 id, uint256 nonce, uint64 expiry) public view returns (bytes32) {
        return _digest(keccak256(abi.encode(REVOKE_TYPEHASH, id, nonce, expiry)));
    }

    function withdrawDigest(address to, uint256 amount, uint256 nonce, uint64 expiry) public view returns (bytes32) {
        return _digest(keccak256(abi.encode(WITHDRAW_TYPEHASH, to, amount, nonce, expiry)));
    }

    function postDigest(
        bytes32 id,
        uint128 bounty,
        uint64 deadline,
        bytes32 briefHash,
        string calldata briefURI,
        uint256 nonce,
        uint64 expiry
    ) public view returns (bytes32) {
        return _digest(
            keccak256(
                abi.encode(POST_TYPEHASH, id, bounty, deadline, briefHash, keccak256(bytes(briefURI)), nonce, expiry)
            )
        );
    }

    function _owner(bytes32 digest, uint256 nonce, uint64 expiry, bytes calldata key, bytes calldata signature)
        private
    {
        _checkExpiry(expiry);
        if (nonce != ownerNonce) revert BadNonce();
        _verify(ownerKeyHash, digest, key, signature);
        ownerNonce++;
    }

    function _verify(bytes32 keyHash, bytes32 digest, bytes calldata key, bytes calldata signature) private view {
        _checkChain();
        if (key.length != EXPANDED_KEY_BYTES || keccak256(key) != keyHash) revert BadKey();
        if (signature.length != SIGNATURE_BYTES) revert BadSignature();
        if (address(verifier).codehash != verifierCodeHash) revert VerifierChanged();
        if (verifier.verify(key, digest, signature) != IPQVerifier.verify.selector) revert BadSignature();
    }

    function _digest(bytes32 actionHash) private view returns (bytes32) {
        bytes32 domain =
            keccak256(abi.encode(DOMAIN_TYPEHASH, block.chainid, address(this), address(board), address(token)));
        return keccak256(abi.encodePacked("\x19\x01", domain, actionHash));
    }

    function _checkExpiry(uint64 expiry) private view {
        if (block.timestamp > expiry) revert Expired();
    }

    function _checkChain() private view {
        if (block.chainid != 274630 && block.chainid != 31337) revert UnsupportedChain();
    }
}
