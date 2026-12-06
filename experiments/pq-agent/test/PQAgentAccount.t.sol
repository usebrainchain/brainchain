// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {Test} from "forge-std/Test.sol";
import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {ReentrancyGuard} from "@openzeppelin/contracts/utils/ReentrancyGuard.sol";
import {PQAgentAccount, IPQVerifier, IPQTaskBoard} from "../src/PQAgentAccount.sol";

// This stub tests account policy only. It does not implement a signature scheme.
contract PolicyVerifierStub is IPQVerifier {
    bool public reject;
    bool public explode;

    function setReject(bool value) external {
        reject = value;
    }

    function setExplode(bool value) external {
        explode = value;
    }

    function verify(bytes calldata, bytes32 digest, bytes calldata signature) external view returns (bytes4) {
        require(!explode, "verifier called");
        if (reject || signature.length < 32 || bytes32(signature[:32]) != digest) return bytes4(0);
        return IPQVerifier.verify.selector;
    }
}

contract PolicyToken is ERC20 {
    bool public preserveAllowance;

    constructor() ERC20("Policy fixture", "TEST") {}

    function mint(address to, uint256 amount) external {
        _mint(to, amount);
    }

    function setPreserveAllowance(bool value) external {
        preserveAllowance = value;
    }

    function _spendAllowance(address owner, address spender, uint256 value) internal override {
        if (!preserveAllowance) super._spendAllowance(owner, spender, value);
    }
}

contract PolicyBoard is IPQTaskBoard {
    error PostingFailed();

    IERC20 public immutable token;
    uint256 public count;
    address public lastPoster;
    uint256 public lastAllowance;
    uint128 public lastBounty;
    uint64 public lastDeadline;
    bytes32 public lastBriefHash;
    string public lastBriefURI;
    bool public failAfterTransfer;
    bytes public reentry;
    bool public reentered;
    bytes public reentryError;

    constructor(IERC20 token_) {
        token = token_;
    }

    function setFail(bool value) external {
        failAfterTransfer = value;
    }

    function setReentry(bytes calldata data) external {
        reentry = data;
    }

    function refund(address to, uint256 amount) external {
        token.transfer(to, amount);
    }

    function post(uint128 bounty, uint64 deadline, bytes32 briefHash, string calldata briefURI)
        external
        returns (uint256 id)
    {
        lastPoster = msg.sender;
        lastAllowance = token.allowance(msg.sender, address(this));
        lastBounty = bounty;
        lastDeadline = deadline;
        lastBriefHash = briefHash;
        lastBriefURI = briefURI;
        if (reentry.length != 0) (reentered, reentryError) = msg.sender.call(reentry);
        token.transferFrom(msg.sender, address(this), bounty);
        if (failAfterTransfer) revert PostingFailed();
        return ++count;
    }
}

contract PQAgentAccountPolicyTest is Test {
    PQAgentAccount private account;
    PolicyVerifierStub private verifier;
    PolicyToken private token;
    PolicyBoard private board;
    bytes private ownerKey;
    bytes private sessionKey;
    bytes32 private constant BRIEF = keccak256("test brief");
    string private constant URI = "ipfs://test-brief";
    address private constant RECIPIENT = address(0xBEEF);

    function setUp() public {
        vm.chainId(31337);
        vm.warp(1_000_000);
        ownerKey = new bytes(38_112);
        ownerKey[0] = 0x01;
        sessionKey = new bytes(38_112);
        sessionKey[0] = 0x02;
        verifier = new PolicyVerifierStub();
        token = new PolicyToken();
        board = new PolicyBoard(token);
        account = new PQAgentAccount(address(verifier), address(board), keccak256(ownerKey));
        token.mint(address(account), 1_000);
    }

    function testRelayerPostsWithExactAllowanceAndAccountAsPoster() public {
        bytes32 id = _authorize(_grant());
        uint256 taskId = _post(id, 80, 0);
        assertEq(taskId, 1);
        assertEq(account.posted(taskId), id);
        assertEq(board.lastPoster(), address(account));
        assertEq(board.lastAllowance(), 80);
        assertEq(board.lastBounty(), 80);
        assertEq(board.lastBriefHash(), BRIEF);
        assertEq(board.lastBriefURI(), URI);
        assertEq(token.allowance(address(account), address(board)), 0);
        assertEq(token.balanceOf(address(account)), 920);
        assertEq(token.balanceOf(address(board)), 80);
        _assertUsage(id, 80, 1);
    }

    function testPerPostCapIsEnforced() public {
        bytes32 id = _authorize(_grant());
        _expectPostRevert(PQAgentAccount.CapExceeded.selector, id, 101, 0);
        _assertUsage(id, 0, 0);
    }

    function testUnusedApprovalIsClearedAfterPosting() public {
        bytes32 id = _authorize(_grant());
        token.setPreserveAllowance(true);
        _post(id, 80, 0);
        assertEq(board.lastAllowance(), 80);
        assertEq(token.allowance(address(account), address(board)), 0);
    }

    function testCumulativeCapIncludesRefundedBounties() public {
        bytes32 id = _authorize(_grant());
        _post(id, 100, 0);
        board.refund(address(account), 100);
        _post(id, 100, 1);
        _expectPostRevert(PQAgentAccount.CapExceeded.selector, id, 51, 2);
        _post(id, 50, 2);
        _assertUsage(id, 250, 3);
        assertEq(token.balanceOf(address(account)), 850);
    }

    function testGrantCannotBeUsedBeforeStart() public {
        PQAgentAccount.Grant memory grant = _grant();
        grant.validAfter += 1 hours;
        bytes32 id = _authorize(grant);
        _expectPostRevert(PQAgentAccount.GrantNotActive.selector, id, 50, 0);
        vm.warp(grant.validAfter);
        _post(id, 50, 0);
    }

    function testExpiredGrantCannotPost() public {
        PQAgentAccount.Grant memory grant = _grant();
        bytes32 id = _authorize(grant);
        vm.warp(uint256(grant.validUntil) + 1);
        _expectPostRevert(PQAgentAccount.GrantNotActive.selector, id, 50, 0);
    }

    function testExpiredPostSignatureIsRejectedWithoutSpending() public {
        bytes32 id = _authorize(_grant());
        uint64 deadline = uint64(block.timestamp + 2 hours);
        uint64 expiry = uint64(block.timestamp + 1);
        bytes memory signature = _sig(account.postDigest(id, 50, deadline, BRIEF, URI, 0, expiry));
        vm.warp(uint256(expiry) + 1);
        vm.expectRevert(PQAgentAccount.Expired.selector);
        account.postTask(id, 50, deadline, BRIEF, URI, 0, expiry, sessionKey, signature);
        _assertUsage(id, 0, 0);
    }

    function testPostNonceCannotBeReplayedOrSkipped() public {
        bytes32 id = _authorize(_grant());
        _post(id, 50, 0);
        _expectPostRevert(PQAgentAccount.BadNonce.selector, id, 50, 0);
        _expectPostRevert(PQAgentAccount.BadNonce.selector, id, 50, 2);
        _assertUsage(id, 50, 1);
    }

    function testSessionKeyBindingPrecedesVerifier() public {
        bytes32 id = _authorize(_grant());
        uint64 expiry = uint64(block.timestamp + 1 hours);
        verifier.setExplode(true);
        vm.expectRevert(PQAgentAccount.BadKey.selector);
        account.postTask(id, 50, expiry, BRIEF, URI, 0, expiry, ownerKey, new bytes(3_309));
        _assertUsage(id, 0, 0);
    }

    function testRootKeyBindingPrecedesVerifier() public {
        PQAgentAccount.Grant memory grant = _grant();
        verifier.setExplode(true);
        vm.expectRevert(PQAgentAccount.BadKey.selector);
        account.authorize(grant, 0, uint64(block.timestamp + 1 hours), sessionKey, new bytes(3_309));
        assertEq(account.ownerNonce(), 0);
    }

    function testWrongLengthKeyIsRejectedBeforeVerifier() public {
        verifier.setExplode(true);
        vm.expectRevert(PQAgentAccount.BadKey.selector);
        account.withdraw(RECIPIENT, 1, 0, uint64(block.timestamp + 1 hours), new bytes(1), new bytes(3_309));
    }

    function testRevocationStopsNewPostsButLeavesExistingEscrow() public {
        bytes32 id = _authorize(_grant());
        uint256 taskId = _post(id, 50, 0);
        uint64 expiry = uint64(block.timestamp + 1 hours);
        account.revoke(id, 1, expiry, ownerKey, _sig(account.revokeDigest(id, 1, expiry)));
        _expectPostRevert(PQAgentAccount.GrantRevoked.selector, id, 50, 1);
        assertEq(token.balanceOf(address(board)), 50);
        assertEq(account.posted(taskId), id);
        _assertUsage(id, 50, 1);
    }

    function testOwnerNonceIsSharedAcrossAuthorizeRevokeAndWithdraw() public {
        bytes32 id = _authorize(_grant());
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory withdrawal = _sig(account.withdrawDigest(RECIPIENT, 20, 1, expiry));
        account.revoke(id, 1, expiry, ownerKey, _sig(account.revokeDigest(id, 1, expiry)));
        vm.expectRevert(PQAgentAccount.BadNonce.selector);
        account.withdraw(RECIPIENT, 20, 1, expiry, ownerKey, withdrawal);
        account.withdraw(RECIPIENT, 20, 2, expiry, ownerKey, _sig(account.withdrawDigest(RECIPIENT, 20, 2, expiry)));
        assertEq(account.ownerNonce(), 3);
        assertEq(token.balanceOf(RECIPIENT), 20);
    }

    function testOwnerCanWithdrawRefundWithoutRestoringGrantBudget() public {
        bytes32 id = _authorize(_grant());
        _post(id, 50, 0);
        board.refund(address(account), 50);
        uint64 expiry = uint64(block.timestamp + 1 hours);
        account.withdraw(
            RECIPIENT, 1_000, 1, expiry, ownerKey, _sig(account.withdrawDigest(RECIPIENT, 1_000, 1, expiry))
        );
        assertEq(token.balanceOf(address(account)), 0);
        assertEq(token.balanceOf(RECIPIENT), 1_000);
        _assertUsage(id, 50, 1);
    }

    function testSessionCannotWithdrawOrRevoke() public {
        bytes32 id = _authorize(_grant());
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory withdrawal = _sig(account.withdrawDigest(RECIPIENT, 1, 1, expiry));
        bytes memory revocation = _sig(account.revokeDigest(id, 1, expiry));
        vm.expectRevert(PQAgentAccount.BadKey.selector);
        account.withdraw(RECIPIENT, 1, 1, expiry, sessionKey, withdrawal);
        vm.expectRevert(PQAgentAccount.BadKey.selector);
        account.revoke(id, 1, expiry, sessionKey, revocation);
        assertEq(account.ownerNonce(), 1);
    }

    function testRevertedPostRollsBackBudgetNonceAndApproval() public {
        bytes32 id = _authorize(_grant());
        board.setFail(true);
        _expectPostRevert(PolicyBoard.PostingFailed.selector, id, 50, 0);
        _assertUsage(id, 0, 0);
        assertEq(token.balanceOf(address(account)), 1_000);
        assertEq(token.balanceOf(address(board)), 0);
        assertEq(token.allowance(address(account), address(board)), 0);
        assertEq(account.posted(1), bytes32(0));
        board.setFail(false);
        _post(id, 50, 0);
    }

    function testBoardCannotReenterAccountDuringPost() public {
        bytes32 id = _authorize(_grant());
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory signature = _sig(account.withdrawDigest(RECIPIENT, 100, 1, expiry));
        board.setReentry(abi.encodeCall(PQAgentAccount.withdraw, (RECIPIENT, 100, 1, expiry, ownerKey, signature)));
        _post(id, 50, 0);
        assertFalse(board.reentered());
        assertEq(board.reentryError(), abi.encodeWithSelector(ReentrancyGuard.ReentrancyGuardReentrantCall.selector));
        assertEq(token.balanceOf(RECIPIENT), 0);
        assertEq(account.ownerNonce(), 1);
        _assertUsage(id, 50, 1);
    }

    function testWrongVerifierMagicRejectsAuthorization() public {
        verifier.setReject(true);
        _expectAuthorizeRevert(PQAgentAccount.BadSignature.selector, _grant());
        assertEq(account.ownerNonce(), 0);
    }

    function testVerifierCodeCannotBeReplaced() public {
        bytes32 id = _authorize(_grant());
        vm.etch(address(verifier), hex"00");
        _expectPostRevert(PQAgentAccount.VerifierChanged.selector, id, 50, 0);
    }

    function testRootSignatureExpires() public {
        uint64 expiry = uint64(block.timestamp);
        bytes memory signature = _sig(account.withdrawDigest(RECIPIENT, 1, 0, expiry));
        vm.warp(uint256(expiry) + 1);
        vm.expectRevert(PQAgentAccount.Expired.selector);
        account.withdraw(RECIPIENT, 1, 0, expiry, ownerKey, signature);
        assertEq(account.ownerNonce(), 0);
    }

    function testChangingSignedPostDataInvalidatesSignature() public {
        bytes32 id = _authorize(_grant());
        uint64 deadline = uint64(block.timestamp + 2 hours);
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory signature = _sig(account.postDigest(id, 50, deadline, BRIEF, URI, 0, expiry));
        vm.expectRevert(PQAgentAccount.BadSignature.selector);
        account.postTask(id, 50, deadline, BRIEF, "ipfs://changed", 0, expiry, sessionKey, signature);
        vm.expectRevert(PQAgentAccount.BadSignature.selector);
        account.postTask(id, 51, deadline, BRIEF, URI, 0, expiry, sessionKey, signature);
        _assertUsage(id, 0, 0);
    }

    function testDomainSeparatesAccountsAndChains() public {
        PQAgentAccount other = new PQAgentAccount(address(verifier), address(board), keccak256(ownerKey));
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes32 digest = account.withdrawDigest(RECIPIENT, 1, 0, expiry);
        assertNotEq(digest, other.withdrawDigest(RECIPIENT, 1, 0, expiry));
        vm.expectRevert(PQAgentAccount.BadSignature.selector);
        other.withdraw(RECIPIENT, 1, 0, expiry, ownerKey, _sig(digest));
        vm.chainId(274630);
        assertNotEq(digest, account.withdrawDigest(RECIPIENT, 1, 0, expiry));
        vm.expectRevert(PQAgentAccount.BadSignature.selector);
        account.withdraw(RECIPIENT, 1, 0, expiry, ownerKey, _sig(digest));
    }

    function testMainnetDeploymentAndExecutionAreDisabled() public {
        vm.chainId(274663);
        vm.expectRevert(PQAgentAccount.UnsupportedChain.selector);
        new PQAgentAccount(address(verifier), address(board), keccak256(ownerKey));
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory signature = _sig(account.withdrawDigest(RECIPIENT, 1, 0, expiry));
        vm.expectRevert(PQAgentAccount.UnsupportedChain.selector);
        account.withdraw(RECIPIENT, 1, 0, expiry, ownerKey, signature);
    }

    function testInvalidGrantAndRecipientAreRejected() public {
        PQAgentAccount.Grant memory grant = _grant();
        grant.totalCap = grant.perPostCap - 1;
        _expectAuthorizeRevert(PQAgentAccount.BadGrant.selector, grant);
        vm.expectRevert(PQAgentAccount.BadRecipient.selector);
        account.withdraw(address(0), 1, 0, uint64(block.timestamp), ownerKey, new bytes(3_309));
        assertEq(account.ownerNonce(), 0);
    }

    function testRevertedWithdrawalDoesNotConsumeOwnerNonce() public {
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory signature = _sig(account.withdrawDigest(RECIPIENT, 1_001, 0, expiry));
        vm.expectRevert();
        account.withdraw(RECIPIENT, 1_001, 0, expiry, ownerKey, signature);
        assertEq(account.ownerNonce(), 0);
    }

    function _grant() private view returns (PQAgentAccount.Grant memory) {
        return PQAgentAccount.Grant(
            keccak256(sessionKey), 100, 250, uint64(block.timestamp), uint64(block.timestamp + 1 days)
        );
    }

    function _authorize(PQAgentAccount.Grant memory grant) private returns (bytes32) {
        uint256 nonce = account.ownerNonce();
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes32 digest = account.authorizeDigest(grant, nonce, expiry);
        return account.authorize(grant, nonce, expiry, ownerKey, _sig(digest));
    }

    function _post(bytes32 id, uint128 bounty, uint256 nonce) private returns (uint256) {
        uint64 deadline = uint64(block.timestamp + 2 hours);
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes32 digest = account.postDigest(id, bounty, deadline, BRIEF, URI, nonce, expiry);
        return account.postTask(id, bounty, deadline, BRIEF, URI, nonce, expiry, sessionKey, _sig(digest));
    }

    function _expectPostRevert(bytes4 reason, bytes32 id, uint128 bounty, uint256 nonce) private {
        uint64 deadline = uint64(block.timestamp + 2 hours);
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory signature = _sig(account.postDigest(id, bounty, deadline, BRIEF, URI, nonce, expiry));
        vm.expectRevert(reason);
        account.postTask(id, bounty, deadline, BRIEF, URI, nonce, expiry, sessionKey, signature);
    }

    function _expectAuthorizeRevert(bytes4 reason, PQAgentAccount.Grant memory grant) private {
        uint256 nonce = account.ownerNonce();
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes memory signature = _sig(account.authorizeDigest(grant, nonce, expiry));
        vm.expectRevert(reason);
        account.authorize(grant, nonce, expiry, ownerKey, signature);
    }

    function _assertUsage(bytes32 id, uint128 spent, uint256 nonce) private view {
        (,,, uint128 actualSpent,,, uint256 actualNonce,) = account.delegations(id);
        assertEq(actualSpent, spent);
        assertEq(actualNonce, nonce);
    }

    function _sig(bytes32 digest) private pure returns (bytes memory signature) {
        signature = new bytes(3_309);
        assembly ("memory-safe") { mstore(add(signature, 32), digest) }
    }
}
