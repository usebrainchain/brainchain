// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script, console2} from "forge-std/Script.sol";
import {VmSafe} from "forge-std/Vm.sol";

import {IAuthCaptureEscrow, JudgedCapture} from "../src/escrow/JudgedCapture.sol";

/// @notice Deploys JudgedCapture, the operator of the commerce-payments escrow
/// for payments BrainChain judges: in USDC on Base (chain 8453) or in USDG on
/// Robinhood Chain (4663). The escrow and its ERC-3009 collector have the same
/// address and code on both chains. The cap is 25 of the token per payment,
/// which the owner can later change through the delay.
///
/// A plain run only simulates the deployment and prints the address:
///
///   OWNER=<Base Safe> BRAIN=<brain key> forge script script/DeployJudgedCapture.s.sol --rpc-url https://mainnet.base.org
///   OWNER=<Robinhood Chain Safe> BRAIN=<brain key> forge script script/DeployJudgedCapture.s.sol --rpc-url https://rpc.mainnet.chain.robinhood.com
///
/// It refuses `--broadcast` unless DEPLOY_JUDGED_CAPTURE=true is set as well.
///
/// Env: OWNER (the owners' Safe on that chain), BRAIN (the key that signs final decisions).
contract DeployJudgedCapture is Script {
    IAuthCaptureEscrow constant ESCROW = IAuthCaptureEscrow(0xf96815976523E00e65Be8f34cA5e64b4f41EB19c);
    /// The runtime code of commerce-payments v1.1.0's AuthCaptureEscrow, as deployed on Base.
    bytes32 constant ESCROW_CODEHASH = 0x33558f6cb34733174fdd6ec5ca8257834a8e4302abc08a4542f73ddf07d8702a;
    address constant USDC = 0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913;
    address constant USDG = 0x5fc5360D0400a0Fd4f2af552ADD042D716F1d168;
    /// 25 dollars in either token: both have 6 decimals.
    uint256 constant CAP = 25e6;

    function run() external returns (JudgedCapture judged) {
        require(
            vm.isContext(VmSafe.ForgeContext.ScriptDryRun) || vm.envOr("DEPLOY_JUDGED_CAPTURE", false),
            "a dry run only: set DEPLOY_JUDGED_CAPTURE=true to broadcast"
        );
        address owner = vm.envAddress("OWNER");
        address brain = vm.envAddress("BRAIN");

        vm.startBroadcast();
        judged = _deploy(owner, brain);
        vm.stopBroadcast();
        console2.log("JudgedCapture", address(judged));
    }

    function _deploy(address owner, address brain) internal returns (JudgedCapture judged) {
        address token = _token();
        require(owner.code.length > 0, "OWNER has no code: it should be the owners' Safe on this chain");
        require(address(ESCROW).codehash == ESCROW_CODEHASH, "the escrow is not commerce-payments v1.1.0");
        judged = new JudgedCapture(ESCROW, token, owner, brain, CAP);
        require(judged.owner() == owner && judged.brain() == brain, "JudgedCapture is not the owner's");
        require(judged.cap() == CAP && judged.token() == token, "JudgedCapture is mis-wired");
    }

    function _token() internal view returns (address) {
        if (block.chainid == 8453) return USDC;
        if (block.chainid == 4663) return USDG;
        revert("not Base (8453) or Robinhood Chain (4663): pass --rpc-url");
    }
}
