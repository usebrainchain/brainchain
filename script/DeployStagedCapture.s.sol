// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script, console2} from "forge-std/Script.sol";
import {VmSafe} from "forge-std/Vm.sol";

import {IAuthCaptureEscrow} from "../src/escrow/JudgedCapture.sol";
import {StagedCapture} from "../src/escrow/StagedCapture.sol";

/// @notice Deploys StagedCapture on Base (chain 8453) or Base Sepolia (84532):
/// the operator of the commerce-payments escrow for staged USDC payments
/// BrainChain judges, with a cap of 25 USDC per payment, all stages together,
/// which the owner can later change through the delay. The escrow and its
/// collector have the same address and code on both chains.
///
/// A plain run only simulates the deployment and prints the address:
///
///   OWNER=<Base Safe> BRAIN=<brain key> forge script script/DeployStagedCapture.s.sol --rpc-url https://sepolia.base.org
///
/// It refuses `--broadcast` unless DEPLOY_STAGED_CAPTURE=true is set as well.
///
/// Env: OWNER (the owners' Safe on that chain), BRAIN (the key that signs final decisions).
contract DeployStagedCapture is Script {
    IAuthCaptureEscrow constant ESCROW = IAuthCaptureEscrow(0xf96815976523E00e65Be8f34cA5e64b4f41EB19c);
    address constant USDC = 0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913;
    address constant SEPOLIA_USDC = 0x036CbD53842c5426634e7929541eC2318f3dCF7e;
    uint256 constant CAP = 25e6;

    function run() external returns (StagedCapture staged) {
        require(
            vm.isContext(VmSafe.ForgeContext.ScriptDryRun) || vm.envOr("DEPLOY_STAGED_CAPTURE", false),
            "a dry run only: set DEPLOY_STAGED_CAPTURE=true to broadcast"
        );
        address owner = vm.envAddress("OWNER");
        address brain = vm.envAddress("BRAIN");

        vm.startBroadcast();
        staged = _deploy(owner, brain);
        vm.stopBroadcast();
        console2.log("StagedCapture", address(staged));
    }

    function _deploy(address owner, address brain) internal returns (StagedCapture staged) {
        address usdc = _usdc();
        require(owner.code.length > 0, "OWNER has no code: it should be the Base Safe");
        require(address(ESCROW).code.length > 0, "the escrow has no code");
        staged = new StagedCapture(ESCROW, usdc, owner, brain, CAP);
        require(staged.owner() == owner && staged.brain() == brain, "StagedCapture is not the owner's");
        require(staged.cap() == CAP && staged.token() == usdc, "StagedCapture is mis-wired");
    }

    function _usdc() internal view returns (address) {
        if (block.chainid == 8453) return USDC;
        if (block.chainid == 84532) return SEPOLIA_USDC;
        revert("not Base (8453) or Base Sepolia (84532): pass --rpc-url");
    }
}
