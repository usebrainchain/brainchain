// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script, console2} from "forge-std/Script.sol";
import {VmSafe} from "forge-std/Vm.sol";
import {ERC1967Proxy} from "@openzeppelin/contracts/proxy/ERC1967/ERC1967Proxy.sol";

import {IERC8183} from "../src/interfaces/IERC8183.sol";
import {Erc8183AppealHook} from "../src/evaluators/Erc8183AppealHook.sol";
import {Erc8183Evaluator} from "../src/evaluators/Erc8183Evaluator.sol";

/// @notice The reference job contract's admin surface that the deployment sets and checks.
interface IReferenceJobs {
    function initialize(address treasury, address admin) external;
    function ADMIN_ROLE() external view returns (bytes32);
    function DEFAULT_ADMIN_ROLE() external view returns (bytes32);
    function EVALUATION_GRACE_PERIOD() external view returns (uint256);
    function hasRole(bytes32 role, address account) external view returns (bool);
    function platformTreasury() external view returns (address);
    function platformFeeBP() external view returns (uint256);
    function evaluatorFeeBP() external view returns (uint256);
    function paused() external view returns (bool);
    function whitelistedHooks(address hook) external view returns (bool);
    function allowedPaymentTokens(address token) external view returns (bool);
    function setHookWhitelist(address hook, bool status) external;
    function setPaymentTokenAllowed(address token, bool status) external;
}

interface ISafeInfo {
    function VERSION() external view returns (string memory);
    function getThreshold() external view returns (uint256);
    function getOwners() external view returns (address[] memory);
}

/// @notice Deploys BrainChain's ERC-8183 evaluator on Base (chain 8453) with its own job contract:
///
/// - the reference ERC-8183 job contract (erc-8183/base-contracts at 142e669) behind an ERC-1967 proxy, its
///   bytecode taken from test/fixtures/erc8183-reference-142e669.json, which script/erc8183/build-reference.sh
///   rebuilds from the reference repository and compares;
/// - Erc8183Evaluator, which takes decisions signed by BRAIN at a confidence bar of 80%, the task board's grade bar;
/// - Erc8183AppealHook, with a 24-hour appeal window, a 48-hour ruling period, a 1 USDC appeal bond and a
///   25 USDC cap on a job's budget.
///
/// Every contract belongs to SAFE from its first block: the job contract is initialized with SAFE as its admin and
/// fee treasury, and the evaluator and hook are constructed with SAFE as their owner. The key that sends the
/// deployment holds no role in any of them. Each contract is created through the CREATE2 factory at a fixed salt,
/// so its address follows from SAFE and BRAIN alone, and a run that stopped part way resumes where it stopped.
///
/// The settings are calls SAFE makes afterwards, printed by this script: allow USDC and the hook on the job
/// contract, set the hook's bond and cap, and propose the hook to the evaluator. Once the evaluator's delay
/// (one day) has passed, anyone calls `acceptHook` and the evaluator takes its first job.
///
/// A plain run only simulates the deployment and prints the addresses:
///
///   SAFE=<owners' Safe on Base> BRAIN=<brain key> forge script script/DeployErc8183Base.s.sol \
///     --rpc-url https://mainnet.base.org
///
/// It refuses `--broadcast` unless DEPLOY_ERC8183=true is set as well. Read-only checks of a deployment, before or
/// after the Safe's calls: add `--sig "status()"`.
///
/// Env: SAFE (a Safe 1.4.1 on Base needing two or more signatures), BRAIN (the key that signs decisions: the brain
/// key of the BrainChain release that judges the jobs).
contract DeployErc8183Base is Script {
    address public constant USDC = 0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913;
    /// The appeal bond, in USDC units.
    uint256 public constant BOND = 1e6;
    /// The largest budget a job may have, in USDC units: the cap of BrainChain's other escrows.
    uint256 public constant CAP = 25e6;
    uint32 public constant WINDOW = 24 hours;
    uint32 public constant RULING_PERIOD = 48 hours;
    /// The notice before a new brain key or a new hook takes effect: the evaluator's minimum.
    uint256 public constant DELAY = 1 days;
    /// The task board's gradeThresholdBps on BrainChain mainnet. The brain refuses every job while they differ.
    uint16 public constant MIN_CONFIDENCE_BPS = 8_000;
    string public constant REFERENCE = "test/fixtures/erc8183-reference-142e669.json";

    bytes32 public constant SALT_IMPLEMENTATION = keccak256("brainchain erc8183 base: job contract implementation");
    bytes32 public constant SALT_JOBS = keccak256("brainchain erc8183 base: job contract");
    bytes32 public constant SALT_EVALUATOR = keccak256("brainchain erc8183 base: evaluator");
    bytes32 public constant SALT_HOOK = keccak256("brainchain erc8183 base: appeal hook");
    /// ERC-1967's implementation slot.
    bytes32 internal constant IMPLEMENTATION_SLOT = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;

    struct Deployment {
        address implementation;
        address jobs;
        address evaluator;
        address hook;
    }

    struct Call {
        address to;
        bytes data;
        string what;
    }

    function run() external returns (Deployment memory d) {
        require(block.chainid == 8453, "not Base (8453): pass --rpc-url https://mainnet.base.org");
        require(
            vm.isContext(VmSafe.ForgeContext.ScriptDryRun) || vm.envOr("DEPLOY_ERC8183", false),
            "a dry run only: set DEPLOY_ERC8183=true to broadcast"
        );
        address safe = vm.envAddress("SAFE");
        address brain = vm.envAddress("BRAIN");
        checkInputs(safe, brain);

        vm.startBroadcast();
        d = deploy(safe, brain);
        vm.stopBroadcast();

        checkDeployment(d, safe, brain);
        _print(d, safe);
    }

    /// @notice Read-only: where the contracts are or will be, and which of the Safe's settings are in place.
    function status() external view {
        address safe = vm.envAddress("SAFE");
        address brain = vm.envAddress("BRAIN");
        Deployment memory d = predict(safe, brain);
        bool deployed = d.implementation.code.length > 0 && d.jobs.code.length > 0 && d.evaluator.code.length > 0
            && d.hook.code.length > 0;
        _print(d, safe);
        if (!deployed) {
            console2.log("status: not deployed");
            return;
        }
        checkDeployment(d, safe, brain);
        IReferenceJobs jobs = IReferenceJobs(d.jobs);
        Erc8183Evaluator evaluator = Erc8183Evaluator(d.evaluator);
        Erc8183AppealHook hook = Erc8183AppealHook(d.hook);
        console2.log("status: deployed, owned by the Safe");
        console2.log("  USDC allowed on the job contract", jobs.allowedPaymentTokens(USDC));
        console2.log("  hook whitelisted on the job contract", jobs.whitelistedHooks(d.hook));
        console2.log("  hook bond in USDC units", hook.bondOf(USDC));
        console2.log("  hook cap in USDC units", hook.capOf(USDC));
        console2.log("  hook allowed by the evaluator", evaluator.hookAllowed(d.hook));
        console2.log("  hook proposal ready at (unix seconds, 0 for none)", evaluator.hookReadyAt(d.hook));
        console2.log("  evaluator brain key", evaluator.brain());
        console2.log("  ready for a first job", ready(d));
    }

    /// @notice Whether the Safe's settings are all in place and the evaluator allows the hook.
    function ready(Deployment memory d) public view returns (bool) {
        IReferenceJobs jobs = IReferenceJobs(d.jobs);
        Erc8183AppealHook hook = Erc8183AppealHook(d.hook);
        return jobs.allowedPaymentTokens(USDC) && jobs.whitelistedHooks(d.hook) && hook.bondOf(USDC) == BOND
            && hook.capOf(USDC) == CAP && Erc8183Evaluator(d.evaluator).hookAllowed(d.hook);
    }

    function checkInputs(address safe, address brain) public view {
        require(safe.code.length > 0, "SAFE has no code: create the owners' Safe on Base first");
        require(keccak256(bytes(ISafeInfo(safe).VERSION())) == keccak256("1.4.1"), "SAFE is not a Safe 1.4.1");
        require(ISafeInfo(safe).getThreshold() >= 2, "SAFE must need two or more signatures");
        require(brain != address(0) && brain != safe, "BRAIN is zero or the Safe");
        require(brain.code.length == 0, "BRAIN has code: it should be the brain's key");
        require(USDC.code.length > 0, "no USDC at its Base address: is this Base?");
        require(CREATE2_FACTORY.code.length > 0, "no CREATE2 factory on this chain");
    }

    /// @notice The addresses the contracts have for `safe` and `brain`, deployed or not.
    function predict(address safe, address brain) public view returns (Deployment memory d) {
        d.implementation =
            vm.computeCreate2Address(SALT_IMPLEMENTATION, keccak256(implementationCode()), CREATE2_FACTORY);
        d.jobs = vm.computeCreate2Address(SALT_JOBS, keccak256(jobsCode(d.implementation, safe)), CREATE2_FACTORY);
        d.evaluator = vm.computeCreate2Address(SALT_EVALUATOR, keccak256(evaluatorCode(safe, brain)), CREATE2_FACTORY);
        d.hook = vm.computeCreate2Address(SALT_HOOK, keccak256(hookCode(d.jobs, d.evaluator, safe)), CREATE2_FACTORY);
    }

    function deploy(address safe, address brain) public returns (Deployment memory d) {
        d = predict(safe, brain);
        _create2(SALT_IMPLEMENTATION, implementationCode(), d.implementation);
        _create2(SALT_JOBS, jobsCode(d.implementation, safe), d.jobs);
        _create2(SALT_EVALUATOR, evaluatorCode(safe, brain), d.evaluator);
        _create2(SALT_HOOK, hookCode(d.jobs, d.evaluator, safe), d.hook);
    }

    /// @notice The calls the Safe makes once the contracts are deployed, in order. `acceptHook` follows after DELAY.
    function safeCalls(Deployment memory d) public pure returns (Call[] memory calls) {
        calls = new Call[](5);
        calls[0] = Call(
            d.jobs, abi.encodeCall(IReferenceJobs.setPaymentTokenAllowed, (USDC, true)), "job contract: allow USDC"
        );
        calls[1] = Call(
            d.jobs, abi.encodeCall(IReferenceJobs.setHookWhitelist, (d.hook, true)), "job contract: whitelist the hook"
        );
        calls[2] = Call(d.hook, abi.encodeCall(Erc8183AppealHook.setBond, (USDC, BOND)), "hook: 1 USDC appeal bond");
        calls[3] = Call(d.hook, abi.encodeCall(Erc8183AppealHook.setCap, (USDC, CAP)), "hook: 25 USDC cap per job");
        calls[4] =
            Call(d.evaluator, abi.encodeCall(Erc8183Evaluator.proposeHook, (d.hook)), "evaluator: propose the hook");
    }

    /// @notice Checks that every contract is wired as this script deploys it and belongs to the Safe alone.
    function checkDeployment(Deployment memory d, address safe, address brain) public view {
        IReferenceJobs jobs = IReferenceJobs(d.jobs);
        require(
            address(uint160(uint256(vm.load(d.jobs, IMPLEMENTATION_SLOT)))) == d.implementation,
            "the job contract's proxy points elsewhere"
        );
        require(
            jobs.hasRole(jobs.DEFAULT_ADMIN_ROLE(), safe) && jobs.hasRole(jobs.ADMIN_ROLE(), safe),
            "the Safe is not the job contract's admin"
        );
        require(jobs.platformTreasury() == safe, "the job contract's treasury is not the Safe");
        require(jobs.platformFeeBP() == 0 && jobs.evaluatorFeeBP() == 0, "the job contract charges a fee");
        require(jobs.EVALUATION_GRACE_PERIOD() == 1 hours, "the job contract's grace period is not one hour");
        require(!jobs.paused(), "the job contract is paused");

        Erc8183Evaluator evaluator = Erc8183Evaluator(d.evaluator);
        require(evaluator.owner() == safe && evaluator.pendingOwner() == address(0), "the evaluator is not the Safe's");
        require(evaluator.brain() == brain, "the evaluator holds another brain key");
        require(evaluator.delay() == DELAY, "the evaluator's delay differs");
        require(evaluator.minConfidenceBps() == MIN_CONFIDENCE_BPS, "the evaluator's confidence bar differs");
        require(address(evaluator.keyCheck()) == address(0), "the evaluator has a key check");

        Erc8183AppealHook hook = Erc8183AppealHook(d.hook);
        require(hook.owner() == safe && hook.pendingOwner() == address(0), "the hook is not the Safe's");
        require(
            address(hook.jobContract()) == d.jobs && hook.evaluator() == d.evaluator,
            "the hook serves another job contract or evaluator"
        );
        require(hook.window() == WINDOW && hook.rulingPeriod() == RULING_PERIOD, "the hook's terms differ");
    }

    function implementationCode() public view returns (bytes memory) {
        return vm.parseJsonBytes(vm.readFile(REFERENCE), ".ERC8183.creationCode");
    }

    function jobsCode(address implementation, address safe) public pure returns (bytes memory) {
        return abi.encodePacked(
            type(ERC1967Proxy).creationCode,
            abi.encode(implementation, abi.encodeCall(IReferenceJobs.initialize, (safe, safe)))
        );
    }

    function evaluatorCode(address safe, address brain) public pure returns (bytes memory) {
        return abi.encodePacked(type(Erc8183Evaluator).creationCode, abi.encode(safe, brain, DELAY, MIN_CONFIDENCE_BPS));
    }

    function hookCode(address jobs, address evaluator, address safe) public pure returns (bytes memory) {
        return abi.encodePacked(
            type(Erc8183AppealHook).creationCode, abi.encode(IERC8183(jobs), evaluator, safe, WINDOW, RULING_PERIOD)
        );
    }

    /// @dev Creates `code` at `expected` through the CREATE2 factory, unless a contract is there already. Anyone can
    /// create the same code at the same address, and it would belong to the same Safe, so an existing one is kept and
    /// checked with the rest.
    function _create2(bytes32 salt, bytes memory code, address expected) private {
        if (expected.code.length > 0) return;
        (bool ok, bytes memory out) = CREATE2_FACTORY.call(abi.encodePacked(salt, code));
        require(ok && out.length == 20 && address(bytes20(out)) == expected, "CREATE2 deployment failed");
    }

    function _print(Deployment memory d, address safe) private pure {
        console2.log("erc8183 implementation", d.implementation);
        console2.log("erc8183 jobs", d.jobs);
        console2.log("erc8183 evaluator", d.evaluator);
        console2.log("erc8183 hook", d.hook);
        console2.log("The Safe's calls, in order, each from", safe);
        Call[] memory calls = safeCalls(d);
        for (uint256 i; i < calls.length; ++i) {
            console2.log(string.concat("safe-call ", vm.toString(calls[i].to), " ", vm.toString(calls[i].data)));
            console2.log(string.concat("  ", calls[i].what));
        }
        console2.log(string.concat("Then, once the delay has passed, anyone: acceptHook(", vm.toString(d.hook), ")"));
    }
}
