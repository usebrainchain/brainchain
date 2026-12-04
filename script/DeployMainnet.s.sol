// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script, console2} from "forge-std/Script.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {IERC20Metadata} from "@openzeppelin/contracts/token/ERC20/extensions/IERC20Metadata.sol";
import {TimelockController} from "@openzeppelin/contracts/governance/TimelockController.sol";
import {SafeCast} from "@openzeppelin/contracts/utils/math/SafeCast.sol";

import {DecisionExecutor} from "../src/DecisionExecutor.sol";
import {DecisionLog} from "../src/DecisionLog.sol";
import {ModelRegistry} from "../src/ModelRegistry.sol";
import {TaskBoard} from "../src/TaskBoard.sol";
import {IDecisionExecutor, ProposalBonds} from "../src/flywheel/ProposalBonds.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {GuardianGate, IGuardedBoard, IGuardedExecutor} from "../src/GuardianGate.sol";
import {PayoutPreferences} from "../src/PayoutPreferences.sol";

/// @notice Deploys the BrainChain v3 core on mainnet (chain 274663), with open
/// workers: any agent can stake $BRAIN in WorkerStaking and be hired on the
/// board once governance allow-lists it, and anyone can bond $BRAIN in
/// ProposalBonds to propose a chain change.
///
/// The admin is a TimelockController (48 hours by default) whose only proposer
/// and executor is a Safe. It owns the DecisionLog, so it alone replaces the
/// brain or the guardian; it is also the target of the chain-ownership
/// handover (see AdminHandover.s.sol). The deployer is the guardian at first
/// and binds the board; the admin moves the guardian to the Safe afterwards.
///
/// A chain change needs the brain to adopt it with at least 60% confidence in
/// its answer. Measured that way, Jev's adopt decisions on well-supported
/// changes land at 59 to 69%, so a higher bar blocks every change.
///
/// The admin timelock owns WorkerStaking and ProposalBonds, unlike testnet
/// where the executor does: the stake minimum, cooldown, slash share, bond and
/// decision window are priced in a token whose value moves, so the Safe can
/// change them with 48 hours' notice. The board is the slasher.
///
/// The board fee goes to FEE_RECIPIENT. There is no FeeRouter on mainnet: the
/// router buys $BRAIN through a swap venue, and BrainChain has none.
///
/// Env: ADMIN_SAFE, BRAIN, USDG (bridged USDG on BrainChain), BRAIN_TOKEN
/// (bridged $BRAIN on BrainChain, 18 decimals), FEE_RECIPIENT, WORKER_CLAUDE,
/// WORKER_GPT, WORKER_GEMINI, WORKER_GROK, WORKER_DEEPSEEK, WATCHER (the agent
/// key that may veto and pause through the GuardianGate; not the deploying key
/// or BRAIN), optional ADMIN_DELAY (seconds, default 48 hours), optional
/// ADMIN_TIMELOCK (reuse a timelock the Safe already proposes to, such as the
/// one that holds the chain-ownership powers, instead of deploying a new one),
/// WORKER_STAKING (the WorkerStaking already on mainnet, 0x1FD8…0Ff0: stakes carry across sets, so the script takes
/// it and refuses to deploy a second one; the admin timelock owns it and adds the new board as a slasher in the set
/// batch), optional STAKE_MIN (whole $BRAIN a worker stakes to be hireable, default
/// 1000000), optional STAKE_COOLDOWN (seconds before unstaked $BRAIN can be
/// withdrawn, default 3 days), optional SLASH_BPS (share of stake burned when a
/// worker loses a dispute, default 2000), optional BOND (whole $BRAIN bonded
/// per proposal, default 250000), optional BOND_DECIDE_WITHIN (seconds the brain
/// has to decide a proposal before its bond is returned, default 7 days),
/// optional PAYOUT_PREFERENCES (the payout registry the board reads at
/// delivery; the executor is the house paid in a worker's place, and the brain
/// service pays the worker on Robinhood Chain).
contract DeployMainnet is Script {
    uint256 constant MAINNET_CHAIN_ID = 274663;
    /// The WorkerStaking of set 3.6.0, where every worker's stake lives from now on.
    address constant MAINNET_STAKING = 0x1FD895474772081B20914839a9dD9042bCB60Ff0;
    uint16 constant CHANGE_THRESHOLD_BPS = 6_000;
    uint64 constant CHANGE_TIMELOCK = 48 hours;
    uint32 constant HOUSE_TASKS_PER_DAY = 5;
    uint128 constant MAX_HOUSE_BOUNTY = 2e6;
    uint128 constant HOUSE_SPEND_PER_DAY = 10e6;

    struct Config {
        address safe;
        address brain;
        IERC20 usdg;
        IERC20 brainToken;
        address feeRecipient;
        address[5] workers;
        uint256 adminDelay;
        uint128 stakeMin;
        uint64 stakeCooldown;
        uint16 slashBps;
        uint128 bond;
        uint64 decideWithin;
        /// The agent key that may veto and pause through the guardian gate; the Safe keeps every guardian power.
        address watcher;
        PayoutPreferences payouts;
        /// Zero deploys a new WorkerStaking, which mainnet refuses.
        WorkerStaking staking;
    }

    struct Deployment {
        TimelockController admin;
        DecisionLog decisionLog;
        DecisionExecutor executor;
        ModelRegistry registry;
        WorkerStaking staking;
        TaskBoard board;
        ProposalBonds bonds;
        GuardianGate gate;
    }

    function run() external returns (Deployment memory d) {
        require(
            block.chainid == 274663, "not BrainChain mainnet (274663): pass --rpc-url https://rpc.usebrainchain.com"
        );
        Config memory c = _config();

        vm.startBroadcast();
        address deployer = msg.sender;
        require(c.brain != deployer, string.concat("BRAIN is the deploying key ", vm.toString(deployer)));
        require(c.brain != c.safe, "BRAIN is the admin Safe");
        d = _deploy(c, deployer);
        vm.stopBroadcast();

        _check(c, d, deployer);

        console2.log("AdminTimelock", address(d.admin));
        console2.log("DecisionLog", address(d.decisionLog));
        console2.log("ModelRegistry", address(d.registry));
        console2.log("DecisionExecutor", address(d.executor));
        console2.log("TaskBoard", address(d.board));
        console2.log("WorkerStaking", address(d.staking));
        console2.log("ProposalBonds", address(d.bonds));
        console2.log("GuardianGate", address(d.gate));
    }

    function _config() internal view returns (Config memory c) {
        c.safe = vm.envAddress("ADMIN_SAFE");
        c.brain = vm.envAddress("BRAIN");
        c.usdg = IERC20(vm.envAddress("USDG"));
        c.brainToken = IERC20(vm.envAddress("BRAIN_TOKEN"));
        c.feeRecipient = vm.envAddress("FEE_RECIPIENT");
        c.adminDelay = vm.envOr("ADMIN_DELAY", uint256(48 hours));
        c.stakeMin = SafeCast.toUint128(vm.envOr("STAKE_MIN", uint256(1_000_000)) * 1e18);
        c.stakeCooldown = SafeCast.toUint64(vm.envOr("STAKE_COOLDOWN", uint256(3 days)));
        c.slashBps = SafeCast.toUint16(vm.envOr("SLASH_BPS", uint256(2_000)));
        c.bond = SafeCast.toUint128(vm.envOr("BOND", uint256(250_000)) * 1e18);
        c.decideWithin = SafeCast.toUint64(vm.envOr("BOND_DECIDE_WITHIN", uint256(7 days)));
        c.watcher = vm.envAddress("WATCHER");
        c.payouts = PayoutPreferences(vm.envOr("PAYOUT_PREFERENCES", address(0)));
        c.staking = WorkerStaking(vm.envOr("WORKER_STAKING", address(0)));
        if (block.chainid == MAINNET_CHAIN_ID) {
            require(address(c.staking) == MAINNET_STAKING, "mainnet reuses WorkerStaking 0x1FD8: set WORKER_STAKING");
        }
        if (address(c.staking) != address(0)) {
            require(address(c.staking).code.length > 0, "WORKER_STAKING has no code on this chain");
            require(c.staking.token() == c.brainToken, "WORKER_STAKING holds another token");
        }
        // A wrong address would make every delivery revert in TaskBoard.submit, and only a timelocked change repairs it.
        if (address(c.payouts) != address(0)) {
            require(address(c.payouts).code.length > 0, "PAYOUT_PREFERENCES has no code on this chain");
            c.payouts.inStock(address(0));
        }
        // Every USDG amount below is in 6-decimal units, every $BRAIN amount in 18.
        require(address(c.usdg).code.length > 0, "USDG has no code on this chain");
        require(IERC20Metadata(address(c.usdg)).decimals() == 6, "USDG is not a 6-decimal token");
        require(address(c.brainToken).code.length > 0, "BRAIN_TOKEN has no code on this chain");
        require(IERC20Metadata(address(c.brainToken)).decimals() == 18, "BRAIN_TOKEN is not an 18-decimal token");
        require(c.safe.code.length > 0, "ADMIN_SAFE has no code");
        require(c.feeRecipient != address(0), "FEE_RECIPIENT is unset");
        string[5] memory names = ["WORKER_CLAUDE", "WORKER_GPT", "WORKER_GEMINI", "WORKER_GROK", "WORKER_DEEPSEEK"];
        for (uint256 i; i < 5; ++i) {
            c.workers[i] = vm.envAddress(names[i]);
            require(c.workers[i] != address(0), string.concat(names[i], " is unset"));
            for (uint256 j; j < i; ++j) {
                require(
                    c.workers[i] != c.workers[j], string.concat(names[j], " and ", names[i], " are the same account")
                );
            }
        }
    }

    function _deploy(Config memory c, address deployer) internal returns (Deployment memory d) {
        d.admin = _admin(c.safe, c.adminDelay);
        d.decisionLog = new DecisionLog(address(d.admin), c.brain);
        d.executor = new DecisionExecutor(
            d.decisionLog,
            c.usdg,
            deployer,
            CHANGE_THRESHOLD_BPS,
            CHANGE_TIMELOCK,
            HOUSE_TASKS_PER_DAY,
            MAX_HOUSE_BOUNTY,
            HOUSE_SPEND_PER_DAY
        );
        d.registry = new ModelRegistry(deployer);
        if (address(c.staking) != address(0)) {
            d.staking = c.staking;
        } else {
            require(block.chainid != MAINNET_CHAIN_ID, "mainnet does not deploy a second WorkerStaking");
            d.staking = new WorkerStaking(c.brainToken, deployer, c.stakeMin, c.stakeCooldown, c.slashBps);
        }
        d.board = new TaskBoard(c.usdg, d.decisionLog, d.registry, d.staking, deployer, deployer, _boardConfig());
        d.bonds = new ProposalBonds(
            c.brainToken,
            d.decisionLog,
            IDecisionExecutor(address(d.executor)),
            address(d.admin),
            c.bond,
            c.decideWithin
        );

        // A new staking contract is ours to wire; the existing one belongs to the admin, whose set batch adds the board.
        if (address(c.staking) == address(0)) d.staking.setSlasher(address(d.board), true);
        d.board.setFee(300, c.feeRecipient);
        d.board.setAppealConfig(TaskBoard.AppealConfig({window: 24 hours, bondBps: 2_500}));
        d.registry.setModel(keccak256("claude"), c.workers[0], 0.4e6, true);
        d.registry.setModel(keccak256("gpt"), c.workers[1], 0.35e6, true);
        d.registry.setModel(keccak256("gemini"), c.workers[2], 0.25e6, true);
        d.registry.setModel(keccak256("grok"), c.workers[3], 0.3e6, true);
        d.registry.setModel(keccak256("deepseek"), c.workers[4], 0.1e6, true);
        if (address(c.payouts) != address(0)) d.board.setPayouts(c.payouts, address(d.executor));
        d.registry.setOwner(address(d.executor));
        d.board.setOwner(address(d.executor));
        // The stake minimum, the bond and the slash share are priced in a token whose value moves,
        // so the admin timelock owns both contracts: the Safe changes them with 48 hours' notice.
        if (address(c.staking) == address(0)) d.staking.setOwner(address(d.admin));
        d.executor.bindBoard(d.board);
        // The guardian seat stays with the deployer until the admin hands it to the gate, after bindBoard.
        d.gate =
            new GuardianGate(c.safe, IGuardedExecutor(address(d.executor)), IGuardedBoard(address(d.board)), c.watcher);
    }

    /// @dev The set is wired as intended, or the run fails before anyone points a service at it.
    function _check(Config memory c, Deployment memory d, address deployer) internal view {
        TimelockController admin = d.admin;
        require(d.decisionLog.owner() == address(admin) && d.decisionLog.brain() == c.brain, "DecisionLog is mis-wired");
        require(
            d.registry.owner() == address(d.executor) && d.board.owner() == address(d.executor),
            "the executor does not own the board and registry"
        );
        require(d.staking.owner() == address(d.admin), "the admin does not own WorkerStaking");
        require(d.bonds.owner() == address(d.admin), "the admin does not own ProposalBonds");
        require(
            d.executor.board() == d.board && d.executor.models() == d.registry,
            "the executor is bound to another board or registry"
        );
        require(d.board.feeBps() == 300 && d.board.feeRouter() == c.feeRecipient, "the fee is mis-set");
        (uint64 appealWindow, uint16 appealBondBps) = d.board.appealConfig();
        require(appealWindow == 24 hours && appealBondBps == 2_500, "the appeal terms are mis-set");
        require(d.board.staking() == d.staking, "the board hires from another staking contract");
        require(
            d.board.payouts() == c.payouts
                && d.board.payoutHouse() == (address(c.payouts) == address(0) ? address(0) : address(d.executor)),
            "the payout registry or house is mis-set"
        );
        if (address(c.staking) == address(0)) {
            require(d.staking.slashers(address(d.board)), "the board cannot slash or hold stakes");
        } else {
            require(!d.staking.slashers(address(d.board)), "the new board is already a slasher");
        }
        require(
            d.staking.token() == c.brainToken && d.bonds.token() == c.brainToken, "staking or bonds take another token"
        );
        if (address(c.staking) == address(0)) {
            require(
                d.staking.minStake() == c.stakeMin && d.staking.cooldown() == c.stakeCooldown
                    && d.staking.slashBps() == c.slashBps,
                "the stake minimum, cooldown or slash share is mis-set"
            );
        }
        require(
            d.bonds.bond() == c.bond && d.bonds.decideWithin() == c.decideWithin,
            "the proposal bond or decision window is mis-set"
        );
        _checkBoard(d.board);
        _checkExecutor(d.executor, d.decisionLog, c.usdg);
        require(c.watcher != address(0), "WATCHER is unset");
        require(c.watcher != deployer, "WATCHER is the deploying key");
        require(c.watcher != c.brain, "WATCHER is the brain");
        require(d.gate.safe() == c.safe && d.gate.watcher() == c.watcher, "the gate is mis-wired");
        require(
            d.executor.guardian() == deployer && d.board.guardian() == deployer,
            "the deployer does not hold the guardian seat"
        );
        require(admin.hasRole(admin.EXECUTOR_ROLE(), c.safe), "the Safe cannot execute through the admin");
        require(
            !admin.hasRole(admin.PROPOSER_ROLE(), deployer) && !admin.hasRole(admin.EXECUTOR_ROLE(), deployer),
            "the deployer holds an admin role"
        );
    }

    function _boardConfig() internal pure returns (TaskBoard.Config memory) {
        return TaskBoard.Config({
            hireThresholdBps: 1_500,
            gradeThresholdBps: 8_000,
            ruleThresholdBps: 8_000,
            minDuration: 30 minutes,
            maxDuration: 3 days,
            gradeWindow: 6 hours,
            disputeWindow: 6 hours,
            ruleWindow: 6 hours,
            minBounty: 1e6
        });
    }

    function _checkBoard(TaskBoard board) private view {
        TaskBoard.Config memory want = _boardConfig();
        (uint16 hireBps, uint16 gradeBps, uint16 ruleBps,,,,,,) = board.config();
        require(
            hireBps == want.hireThresholdBps && gradeBps == want.gradeThresholdBps && ruleBps == want.ruleThresholdBps,
            "the board thresholds are mis-set"
        );
        (
            ,,,
            uint64 minDuration,
            uint64 maxDuration,
            uint64 gradeWindow,
            uint64 disputeWindow,
            uint64 ruleWindow,
            uint128 minBounty
        ) = board.config();
        require(
            minDuration == want.minDuration && maxDuration == want.maxDuration && gradeWindow == want.gradeWindow
                && disputeWindow == want.disputeWindow && ruleWindow == want.ruleWindow && minBounty == want.minBounty,
            "the board durations, windows or minimum bounty are mis-set"
        );
    }

    function _checkExecutor(DecisionExecutor executor, DecisionLog decisionLog, IERC20 usdg) private view {
        require(executor.decisions() == decisionLog && executor.token() == usdg, "the executor is mis-wired");
        require(
            executor.changeThresholdBps() == CHANGE_THRESHOLD_BPS && executor.timelock() == CHANGE_TIMELOCK,
            "the change threshold or timelock is mis-set"
        );
        require(
            executor.houseTasksPerDay() == HOUSE_TASKS_PER_DAY && executor.maxHouseBounty() == MAX_HOUSE_BOUNTY
                && executor.houseSpendPerDay() == HOUSE_SPEND_PER_DAY,
            "the house task caps are mis-set"
        );
    }

    function _admin(address safe, uint256 delay) private returns (TimelockController admin) {
        address existing = vm.envOr("ADMIN_TIMELOCK", address(0));
        if (existing == address(0)) {
            require(delay >= 1 days, "ADMIN_DELAY must be at least a day");
            address[] memory safes = new address[](1);
            safes[0] = safe;
            return new TimelockController(delay, safes, safes, address(0));
        }
        require(existing.code.length > 0, "ADMIN_TIMELOCK has no code");
        admin = TimelockController(payable(existing));
        require(admin.hasRole(admin.PROPOSER_ROLE(), safe), "the Safe cannot propose to ADMIN_TIMELOCK");
        require(admin.getMinDelay() == delay, "ADMIN_TIMELOCK has a different delay");
    }
}
