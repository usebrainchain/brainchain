// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {TimelockController} from "@openzeppelin/contracts/governance/TimelockController.sol";

import {DeployMainnet} from "../script/DeployMainnet.s.sol";
import {WorkerStaking} from "../src/flywheel/WorkerStaking.sol";
import {PayoutPreferences} from "../src/PayoutPreferences.sol";
import {TestBRAIN} from "../src/testnet/TestBRAIN.sol";
import {MockERC20} from "./MockERC20.sol";

/// Runs the script's steps without a broadcast (forge refuses one under a prank), as the deployer.
contract DeployMainnetHarness is DeployMainnet {
    function deploy() external returns (Deployment memory d) {
        Config memory c = _config();
        d = _deploy(c, address(this));
        _check(c, d, address(this));
    }
}

/// Deploys the mainnet set on a local chain with a 6-decimal USDG and an
/// 18-decimal $BRAIN, and checks the open-worker wiring.
contract DeployMainnetTest is Test {
    TestBRAIN internal brainToken;
    address internal safe;

    function test_deploysAndWiresOpenWorkers() public {
        MockERC20 usdg = new MockERC20();
        brainToken = new TestBRAIN(address(this), 1_000_000e18);
        safe = makeAddr("safe");
        vm.etch(safe, hex"00");
        address feeRecipient = makeAddr("feeRecipient");

        // The script reads the process environment, which every test shares, so every case runs in this one test.
        vm.setEnv("ADMIN_SAFE", vm.toString(safe));
        vm.setEnv("BRAIN", vm.toString(makeAddr("brain")));
        vm.setEnv("USDG", vm.toString(address(usdg)));
        vm.setEnv("FEE_RECIPIENT", vm.toString(feeRecipient));
        vm.setEnv("WORKER_CLAUDE", vm.toString(makeAddr("claude")));
        vm.setEnv("WORKER_GPT", vm.toString(makeAddr("gpt")));
        vm.setEnv("WORKER_GEMINI", vm.toString(makeAddr("gemini")));
        vm.setEnv("WORKER_GROK", vm.toString(makeAddr("grok")));
        vm.setEnv("WORKER_DEEPSEEK", vm.toString(makeAddr("deepseek")));
        vm.setEnv("WATCHER", vm.toString(makeAddr("watcher")));

        DeployMainnetHarness script = new DeployMainnetHarness();
        vm.setEnv("BRAIN_TOKEN", vm.toString(address(usdg)));
        vm.expectRevert(bytes("BRAIN_TOKEN is not an 18-decimal token"));
        script.deploy();

        vm.setEnv("BRAIN_TOKEN", vm.toString(address(brainToken)));
        vm.setEnv("WATCHER", vm.toString(address(0)));
        vm.expectRevert(bytes("WATCHER is unset"));
        script.deploy();
        vm.setEnv("WATCHER", vm.toString(address(script)));
        vm.expectRevert(bytes("WATCHER is the deploying key"));
        script.deploy();
        vm.setEnv("WATCHER", vm.toString(makeAddr("brain")));
        vm.expectRevert(bytes("WATCHER is the brain"));
        script.deploy();

        vm.setEnv("WATCHER", vm.toString(makeAddr("watcher")));
        DeployMainnet.Deployment memory off = script.deploy();
        assertEq(address(off.board.payouts()), address(0));
        assertEq(off.board.payoutHouse(), address(0));

        vm.setEnv("PAYOUT_PREFERENCES", vm.toString(makeAddr("no code")));
        vm.expectRevert(bytes("PAYOUT_PREFERENCES has no code on this chain"));
        script.deploy();

        PayoutPreferences preferences = new PayoutPreferences();
        vm.setEnv("PAYOUT_PREFERENCES", vm.toString(address(preferences)));
        DeployMainnet.Deployment memory d = script.deploy();

        assertEq(address(d.board.payouts()), address(preferences));
        assertEq(d.board.payoutHouse(), address(d.executor));
        assertEq(d.board.owner(), address(d.executor));

        assertEq(address(d.board.staking()), address(d.staking));
        assertTrue(d.staking.slashers(address(d.board)));
        assertEq(d.staking.owner(), address(d.admin));
        assertEq(address(d.staking.token()), address(brainToken));
        assertEq(d.staking.minStake(), 1_000_000e18);
        assertEq(d.staking.cooldown(), 3 days);
        assertEq(d.staking.slashBps(), 2_000);
        assertEq(address(d.bonds.token()), address(brainToken));
        assertEq(address(d.bonds.decisions()), address(d.decisionLog));
        assertEq(address(d.bonds.executor()), address(d.executor));
        assertEq(d.bonds.owner(), address(d.admin));
        assertEq(d.bonds.bond(), 250_000e18);
        assertEq(d.bonds.decideWithin(), 7 days);
        assertEq(d.board.feeRouter(), feeRecipient);
        (uint64 appealWindow, uint16 appealBondBps) = d.board.appealConfig();
        assertEq(appealWindow, 24 hours);
        assertEq(appealBondBps, 2_500);
        assertEq(d.executor.changeThresholdBps(), 6_000);
        assertEq(d.executor.timelock(), 48 hours);
        (uint16 hireBps, uint16 gradeBps, uint16 ruleBps,,,,,,) = d.board.config();
        assertEq(hireBps, 1_500);
        assertEq(gradeBps, 8_000);
        assertEq(ruleBps, 8_000);

        address worker = makeAddr("worker");
        brainToken.transfer(worker, 1_000_000e18);
        vm.startPrank(worker);
        brainToken.approve(address(d.staking), 1_000_000e18);
        d.staking.stake(1_000_000e18, 0.5e6);
        vm.stopPrank();
        (address account, bool active,) = d.staking.worker(d.staking.idOf(worker));
        assertEq(account, worker);
        assertTrue(active);

        _reusesTheExistingStaking(script);
    }

    /// Set 3.7.0: the new board takes the staking contract already on mainnet and is not yet a slasher there.
    function _reusesTheExistingStaking(DeployMainnetHarness script) internal {
        address mainnetStaking = 0x1FD895474772081B20914839a9dD9042bCB60Ff0;
        address[] memory safes = new address[](1);
        safes[0] = safe;
        TimelockController admin = new TimelockController(48 hours, safes, safes, address(0));
        vm.setEnv("ADMIN_TIMELOCK", vm.toString(address(admin)));
        deployCodeTo(
            "WorkerStaking.sol",
            abi.encode(address(brainToken), address(admin), uint128(250_000e18), uint64(3 days), uint16(2_000)),
            mainnetStaking
        );
        uint256 chain = block.chainid;

        // Mainnet refuses a second WorkerStaking, and any address but the live one.
        vm.chainId(274663);
        vm.setEnv("WORKER_STAKING", vm.toString(address(0)));
        vm.expectRevert(bytes("mainnet reuses WorkerStaking 0x1FD8: set WORKER_STAKING"));
        script.deploy();
        vm.setEnv("WORKER_STAKING", vm.toString(makeAddr("another staking")));
        vm.expectRevert(bytes("mainnet reuses WorkerStaking 0x1FD8: set WORKER_STAKING"));
        script.deploy();

        vm.setEnv("WORKER_STAKING", vm.toString(mainnetStaking));
        DeployMainnet.Deployment memory d = script.deploy();
        assertEq(address(d.staking), mainnetStaking, "the live staking is kept");
        assertEq(address(d.board.staking()), mainnetStaking);
        assertEq(d.staking.owner(), address(admin), "the admin still owns it");
        assertFalse(d.staking.slashers(address(d.board)), "the set batch adds the board, the script cannot");

        // The timelock's batch adds it.
        vm.startPrank(safe);
        admin.schedule(
            mainnetStaking,
            0,
            abi.encodeCall(WorkerStaking.setSlasher, (address(d.board), true)),
            bytes32(0),
            bytes32(0),
            48 hours
        );
        vm.warp(block.timestamp + 48 hours);
        admin.execute(
            mainnetStaking,
            0,
            abi.encodeCall(WorkerStaking.setSlasher, (address(d.board), true)),
            bytes32(0),
            bytes32(0)
        );
        vm.stopPrank();
        assertTrue(d.staking.slashers(address(d.board)));

        // A staking contract for another token is refused.
        vm.chainId(chain);
        vm.setEnv("WORKER_STAKING", vm.toString(address(new WorkerStaking(brainToken, address(admin), 1, 1, 1))));
        vm.setEnv("BRAIN_TOKEN", vm.toString(makeAddr("other token")));
        vm.expectRevert();
        script.deploy();
    }
}
