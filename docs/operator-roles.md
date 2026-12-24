# Operator roles

BrainChain's operator key, `0x70C665780E43BA1496a4E691e408F24844dB58eC`, runs routine jobs around the clock. It pays running costs from the owners' Safes without waiting for both owners to sign, and only through Safe modules that fix who is paid and cap how much. The owners keep every other power and can take any of these back with a Safe transaction.

One more narrow power is described below and not in place: executing a timelock operation once its delay has passed. The operator does not hold the timelock's executor role.

## Check it yourself

With Node.js 22 or later, from a clone of this repository:

```sh
node tools/operator.mjs
```

It needs no key and sends nothing. It reads the owners' Safes on BrainChain, Robinhood Chain and Base, and the admin timelocks on BrainChain and Robinhood Chain, and prints:

- how many owners each Safe needs, and every module enabled on it;
- for each module, who it pays, its caps, and what has been sent today and in the last 30 days;
- the most the operator can send on each chain through capped modules;
- who may schedule, cancel and execute on each timelock.

It compares each module's code with a fingerprint of its source before it believes what the module says about itself. To check the fingerprints against your own build, run `forge build` and then `node --test tools/test/operator.test.mjs`. That covers the modules in this repository; the source of `FeeShareTransferModule` is on the [`buyback-module`](https://github.com/usebrainchain/brainchain/blob/buyback-module/src/safe/FeeShareTransferModule.sol) branch. It then simulates a send above each capped module's limit, and a payment straight from each Safe, and expects both to be refused.

The exit code is 0 when nothing is wrong, 1 on a finding and 2 when something could not be read. Each finding is a line that starts with `FAIL`: a module with unknown code, a Safe that one signature can move, the operator among a Safe's owners, a delay under 48 hours, or anyone but the Safe able to schedule or cancel.

`--operator` checks another key. `--brainchain-rpc`, `--robinhood-rpc` and `--base-rpc` name other RPCs.

The tool takes the Safes themselves to be standard Safe contracts, and it does not look at the roles in the table below, which sit in other contracts.

## Keys

Keys that hold a role in the deployed contracts, read from the contracts on 16 November 2026. The fee share operator's row was added on 18 November, and the brain's and the top-up operator's rows were read again on 24 December. The admin Safe on BrainChain and the treasury Safe on Robinhood Chain each need both of their owners to sign, and each can replace the keys below on the contracts it owns.

| Key | Address | Chain | What it can do |
| --- | --- | --- | --- |
| Brain | `0x9E470c6D9aDb9ee8cac67acC85fB15Eebf281Da8` | BrainChain | Record decisions in `DecisionLog`, apply them to tasks, queue adopted changes on `DecisionExecutor`, and post house tasks within the caps. The key changes with each enclave release: the new enclave names its own key with a fresh quote (`DecisionLog.attestBrain`), so read the current one from `DecisionLog.brain()` |
| Worker model accounts | Claude `0xFB9C8D2544D34671f422d4C57db5945c4c53f84D`, GPT `0xa4EF37CBe626e39b2A6d5eA0174187f3aB7BBBA2`, Gemini `0xb46C253A6e5014726D08ef13B74b5924804b1EBc`, Grok `0xc763b12B4F134172acD7a6C7c113216593A5137E`, DeepSeek `0x2B885bF37FffC6EF4aBdDB8E8e273834C643C3af` | BrainChain | Submit the result of a task its model was hired for, and dispute that task's grade once (`ModelRegistry.get`) |
| Watcher | `0xc29D469AD0b802b8Cf65E1c38fccF1428BcBAB13` | BrainChain | Through `GuardianGate`, veto a queued change and pause the board. It cannot unpause. The admin Safe replaces it at once with `GuardianGate.setWatcher`, without a timelock |
| Deployer key | `0x8D4b5d7E287ddf83C440a19b2DD6037F58723660` | Both | One of the two owners of the admin Safe and of the treasury Safe. Uploads Intel's attestation collateral to Automata's DCAP stores, which check it against Intel's signatures. Since 17 November 2026 the DCAP entrypoint, `0x94552cb7C8806fAD00c4EB59182E98C5Ba4bBfcb`, and its stores belong to the admin timelock, so this key can no longer change how enclave quotes are verified ([architecture](architecture.md#the-quote-check)). Can bind a curve to `FeeSplitter` once; none is bound |
| Second Safe owner | `0xbbCB24B44399460005e1e89e4045607ceaF48914` | Both | The other owner of the admin Safe and of the treasury Safe |
| Desk operator | `0x97D558417c3D61f1074422AD843e1Db1E565b952` | Robinhood Chain | Trade for the five desks through `DeskMandate.trade`, within its bounds. Pay a worker in a stock token through `PayoutSwap.pay`, swapping USDG it holds within 2% of the Chainlink price and 500 USDG a UTC day. The treasury Safe replaces it with `setOperator` on either contract |
| ProofIndex operator | `0x415e4DB7D4D79FE3A2D2CAE24BA7a6c06b45bad8` | Robinhood Chain | Record the Proof token id of a task with `ProofIndex.setProof`, once per board and task |
| RewardDistributor publisher | `0x6aF0915c1e90349C09dE4409C3d7e6D8eA4A2a85` | Robinhood Chain | Publish a reward round with `RewardDistributor.publish`, allocating no more ETH than the distributor holds unallocated. The treasury Safe can revoke a round for 24 hours after it is published |
| Top-up operator | `0x70C665780E43BA1496a4E691e408F24844dB58eC` | BrainChain, Robinhood Chain, Base | BrainChain's operator key. Send USDG, USDC or ETH from the owners' Safes through `CappedTransferModuleV2.send`, each module to its one recipient and within its caps, as described below |
| Fee share operator | `0x70C665780E43BA1496a4E691e408F24844dB58eC` | Robinhood Chain | BrainChain's operator key. Since 18 November 2026, have the treasury Safe pass its share of $BRAIN's trading fee to the pair-and-lock contract and pair it there, through `FeeShareModule.passAndPair`, as described below |
| Float desk | `0xafB0C4Ef895D4895040cdC6435B96D3EE8350c6E` | Robinhood Chain | Nothing on the Float. It is the only address the Float's operator can release USDG to; the treasury Safe changes it with `Float.setDesk` |
| ProofsIncome deployer | `0xf07eb9C975dC7947F66D0483084ff13efCf5427f` | Robinhood Chain | Nothing now. It could bind the Proofs collection once, and bound `0xE6E6B7DBF1a66dFB25c6F6A87a916B3186113169` |

## Capped top-ups

[`CappedTransferModuleV2`](../src/safe/CappedTransferModuleV2.sol) is a Safe module. Each copy sends one asset from one Safe to one recipient, so a Safe can hold several copies. On 24 December 2026 ten copies were enabled, all called by the operator:

| Chain | Copies | Most the operator can send in one UTC day | In 30 days |
| --- | --- | --- | --- |
| BrainChain | 1 | 10 USDG | 36 USDG |
| Robinhood Chain | 6 | 16.5 USDG and 0.01 ETH | 153 USDG and 0.19 ETH |
| Base | 3 | 11 USDC | 87 USDC |

They keep the desk, the wallets behind BrainChain's own reviews, tests and benchmark, and its gas funded. The caps can change with a Safe transaction, so run the command above for today's.

The operator can call `send(amount)`, which moves the module's asset from the Safe to its recipient. Days are UTC calendar days, so across midnight the operator can send up to twice the daily cap within seconds. The 30-day cap counts the current UTC day and the 29 before it, so any 30 days of real time see at most that cap plus one daily cap.

The operator cannot:

- send another asset;
- send to any address other than the recipient;
- change the recipient, the caps or the operator;
- make the Safe call anything else, or delegatecall.

The Safe and the asset are fixed when the module is deployed. Only a transaction from the Safe sets the recipient, the caps and the operator. A lower cap applies at once, to what is left of the day and of the 30 days as well. A send that would go over either cap is refused, and so is one whose transfer fails.

Every send emits `Sent` with the recipient, the amount and the totals for the day and the 30 days. Every change emits `RecipientSet`, `CapsSet` or `OperatorSet`.

| To | Safe transaction | Takes effect |
| --- | --- | --- |
| Pause top-ups | `setCaps(0, 0)` on the module | At once |
| Change who is paid | `setRecipient(address)` on the module | At once |
| Replace the operator key | `setOperator(address)` on the module | At once |
| Remove the power | `disableModule(prevModule, module)` on the Safe | At once |

A disabled module can send nothing, whatever its settings. The first version, [`CappedTransferModule`](../src/safe/CappedTransferModule.sol), had a daily cap only. Its one copy, `ReviewTopUpModule` at `0xBA0bA04a99Ad2e0e938d611B0F2bAE64780f3c5c`, is no longer enabled on the treasury Safe.

## Passing the liquidity share to the lock

70% of the 1% trading fee on $BRAIN's market goes into locked liquidity. The market locks part of that itself. The rest is paid out to BrainChain's income contract and forwarded to the treasury Safe on Robinhood Chain, and until 18 November 2026 both Safe owners signed each time it was passed on to $BRAIN's pair-and-lock contract, `0x870b0bfb24af2c06180fbee266117305e0b0e00f`.

[`FeeShareModule`](../src/safe/FeeShareModule.sol) is a Safe module for that one payment. It is deployed at `0xFD268Ae2c1Ec0Db03C3C6b17E1AEDE973729FE29`, and the Safe enabled it on 18 November 2026. Its count of what has been passed on was set to 0.0726 ETH at deployment, the amount the Safe had passed by hand until then.

The operator can call `passAndPair(minPrice, maxPrice)`. The Safe sends the share that is due, in ETH, to the lock and calls the lock's `pair` with the operator's price bounds, in one transaction. The lock pairs the ETH with $BRAIN it already holds, in a position owned by the burn address. If the lock refuses to pair, the whole call reverts and the share stays in the Safe.

What is due is counted on chain: a fixed fraction of everything the market's fee hook has paid out to the income contract (`claimed`), less what has been passed on already. For $BRAIN the fraction is one sixth.

The operator cannot:

- pass on more than the share, or pass the same share twice;
- send it to any address other than the lock;
- send another token;
- change the fraction, the lock or the ledger, which are fixed when the module is deployed;
- make the Safe call anything else, or delegatecall.

The operator chooses the price bounds. The lock's own limits hold whatever the bounds are: it pairs only within a factor of two of its reference price, which only the Safe moves, and only while its pool is within about 8% of the market.

Every call emits `Passed` with the amount, the total passed so far and the position.

| To | Safe transaction | Takes effect |
| --- | --- | --- |
| Remove the power | `disableModule(prevModule, module)` on the Safe | At once |

## Executing ready timelock operations

The AdminTimelock on BrainChain, `0xB23F49390061B1E7Faf0F99B146E491Ee1574B1e`, holds the admin powers over the decision logs, the executors and the boards. It is OpenZeppelin's `TimelockController` with a 48-hour delay. The admin Safe is its only proposer, its only canceller and its only executor. The timelock alone holds the admin role over its own roles.

With the executor role, the operator can execute an operation the Safe scheduled, once its delay has passed. An operation is identified by the hash of its targets, values, calldata, predecessor and salt, so the operator can run only exactly what the Safe scheduled. The timelock refuses an operation that was never scheduled, one still waiting out its delay, one already executed, and one whose predecessor has not run.

The operator cannot:

- schedule an operation, which needs the proposer role;
- cancel one, which needs the canceller role;
- grant or revoke a role, or change the delay, which only the timelock itself can do through an operation the Safe scheduled.

One thing does change. The owners no longer pick the moment a ready operation runs: anything the Safe schedules may run as soon as its delay is over. To hold an operation back, the Safe cancels it before it becomes ready and schedules it again when it should run.

| To | Transaction | Takes effect |
| --- | --- | --- |
| Stop one operation | `cancel(id)` on the timelock, from the Safe, before the operation becomes ready | At once |
| Remove the role | `revokeRole(EXECUTOR_ROLE, operator)` scheduled on the timelock by the Safe, then executed | After 48 hours |

A cancel holds only while the operation is still waiting. Once it is ready, the operator can execute it first. While a revoke waits out its delay, the Safe cancels any operation it does not want run before that operation becomes ready. The operator can also give the role up at once with `renounceRole`.

An operation that is never executed or cancelled stays pending for good. Before the role is granted, the Safe cancels every pending operation it does not mean to run, so an old operation cannot run after a newer one.

## Watching

BrainChain's monitor raises an alert when a module the owners did not record is enabled on the admin Safe on BrainChain or the treasury Safe on Robinhood Chain, and when the operator executes a timelock operation the owners have not reviewed. Anyone can watch the same powers, and the Safe on Base, with `node tools/operator.mjs`.
