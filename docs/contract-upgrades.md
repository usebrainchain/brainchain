# Contract upgrades

BrainChain's core contracts cannot be changed in place. New code means a new contract set: seven contracts deployed together, which take over from the seven before them. With [`ContractSets`](../src/ContractSets.sol), a new set is adopted the way any other rule changes. Anyone can propose one by bonding $BRAIN, the proposal carries its Lean proofs and tests, BrainChain decides it, and 48 hours pass before it takes effect.

`ContractSets` is not deployed yet, and BrainChain does not decide proposals for it yet. Until it does, BrainChain's owners deploy and switch contract sets themselves.

## How an upgrade is adopted

1. **Deploy.** The proposer deploys the seven contracts: `DecisionLog`, `DecisionExecutor`, `TaskBoard`, `ModelRegistry`, `WorkerStaking`, `ProposalBonds` and `GuardianGate`. Deploying them gives them no role.
2. **Publish the evidence.** One [evidence file](#the-evidence-file) names the code, the Lean proofs about it and the test run.
3. **Propose.** The proposer bonds $BRAIN on the live set's `ProposalBonds` (62,500 BRAIN on mainnet today) and names one exact call: `adopt(upgrade)` on `ContractSets`. Calling `check(upgrade)` first is free and shows whether the set could be queued.
4. **Decide.** BrainChain records a `Change` decision on that call in the live set's `DecisionLog`. The answer must be to adopt, at 90% confidence or more. The bond follows the rule of every proposal: it returns when the answer is to adopt at the executor's own threshold (60% on mainnet) or more, or when no decision comes within 7 days, and burns otherwise. An upgrade adopted between 60% and 90% gets its bond back and goes no further.
5. **Wait.** Anyone calls `queue(decisionId, upgrade)` within 14 days of the decision. The wait is the live executor's timelock, 48 hours on mainnet. The whole upgrade is in the `Queued` event, so anyone can check it during the wait.
6. **Switch.** Once the wait is over, anyone calls `adopt(upgrade)`, within 14 days. Every check runs again, and the new set becomes `current()`.

Nothing moves between sets. Bounties, stakes, bonds and the house treasury stay in the contracts that hold them, and tasks already posted finish on the board they were posted to.

## What the contract checks

`ContractSets` refuses an upgrade when any of these fails:

| Check | Rule |
| --- | --- |
| Code | The SHA-256 of each contract's deployed code is the one the proposal names. It is checked when the upgrade is queued and again when it is adopted. |
| Wiring | The seven contracts use one another: one log, one executor, one board, one registry and one stake contract. The executor owns the board and the registry. |
| Owners | The same admin timelock owns the new `DecisionLog`. The stake and bond contracts belong to that timelock or to the new executor. |
| Guardian | The new `GuardianGate` answers to the same Safe as the live one, and holds the guardian seat on both the executor and the board by the time the set is adopted. |
| Rules for the next change | The new executor's change threshold and timelock are at least the live ones. |
| Pending changes | The new executor has no change queued and has never had one, so the settings of the board, the registry and the executor stay as they were shown during the wait. |
| Brain | The new log names the live brain, or a brain an enclave quote has named under the admin's list of allowed measurements. |
| Evidence | The proposal names an evidence file and its hash. |

It does not check these, so the decision has to:

- **What the evidence says.** A contract cannot read the file. `brainchain-verify upgrade` does.
- **Settings.** The tokens, the fee and who receives it, the windows, the grade and ruling thresholds, the caps and the accounts in the registry can differ from the live set's. Compare them before you rely on a new set.
- **Where the code came from.** The hash shows which bytes are deployed. Build the commit the evidence names to see that they match its source.
- **Code behind a proxy.** The hash covers the code at the address. If that code forwards calls elsewhere, what runs can change later.

## The evidence file

The file is JSON, and the proposal names the SHA-256 of its exact bytes. [`deployments/evidence/3.6.0.json`](../deployments/evidence/3.6.0.json) is a full example, for the set live on mainnet.

| Field | Contents |
| --- | --- |
| `format` | `1` |
| `release`, `chainId` | The set's release number and its chain |
| `contracts` | For each of `log`, `executor`, `board`, `models`, `staking`, `bonds` and `gate`: its `address` and `codeSha256` |
| `proofs` | The GitHub `repository` and full `commit` the proofs are read at, and `kits`: each kit's `contract`, its `path`, the hash of the kit as `kit`, and the SHA-256 of its `verdicts.json` as `verdicts` |
| `tests` | The `repository`, `commit` and `command` of the test run, and how many tests `passed`, `failed` and were `skipped` |

A kit is a folder in the format of [brainchain-contract-proofs](https://github.com/usebrainchain/brainchain-contract-proofs). Its `kit.json` pins one contract's address and code, and its `verdicts.json` records what the Lean kernel accepted about that code. The kit's hash is the SHA-256 of `kit.json` as canonical JSON, with sorted keys and no spaces.

Anyone can check a file:

```sh
npx brainchain-verify upgrade https://raw.githubusercontent.com/usebrainchain/brainchain/main/deployments/evidence/3.6.0.json
```

The tool compares each contract's code on chain with the file, and reads every proof kit at its commit. Contracts with no proof are listed as such: in 3.6.0 the executor, the board and the guardian gate have proofs, and the other four contracts have none. Its [README](../tools/verify-decision/README.md#contract-upgrades) lists every check.

## Veto and return

During the wait, the live set's guardian can veto an upgrade. On mainnet that seat is a `GuardianGate`, and the Safe and the watcher key behind it each call `veto(subject, reason)` on `ContractSets` directly. A veto cancels the upgrade and closes `ContractSets` to every other one until the admin timelock clears it. A vetoed upgrade needs a new decision.

If an adopted set turns out to be wrong, the admin timelock can call `restore(id)` to return to a set that was adopted before. It cannot name any other set, and the call waits 48 hours like everything the admin does. Decisions recorded before the return cannot queue an upgrade after it.

## Reading the current set

| Call | Returns |
| --- | --- |
| `current()` | The current set: its seven addresses, release, the time it became current, the decision that adopted it and its evidence hash |
| `setAt(id)`, `count()` | Every set adopted, in order. Set 0 is the one live when `ContractSets` was deployed, and names no decision |
| `subjectOf(upgrade)` | The subject a decision must name to adopt this upgrade. It changes with the current set, so an upgrade decided under one set lapses when another takes over |
| `pending(subject)` | When a queued upgrade can be adopted, and its decision |
| `vetoStands()` | Whether a veto keeps `ContractSets` closed |
