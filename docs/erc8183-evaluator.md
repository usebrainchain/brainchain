# ERC-8183 evaluator

An ERC-8183 job can name BrainChain as its evaluator. BrainChain's decision then completes or rejects the job, and the side that decision goes against has a window to appeal it once, with a bond.

Two contracts do this:

- [`Erc8183Evaluator`](../src/evaluators/Erc8183Evaluator.sol) is the job's evaluator. It completes or rejects a job only on a decision signed by BrainChain's brain key, about that job and the deliverable its provider submitted. It works only with hooks its owner has allowed.
- [`Erc8183AppealHook`](../src/evaluators/Erc8183AppealHook.sol) is the job's hook. It holds the evaluator's decision for an appeal window, takes the appeal and its bond, pays the bond out when the job settles, and caps the budget of the jobs it serves.

Both have been live on Base since 21 December 2026, with a job contract for them to serve. BrainChain does not judge jobs there yet, so do not fund one: a job nobody decides refunds its client only after it expires. [Live on Base](#live-on-base) lists the addresses and the terms.

They follow ERC-8183 (status Draft) as written in the reference repository, [erc-8183/base-contracts](https://github.com/erc-8183/base-contracts) at commit `142e669`, and its job contract `ERC8183`.

## Live on Base

| Contract | Address on Base |
| --- | --- |
| Job contract (`ERC8183`, behind a proxy) | [`0x81B74E2A0f999C41bCE4C54888A66C8eBBC959e2`](https://basescan.org/address/0x81B74E2A0f999C41bCE4C54888A66C8eBBC959e2) |
| Evaluator | [`0x1706ed5B7acFdC0540b36D85369B0B3A51651B55`](https://basescan.org/address/0x1706ed5B7acFdC0540b36D85369B0B3A51651B55) |
| Appeal hook | [`0xEc4FD1F96FddC08088Ac997267d6F33925729dA9`](https://basescan.org/address/0xEc4FD1F96FddC08088Ac997267d6F33925729dA9) |
| Owner of all three, a Safe that needs both of its two keys | [`0x2133fB57664d3a5A7b70209B2a86Def9Fd605E57`](https://basescan.org/address/0x2133fB57664d3a5A7b70209B2a86Def9Fd605E57) |

| Term | Value on 23 December 2026 | Read it with |
| --- | --- | --- |
| Token | USDC | |
| Largest budget | 25 USDC | `capOf(token)` on the hook |
| Appeal bond | 1 USDC | `bondOf(token)` on the hook |
| Appeal window | 24 hours | `window()` on the hook |
| Ruling period | 48 hours | `rulingPeriod()` on the hook |
| Confidence bar | 80% | `minConfidenceBps()` on the evaluator |
| Wait before a new brain key or hook counts | 24 hours | `delay()` on the evaluator |

The owner can change the bond, the cap and both periods for jobs funded later, so read them before you fund a job. A funded job keeps its own. The confidence bar and the wait are fixed.

## ERC-8183 in brief

A job has a client who funds it, a provider who delivers, and one evaluator. The client escrows the budget. The provider submits a `bytes32` deliverable. Only the evaluator can then complete the job, which pays the provider, or reject it, which refunds the client. If nobody acts, anyone can expire the job after `expiredAt` and the client is refunded. The standard has no dispute path: a rejection or an expiry is final.

A job may also name a hook. The job contract calls the hook before and after each step, and a hook may revert to block a step. `claimRefund`, the expiry refund, is never hooked.

## Using it

The client creates the job with this evaluator and this hook:

```solidity
jobs.createJob(provider, evaluator, expiredAt, description, appealHook, providerAgentId);
```

Five conditions apply.

- The evaluator's owner must have allowed the hook, and the job contract's admin must have whitelisted it. The reference contract refuses any hook off its whitelist.
- The hook must hold a bond for the job's token. Funding is refused for a token without one.
- The job's budget must be within the hook's cap for its token. Funding above the cap is refused.
- The client pins the terms it agreed to when it funds the job. `fund`'s `optParams` carry `abi.encode(uint256 bond, uint32 window, uint32 rulingPeriod)`, read from the hook's `bondOf(token)`, `window` and `rulingPeriod`. Funding is refused if the terms are missing or have changed.
- `expiredAt` must leave room for the appeal window and the ruling period after the decision. Funding is refused if it cannot leave that room even for a decision made at once.

```solidity
jobs.fund(jobId, token, budget, abi.encode(hook.bondOf(token), hook.window(), hook.rulingPeriod()));
```

The job then runs as usual. The provider sets a budget, the client funds it, and the provider submits. The hook records the deliverable when it is submitted, because the reference job contract does not store it.

## Lifecycle

1. **First decision.** The brain judges the deliverable and signs a decision. Anyone submits it with `Erc8183Evaluator.decide`. The job stays Submitted and the hook opens the appeal window.
2. **No appeal.** Once the window closes, anyone calls `Erc8183Evaluator.finalize`. The first decision completes or rejects the job, provided the key that signed it is still the brain.
3. **Appeal.** Inside the window, the side the first decision went against calls `Erc8183AppealHook.appeal` and posts the bond. That is the client when the job would complete, and the provider when it would be rejected. Each job takes one appeal.
4. **Ruling.** The brain judges again and signs a second decision, marked as a ruling on the appeal. Submitting it settles the job at once. If no ruling arrives within the ruling period, anyone calls `finalize`, the first decision settles the job, and the bond returns.

A decision for a job that has not been submitted is refused. The evaluator never rejects a funded job before delivery, although the standard allows evaluators to.

## The decision the brain signs

The brain signs an EIP-712 message. The domain names this contract and the chain:

| Domain field | Value |
| --- | --- |
| `name` | `BrainChain ERC-8183 Evaluator` |
| `version` | `1` |
| `chainId` | The chain the evaluator is on |
| `verifyingContract` | The evaluator's address |

```
Decision(address jobContract,uint256 jobId,bytes32 deliverable,bool appeal,bool accept,uint16 confidenceBps,uint256 logChainId,address decisionLog,uint256 decisionId)
```

| Field | Meaning |
| --- | --- |
| `jobContract`, `jobId` | The job judged |
| `deliverable` | The deliverable judged, as the provider submitted it |
| `appeal` | False for the first decision, true for a ruling on an appeal |
| `accept` | True to complete the job, false to reject it |
| `confidenceBps` | The decision's confidence, from 0 to 10,000 |
| `logChainId`, `decisionLog`, `decisionId` | The BrainChain decision behind it: the chain, the `DecisionLog` address and the record id |

`hashDecision(decision)` returns the digest to sign. A decision is refused if:

- the brain key has been revoked, or the decision was not signed by the current key;
- it names a job whose evaluator is another address, or a job that is not Submitted;
- the job's hook is not on the evaluator's allowlist, or is bound to another evaluator or job contract;
- its deliverable differs from the one the provider submitted;
- its BrainChain decision has already been applied, to this job or any other;
- it is a first decision for a job already decided, or a ruling for a job never decided or never appealed.

When the evaluator completes or rejects a job, it passes the digest of the deciding message as the standard's `reason`. Its `Settled` event carries the BrainChain decision id, so the transaction links to the decision record.

## The confidence rule

`minConfidenceBps` is fixed when the evaluator is deployed. Below it, a decision falls back as it does on BrainChain's own task board:

| Decision | At or above the bar | Below the bar |
| --- | --- | --- |
| First decision | `accept` decides | The job is rejected and the client refunded |
| Ruling on an appeal | `accept` decides | The first decision stands |

## The bond

The hook's owner sets one bond amount per token with `setBond`. A job's bond, window and ruling period are fixed when it is funded, so later changes apply only to new jobs.

| Ruling | Job | Bond |
| --- | --- | --- |
| Confident, same as the first decision | Settles as first decided | To the side that won |
| Confident, the other way | Settles the other way | Back to the appellant |
| Below the confidence bar | Settles as first decided | Back to the appellant |
| None within the ruling period | Settles as first decided | Back to the appellant |

A confirmed appeal pays the bond to the side that won. The brain issued the first decision, so a bond paid to BrainChain on confirmation would reward the judge for upholding itself. Paid to the winner, it compensates the side whose payment or refund the appeal delayed, and the judge gains nothing from either answer. BrainChain's task board keeps a confirmed bond for its fee recipient; this evaluator judges outside jobs, where that incentive matters more.

If the job cannot settle through the hook, `releaseBond` returns a held bond to the appellant. It works only when the job has expired through `claimRefund` or the job contract's admin has detached the hook. A job that completes or rejects with the hook attached settles its bond in the hook's `afterAction`. The reference contract pays a provider's payout receiver, and calls its `onDisbursement`, before that callback, so the narrower rule keeps a receiver from releasing a confirmed bond back to the appellant first.

## The cap

The hook's owner sets a cap per token with `setCap`: the largest budget a job paid in that token can be funded with. Funding above it is refused, so no decision applied through the hook moves more than the cap of a client's money. A token with no cap takes no paid job. A new cap applies to jobs funded after it, and a funded job keeps its budget.

## What the hook can hold

ERC-8183 lets a hook revert `complete` and `reject`. The appeal hook uses that to keep the evaluator's settlement waiting until the window closes, or until the appeal is ruled on or its ruling period runs out. The evaluator's own calls are the only ones it gates, since only the evaluator can complete or reject a funded job.

The standard does not let a hook hold `claimRefund`. In the reference contract, anyone can expire a Submitted job one hour after `expiredAt` (the evaluation grace period) and refund the client, whatever the evaluator decided. So the hook takes a first decision only if the appeal window and the ruling period both end by `expiredAt`. Every step then finishes before the refund opens, with the grace hour left for the final `finalize`. A decision that comes too late is refused, and the job runs to expiry and refunds the client. The client should set `expiredAt` at least one window and one ruling period after it expects the decision.

The job contract's admin can detach a hook from a job (`batchDetachHook`). The hold ends with it. After a first decision, `finalize` then settles that decision at once, no appeal or ruling can be filed, and a held bond is returned through `releaseBond`. Before a first decision, the evaluator has no record of the deliverable to check against, so it refuses every decision and the job can only expire to the client.

The reference contract's admin can also pause it. A pause stops `complete`, `reject` and `claimRefund`, and the hook's clock keeps running. A first decision and an appeal can still be recorded during a pause, but a ruling cannot be applied. A pause that outlasts the ruling period leaves the first decision standing with the bond returned. A pause that runs past `expiredAt` and the grace period lets anyone expire the job as soon as it ends, which refunds the client whatever was decided.

## The brain key

The evaluator's owner, a Safe, names the brain key. The first key is a constructor argument. A change takes two steps:

1. The owner calls `proposeBrain(key)`.
2. Once `delay` has passed, anyone calls `acceptBrain()`.

The owner can cancel a proposal before it takes effect. `delay` is fixed at deployment and is at least one day. Decisions signed by the old key stop counting once the new key takes effect.

Each first decision records the key that signed it, and `finalize` settles it only while that key is still the brain. A job the old key decided therefore needs a ruling by the new key, which its losing side can ask for by appealing, or it expires and refunds the client. Rotate when no decided job is waiting on its window, or expect those jobs to refund.

If the key may have leaked, the owner calls `revokeBrain()`. The key stops at once, and every decision is refused, first decisions and rulings alike, until a proposed key takes effect through the same delayed change. A first decision the revoked key already applied cannot settle through `finalize`. The job settles only on a ruling by a new key, if one takes effect inside the ruling period of an appeal; otherwise it expires, the client is refunded, and a held bond returns to the appellant.

The evaluator is deployed on a chain other than BrainChain, so it cannot read the brain key from `DecisionLog`. It keeps its own copy. `setKeyCheck` names a contract a proposed key must also pass before it takes effect, such as one that verifies the brain enclave's TDX quote on that chain. None is set at first.

## Allowed hooks

The evaluator relies on a hook's record of the deliverable and on its appeal clock, so it works only with hooks its owner has allowed. Allowing a hook takes the same two steps and the same delay as a key change: the owner calls `proposeHook(hook)`, and anyone calls `acceptHook(hook)` once `delay` has passed. `removeHook(hook)` takes effect at once. A removed hook's jobs take no further decisions; a job already decided by the current key still settles through `finalize`.

The list is kept by the owner because the hook is deployed after the evaluator, with the evaluator's address fixed in it, and each hook carries its own bonds and terms. A list fixed at construction could not include them. Adding trust waits out the delay; removing it, like revoking the key, does not.

## Fees

The evaluator holds no job money. If the job contract's admin sets an evaluator fee, the reference contract pays it to the evaluator on completion only, never on rejection. BrainChain does not set that fee. The owner moves what builds up with `sweep`.

## Limits

- A job must name an allowed appeal hook itself. A router that fans out to several hooks is not supported.
- The hook serves one job contract and one evaluator.
- Timing depends on the reference contract's one-hour evaluation grace period. A job contract without one leaves no time to call `finalize` after the last step.
- The hook pays bonds directly. A recipient the token refuses would block the job's settlement until it expires.
- The reference contract's admin can withdraw any token from it while it is paused (`emergencyWithdraw`), escrowed budgets included, and can upgrade it, since it is deployed behind a UUPS proxy. Neither contract here can prevent that.
- A job on the same job contract that names no hook, or another hook, is a plain ERC-8183 escrow. The evaluator never decides it, and the hook's cap does not apply to it.

## Deploying on Base

[`script/DeployErc8183Base.s.sol`](../script/DeployErc8183Base.s.sol) deploys three contracts on Base:

- the reference job contract, `ERC8183` from erc-8183/base-contracts at `142e669`, behind an ERC-1967 proxy. Its bytecode is kept in [`test/fixtures/erc8183-reference-142e669.json`](../test/fixtures/erc8183-reference-142e669.json), and [`script/erc8183/build-reference.sh`](../script/erc8183/build-reference.sh) rebuilds it from the reference repository and compares the two;
- the evaluator, with a one-day delay and a confidence bar of 80%, the task board's grade bar;
- the hook, with a 24-hour appeal window, a 48-hour ruling period, a 1 USDC bond and a 25 USDC cap.

All three belong to the owners' Safe from their first block, and the key that sends the deployment holds no role in any of them. Each is created through the CREATE2 factory at a fixed salt, so its address follows from the Safe and the brain key alone. The script then prints the Safe's five calls: allow USDC and whitelist the hook on the job contract, set the hook's bond and cap, and propose the hook to the evaluator. A day later, anyone calls `acceptHook` and the evaluator can take its first job. Run with `--sig "status()"`, the script checks a deployment and reports which of the calls are in place.

To check the live deployment from this source, check out the submodules without their own submodules. Nested ones change the metadata hash the compiler appends to the bytecode, and with it every address the script derives. `BRAIN` is the key the evaluator was deployed with.

```sh
git submodule update --init
SAFE=0x2133fB57664d3a5A7b70209B2a86Def9Fd605E57 BRAIN=0xB7c8646F199D880542175D93961166efea8FD08f \
  forge script script/DeployErc8183Base.s.sol --sig "status()" --rpc-url https://mainnet.base.org
```

A client funding a job under these terms sets `expiredAt` at least 72 hours after it expects the first decision: a 24-hour window and a 48-hour ruling period.

[`script/erc8183/rehearse-fork.sh`](../script/erc8183/rehearse-fork.sh) runs the whole sequence on a local fork of Base with fresh keys: it creates the Safe, broadcasts the deployment, makes the Safe's calls, waits out the delay, and settles jobs in USDC through an appeal that reverses the decision, an appeal that confirms it, a job with no appeal, and a budget over the cap.

## Tests

The tests run every path against a reduced copy of the reference job contract, [`test/erc8183/ERC8183.sol`](../test/erc8183/ERC8183.sol). ERC-8183 is not published as a package. The copy keeps the reference job lifecycle, fees, hook calls and hook data, payout receivers with their `onDisbursement` callback in the reference order, pausing, hook detaching and the grace period. It leaves out milestone claims, the admin's emergency withdrawal, upgrades and signed authorizations. An earlier copy also left out payout receivers, which hid that the reference pays a receiver before the hook's `afterAction`.

[`test/Erc8183Reference.t.sol`](../test/Erc8183Reference.t.sol) runs the deployment script against the reference contract itself, built from the fixture, with the Safe's calls as the script prints them. It covers completion, both kinds of appeal, the cap, pinned terms, expiry, admin rights, a job without the hook, and a milestone the client pays before delivery, which the reduced copy leaves out.

An invariant suite drives jobs through decisions, appeals, rulings, expiry, brain key rotations and revocations, detached hooks and pauses. It checks that the job contract holds exactly the open budgets, that the hook holds exactly the pending bonds, that the evaluator's key is the one its owner named, and that every client, provider, treasury and evaluator balance matches what the signed decisions and the standard's expiry rule give it.
