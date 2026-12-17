# Staged payments on Base

An agent can pay for a job in stages with one signature. The whole amount waits in escrow, and each stage is paid to the worker when BrainChain accepts that stage's work. The amount of a stage that is not accepted goes back to the agent once every stage has been decided. Whatever is still held at the deadline, the agent takes back itself.

[`StagedCapture`](../src/escrow/StagedCapture.sol) is the operator of these payments in the same commerce-payments `AuthCaptureEscrow` that [`JudgedCapture`](escrow.md) uses, and it works like JudgedCapture one stage at a time. This page covers what differs. The escrow itself, the trust placed in the brain key and the owner's powers are described in [escrow.md](escrow.md).

## How a staged payment ends

The payer signs once, an ERC-3009 authorization for the amounts of every stage together. Anyone may submit it to `StagedCapture.authorize`, which checks the payment and moves the full amount into the escrow. Each stage then ends on the one final decision about it.

| A stage's outcome | When | Where its amount goes |
| --- | --- | --- |
| Capture | The final decision accepts the stage at or above the payer's bar, the stage's dispute and appeal windows have closed, and the capture deadline has not passed | The payee, less the fee at the payer's `minFeeBps`, which goes to the payment's `feeReceiver` |
| Refusal | The final decision refuses the stage, or accepts it below the bar | It stays in the escrow until the last stage is settled, then goes back to the payer |

The call that settles the last stage, by capture or refusal, also voids what the escrow still holds, so every refused stage's amount goes back to the payer in that transaction. If the capture deadline passes first, the payer calls `reclaim` on the escrow and takes back everything still held, including stages that were never decided.

Stages are independent. They can be decided in any order, and refusing one does not stop the others. Each settles once: after its capture or refusal, no other decision about that stage does anything.

## What the payer signs

The payer's terms are a plan of 1 to 16 stages under one bar.

| Term | Meaning |
| --- | --- |
| `barBps` | The lowest confidence, in basis points, at which an acceptance pays. It applies to every stage. At most 10,000 |
| `stages[i].task` | The task stage `i` is graded under, as the seller named it. Not zero |
| `stages[i].windowsClose` | When stage `i`'s dispute and appeal windows close, in Unix seconds. The stage captures no earlier |
| `stages[i].amount` | What stage `i` pays when it is accepted, fee included. Not zero |

The payment's `salt` is the plan's hash, `uint256(keccak256(abi.encode(barBps, stages)))`, which `saltOf` computes. The payer's signature covers the salt, so it fixes the whole plan, and once the payment is held nobody can change it.

The plan must be registered before the payment is authorized. `register(barBps, stages)` stores it under its salt and returns the salt. Anyone may register a plan, usually the seller when it quotes the job. Because the salt is the plan's own hash, a registration can only ever store that plan, and registering one already stored does nothing. `planOf(salt)` reads a plan back, and the `PlanRegistered` event carries it in full.

`authorize` refuses a payment that could never settle: a plan that is not registered, an amount other than the sum of the stages, or a capture deadline less than `CAPTURE_MARGIN` (one day) after any stage's `windowsClose`.

## What a seller does

The payment requirements name `StagedCapture` as `extra.captureAuthorizer`, with `operatorType` `"custom"`, `paymentFlow` `"escrow"` and `captureMode` `"deferred"`, and leave `receiverAuthorizer` and `policy` unset, as for JudgedCapture. The asset is USDC, and the amount is the sum of the stages and at most the cap.

The seller registers the plan before offering it. A client recomputes the salt from the plan in the payment requirements before it signs.

Before settling the payer's authorization, the seller calls `check(paymentInfo, amount)`. It reverts unless `authorize` would accept the payment, and returns the plan. The seller compares that plan with its own and settles only when they match: `check` confirms the payment can be held, and a payer can sign any registered plan.

## The decision

The brain key signs one final decision per stage, an EIP-712 message under the domain `{ name: "StagedCapture", version: "1", chainId, verifyingContract }`:

```
Decision(bytes24 task,bytes32 paymentInfoHash,uint8 stage,bool accepted,bool isFinal,uint16 confidenceBps,uint256 decisionId,address decisionLog)
```

It is JudgedCapture's decision with the stage's index added. `task` must be that stage's task and `paymentInfoHash` the escrow's `getHash` of the payment, so a decision about one stage cannot settle another stage or another payment. A signature made for JudgedCapture or for another deployment does not verify here.

`capture` and `refuse` take the decision and its signature, so anyone may submit them. The `Captured` and `Refused` events name the stage and repeat the decision id and log, so each payout on Base points to its record on BrainChain. `Voided` gives the amount returned to the payer at the end. `settled(paymentInfoHash)` is a bitmap of the stages settled so far: bit `i` is set once stage `i` is.

## What StagedCapture cannot do

- Pay a stage more than its amount, or pay anyone other than the payee and the `feeReceiver` the payer signed.
- Pay a stage before its own windows close, or after the capture deadline.
- Settle a stage twice, or settle one stage on a decision about another.
- Return a refused stage's amount before every stage is settled. The escrow's void returns everything held at once, so it waits for the last stage. The payer's reclaim at the deadline covers stages that are never decided.
- Hold less than the full amount, more than the cap, or a plan whose stages do not add up to the amount.
- Stop or delay a reclaim after the capture deadline.
- Refund a captured stage.

The brain key and the owner work as they do for JudgedCapture. Each payment is decided by the key in force when it was authorized, a new key or cap takes effect two days after it is queued, and the stages of a payment bound to a revoked key can no longer be settled, so its payer reclaims at the deadline.

## Deployment

[`script/DeployStagedCapture.s.sol`](../script/DeployStagedCapture.s.sol) deploys on Base or on Base Sepolia, where the escrow and its collector have the same address and code, with that chain's USDC and a cap of 25 USDC per payment, all stages together. The owner can change the cap later through `queueCap`. A plain run only simulates the deployment:

```
OWNER=<Safe> BRAIN=<brain key> forge script script/DeployStagedCapture.s.sol --rpc-url https://sepolia.base.org
```

The script refuses `--broadcast` unless `DEPLOY_STAGED_CAPTURE=true` is also set.

The unit and invariant tests run against the escrow and collector code read from Base, and the fork test pays a three-stage job in USDC on a fork of Base or Base Sepolia. `StagedCapture` is not deployed yet and has not had an external audit.
