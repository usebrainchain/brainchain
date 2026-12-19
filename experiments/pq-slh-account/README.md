# SLH-DSA agent account (local)

## One gas short

On 19 December 2026 we tested what happens when an agent runs out of gas **after the transfer into escrow**.
Across 65 local task cases, the board briefly held five test tokens before the transaction failed.
Every transfer rolled back. The next block accepted the same SLH-DSA authorization with one additional unit of gas.
A further submission with a fresh relayer nonce failed before the account called the verifier.

The most demanding sample succeeded at **11,546,767 gas** and failed at **11,546,766**.
Its receipt charged **11,519,081**. That distinction matters when a relayer sets a gas limit.

[Geth](reports/geth-boundary.json) and [Anvil](reports/anvil-boundary.json) each ran the same 276 new
transactions across 69 signed intents. The [replay guide](lean/geth-replay/README.md#failure-retry-and-duplicate)
covers all five actions, state comparisons and the [fixed-trace Lean proof](lean/geth-replay/TraceBudget.lean).
From this directory, anyone with Go and xz can replay the signed fixtures in Geth and compare the Anvil results.

```sh
bash lean/geth-replay/check.sh
```

To explore the individual transactions offline, render the report with Node.js. The resulting page embeds both
client reports and their checksums. Open it in a browser to compare cases and inspect the transaction hashes.

```sh
node lean/render-retry.mjs > ../one-gas-short.html
```

These are local Cancun executions on a restricted SLH-DSA profile. The 65 posts start from independent copies
of the same grant. The 12M limit remains conditional outside these samples.

## Account and escrow flow

The [local account flow](reports/account.json) mined **12 signed actions**, each with a **12,000,000 gas limit**.
The most expensive action in that flow was the first TaskBoard post at **11,439,857 gas**. A session posted
tasks within its spending caps, a worker signed a receipt, the root revoked a grant and advanced the authorization
epoch, and all 100 test tokens returned to the recipient after the three unfilled tasks were refunded.

In a [separate gas replay](#same-signed-action-at-three-gas-limits), Anvil and Geth each ran the same
**207 signed transactions**. Both recorded a peak of **11,519,081 gas**. The [Geth replay](lean/geth-replay/README.md)
requires Go and xz. The retained inputs let it run without a wallet, Anvil or an RPC endpoint.

The root and session use SLH-DSA-SHA2-192s in FIPS 205 Pure mode. Each action signs a 32-byte intent. The account
accepts a **restricted profile** that refuses signatures requiring more than 3,300 WOTS+ chain steps. The signer
retries with fresh randomness, allowing four attempts in total. Under the uniform model the chance of needing
a retry is about 2.7 × 10^-13.

The separate [boundary study](#step-cap-and-worst-case-bound) estimates a gas limit of **11,674,146** for a post
at the cap. The [Lean results](#machine-checked-proofs) bound successful verifier execution at **11,063,071 gas**
and **3,317 SHA-256 calls** under the stated EVM conditions. For the pinned local account, token and TaskBoard
builds, the [successful post consumption bound](#gas-consumed-by-a-successful-action) is **11,970,304 gas**
including intrinsic gas for canonical calldata and a brief URI of at most 64 bytes. The corresponding budget
including the call forwarding reserve is **11,974,512 gas**.
The claim that a successful post will run the same way at a 12M limit depends on two unproved gas-independence
hypotheses. The four root actions have similar conditions.

All SLH account measurements used local EVM state. No SLH account was deployed to a public chain.
Public-network fees, functional correctness of the verifier and account, and independent cryptographic review
remain open.

## Signed intent

Each action signs `keccak256(abi.encode(INTENT_TYPEHASH, fields))`, a 448-byte encoding of the type hash and
thirteen fields:

| Field | Bound to |
| --- | --- |
| `suite` | `keccak256("SLH-DSA-SHA2-192s")`, the only accepted identifier |
| `context` | hash of the signature context `brainchain.slh-dsa-sha2-192s.local.v1` |
| `chainId` | `block.chainid`; the account runs only on the chain it was deployed to (31337 local or 274630 testnet) |
| `account` | the account address |
| `epoch` | the authorization epoch, which `revokeAll` advances |
| `grant` | the session grant id, zero for the root |
| `keyHash` | Keccak-256 of the signing key |
| `nonce` | the root nonce or the grant's nonce |
| `expiry` | latest block timestamp at which the action may execute |
| `target`, `selector` | the contract and function the account calls |
| `argsHash` | Keccak-256 of the exact call arguments |
| `spendCap` | the most the call may move out of the account |

The signature covers that digest in FIPS 205 Pure mode with the context above. The suite is stored with the root key
and with every grant, and it is part of the signed data. Any other suite reverts before the verifier is called; there
is no fallback to another algorithm, to ECDSA or to `msg.sender`. The verifier, `SlhDsaSha2192sCapped`, is pinned by
runtime code hash `0xd2c675b38642340d04677c2860631f619f16b09f7675131886cb92967d3afa64` and checked on every call.

The root signs `authorize`, `revoke`, `revokeAll` and `withdraw`. A session signs `postTask` within its per-post cap,
total cap, validity window and epoch. A post is charged its full `spendCap`, and refunds do not restore the grant's
budget. [sdk/intents.mjs](sdk/intents.mjs) builds the same digest offline; the tests check it against the contract's
`hashIntent`, a manual encoding and a known-answer digest.

## Flow under a 12M transaction limit

The relayer set a 12,000,000 gas limit on each transaction. The block limit was 30M. The relayer uses a key
derived from a public label. It pays gas and cannot authorize account actions.

| Step | Gas used | Estimated gas limit | Calldata bytes | Calldata gas | Verification | Target calls | Account |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Authorize first session (10 per post, 25 total) | 11,322,794 | 11,384,052 | 16,772 | 284,036 | 10,904,724 | 0 | 134,034 |
| Post first task (10 of 25) | **11,439,857** | **11,467,543** | 16,900 | 285,064 | 10,853,186 | 239,128 | 62,479 |
| Post second task (bounty 8, spend cap 9) | 11,409,009 | 11,436,695 | 16,900 | 284,932 | 10,873,770 | 204,928 | 45,379 |
| Revoke first session | 11,168,006 | 11,335,022 | 16,612 | 283,096 | 10,856,214 | 0 | 28,696 |
| Authorize second session | 11,262,043 | 11,339,710 | 16,772 | 283,928 | 10,861,181 | 0 | 116,934 |
| Advance the epoch (`revokeAll`) | 11,222,121 | 11,393,001 | 16,580 | 282,464 | 10,918,452 | 0 | 21,205 |
| Authorize a session in the new epoch | 11,325,137 | 11,383,587 | 16,772 | 284,120 | 10,904,183 | 0 | 136,834 |
| Post in the new epoch (10 of 10) | 11,393,371 | 11,421,057 | 16,900 | 285,148 | 10,857,916 | 204,928 | 45,379 |
| Revoke the new-epoch session | 11,175,385 | 11,342,520 | 16,612 | 283,012 | 10,863,677 | 0 | 28,696 |
| Second account: grant a SHAKE key labelled SHA2 | 11,255,610 | 11,315,800 | 16,772 | 284,156 | 10,837,420 | 0 | 134,034 |
| Withdraw the liquid balance (72) | 11,222,874 | 11,363,148 | 16,644 | 283,080 | 10,888,151 | 30,704 | 20,939 |
| Forward deadline refunds (withdraw 28) | 11,156,271 | 11,312,864 | 16,644 | 282,780 | 10,838,948 | 13,604 | 20,939 |

The final four gas columns add up to the receipt's gas used. Calldata gas includes the 21,000 base charge.
Verification is the verifier frame's gas. Target calls include every direct call to the board and token, including
balance checks and both approvals around a post. Account covers decoding, intent hashing, storage writes, logs,
call overhead and refunds. The estimated limit comes from `eth_estimateGas`. It exceeds gas used by
27,686–170,880. EIP-150 reserves 1/64 of the caller's remaining gas at the verifier call. Work after the call
can spend part of that reserve. The verifier walked 2,655–2,895 WOTS+ chain steps per action, counted from
the trace (one SHA-256 precompile call per step) and equal to the reference model each time. Every signature fell
under the cap at the first attempt.

The worker signs a receipt for its task with its own SLH key. The receipt verified in the signing process, in a fresh
process and through a local EVM call (`eth_estimateGas` returned 11,131,333). The receipt checks rejected the
wrong worker, task, epoch and account.
After the deadline three tasks were finalized by a third party (47,247–69,147 gas each), their bounties returned to the
account, and the root withdrew the 28 tokens. The run ends with 0 in the account, 0 in escrow, 100 at the recipient,
a zero board allowance, root nonce 8 and epoch 1. All 38 SLH signatures also verify with OpenSSL 3.6.3.

## Same signed action at three gas limits

The [17 December replay](reports/gas-replay.json) ran **69 signed intents** at 15M gas, at 12M and at
the action budget in the last column. All **207 local transactions** succeeded on Anvil 1.5.1 under Cancun
rules. The maximum in this set was **11,519,081 gas**, a 37-byte task post with 2,940 WOTS+ steps. That
leaves 480,919 gas between the observed receipt and 12M. The original refund flow above used different inputs.

| Action | Intents | Gas used | Third gas limit |
| --- | ---: | ---: | ---: |
| Grant capped posting access | 1 | 11,251,729 | 11,658,873 |
| Post a task and escrow five tokens | 65 | 11,397,736–11,519,081 | 11,974,512 |
| Withdraw ten tokens | 1 | 11,157,620 | 11,564,270 |
| Revoke the grant | 1 | 11,181,401 | 11,568,060 |
| Advance the authorization epoch | 1 | 11,146,786 | 11,562,957 |

The [runner](lean/gas-replay.mjs) deploys the four runtimes embedded in Lean and checks all their bytes,
including immutables. It reuses the five valid signatures in the boundary transcript and signs 64 additional
posts with the public test session key. Each length from 0 to 64 bytes has one example. Each post starts
at the same snapshot with an unused grant and an empty board. Only the original 34-byte post is kept
when the owner withdraws and revokes.

For each intent, the signed SLH message, calldata, relayer, nonce, parent block, timestamp and base fee
stay fixed. The relayer signs a different outer transaction for each gas limit. After a snapshot restore
the runner sets the next base fee explicitly because Anvil otherwise changes the miner's balance. It checks
receipt gas, logs, return data, state roots and the complete call tree across all three executions. The
call comparison retains frame gas used and excludes supplied gas, which varies by design. Each verifier
trace must return true and make exactly 17 SHA-256 calls plus one per WOTS+ step.

The third limit uses the larger term of the relevant Lean budget, with the two-word envelope for all posts.
The [EVM call gas rule](https://eips.ethereum.org/EIPS/eip-150) limits what a caller can forward. A receipt
below 12M alone cannot show that the same call would succeed if supplied with 12M. These replays test
that question for one grant, one deployment and the sampled signatures. They do not discharge the
[gas-independence hypotheses](#open-proof-obligations).

### Independent execution in Geth

[Geth v1.16.7](reports/geth-replay.json) reran the same 207 signed transactions under Cancun rules.
It checked the method and URI length against the actual calldata. All receipts matched on status and gas.
Logs, top-level return values, call counts, verifier verdicts, gas forwarded to and used by the verifier,
and SHA-256 call counts agreed too. Peak verifier execution used 10,932,446 gas in this set.

The raw state roots **differed in all 207 comparisons**. The checker first rebuilt all 70 Anvil roots
exactly from the saved allocations. Anvil retained an empty account at the SHA-256 precompile and explicit
zero-valued storage slots. The checker removed just those entries from the initial and expected final
allocations when constructing Geth tries. Every computed Geth post-state root matched its converted
expected root. The [checker notes](lean/geth-replay/README.md) describe the conversion. The report lists
both roots and the exact omitted slots for each state.

## Hostile inputs

The account flow also mined 87 rejection cases. All reverted inside the 12M limit and left the checked account,
grant, token and task state unchanged.

| Category | Cases | Outcome |
| --- | ---: | --- |
| Mutated intent: each signed field, the call arguments, the type hash | 27 | Signature fails, or a precheck rejects the field |
| Replay across nonce, epoch, chain id, account, revocation and `revokeAll` | 20 | Nonce, epoch, revocation, chain or cap check, or signature fails |
| Wrong suite: ML-DSA-65 and SLH-DSA-SHAKE-192s, labelled as themselves or as SHA2 | 10 | `UnsupportedSuite` or `BadKey` before verification, or signature fails |
| Malformed signature: one byte short or long, empty, bit flips in R, FORS, WOTS+ and XMSS paths | 10 | `BadSignature` |
| Spending cap: per-post, cumulative, spend cap below bounty, zero amount | 6 | `CapExceeded`, `BadSpend` or `BadGrant` |
| Wrong key: root key for a session, 47 or 49 bytes, one bit flipped | 5 | `BadKey` |
| Malformed ABI encoding: truncated, oversize lengths, bad offset, out-of-range nonce | 5 | Decoder revert |
| Classical: valid ECDSA signature, no proof at all | 4 | `UnsupportedSuite` or `BadKey` |

Rejection cost falls into two groups. 47 cases fail before the verifier is called: 31,052–306,118 gas, of which
execution is 789–20,902 and the rest is calldata. 40 cases need full verification and fail with `BadSignature` at
11,103,051–11,217,372 gas. The highest leaves 782,628 gas of headroom. The step cap adds 11 more cases, listed under
the step cap below. When a signed field differs from the executed call, the account can only find out by verifying,
so those cases cost a full verification.

The ABI decoder ignores trailing calldata. The same signed action can be sent with extra bytes appended, which an
`eth_call` confirmed, but only one copy can execute because the nonce advances.

## Step cap and worst-case bound

In this fixed profile (32-byte payload, 37-byte context) every hash count is fixed except the WOTS+ chain steps. Each
of the seven hypertree layers walks `C` steps plus its checksum steps, where `C` sums `15 - digit` over the 48 message
digits. That gives 45–750 steps per layer, always a multiple of 15, and 315–5,250 per signature. Modelling layer
messages as uniform hashes, a signature walks 2,733 ± 80 steps.

The earlier uncapped model estimated a 12,334,957 gas limit for a post at 5,250 steps. The verifier now keeps a
running total. Before it walks a layer, it adds that layer's steps, read from the same `lengths` word the walk uses,
and returns `false` at once if the total passes 3,300. The signer counts the walk of every signature it makes and
signs again with fresh randomness when the walk would pass 3,300. Under the uniform model an honest signature does
that with probability 2.7 × 10^-13 (about 2^-41.7, exact from the seven-layer convolution), so the retry practically
never runs. The verifier accepts a strict subset of FIPS 205 signatures.

The cap fell from 4,200 to 3,390 and then 3,300 on 16 December. Given the pinned token and TaskBoard budgets,
3,300 is the highest attainable cap at which the conditional post bound leaves at least 25,000 gas under 12M.
The bound for a brief URI of up to 64 bytes is 11,974,512 gas at 3,300 steps, compared with
11,979,387 at 3,315 and 12,003,762 at 3,390. See the [callee budgets and account arithmetic](lean/SlhCallee/Acct.lean)
and the [account's gas assumptions](#the-accounts-gas).

For each action the study mined three transactions from the same application state on a fresh node.

- A signature steered to layers of 480, 480, 480, 465, 465, 465 and 465 steps passed the cap check, walked
  all 3,300 steps and failed the root check with `BadSignature`.
- Flipping one bit in the valid signature's last authentication node preserved its step count and caused a rejection.
- The unmodified valid signature succeeded at a lower step count.

No valid signature in this study walked exactly 3,300 steps. Such a signature can occur naturally, though it is
rare under the model. The steered inputs reached the cap and failed the root check. The retained
[bound report](reports/bound.json) incorrectly states that reaching the cap with a valid signature would
require a forgery.

To estimate an accepted action at the cap, the model adds the observed verification and calldata differences to
the successful run. For the gas limit it scales the extra verification cost by 64/63 and rounds up with two gas
of slack for the EIP-150 reserve. The two reverts differ only in the signature, and for every action their mined
gas differs by exactly their verification and calldata difference. The high estimate allows all 357 chains to be
active, assumes no zero byte in the signature and adds the largest absolute residual of a model fitted to 19 mined
verifier calls from 1,785 to 3,300 steps.

    execution gas = 9,855,861.2 + 324.771 × steps + 359.808 × active chains

The largest absolute residual was below 159 gas. Direct verifier calls at 3,300 steps used 11,051,671 to
11,053,971 execution gas. The model's high estimate is 11,056,318.

| Action | Signer | Valid signature, steps and gas used | Refused at 3,300, gas used | Estimated limit if accepted at 3,300 | Modeled high limit | Modeled headroom |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Authorize session | root | 2,640, 11,251,729 | 11,358,280 | 11,533,388 | 11,538,872 | 461,128 |
| Post task | session | 2,790, 11,468,916 | 11,368,182 | 11,669,194 | 11,674,146 | 325,854 |
| Withdraw | root | 2,595, 11,157,620 | 11,355,763 | 11,530,895 | 11,534,600 | 465,400 |
| Revoke session | root | 2,745, 11,181,401 | 11,359,778 | 11,534,904 | 11,538,882 | 461,118 |
| Advance epoch, `revokeAll` | root | 2,670, 11,146,786 | 11,352,630 | 11,527,725 | 11,533,754 | 466,246 |

**The model puts all five actions below 12M at the cap.** The tightest estimate is the post at 11,674,146,
325,854 below 12M. The other four actions have estimated headroom of at least 461,118. These estimates apply
to the measured states and argument sizes. The conditional Lean result below uses different, more conservative
budgets for the pinned bytecode.

The boundary study checked the root nonce, epoch, account balance and task count before and after each
rejection. All four stayed unchanged.

| Case | Steps walked | Result | Gas used |
| --- | ---: | --- | ---: |
| Exactly 3,300 steps, through each of the five actions | 3,300 | Passes the cap, `BadSignature` from the root comparison | 11,352,630–11,368,182 |
| Valid signature with its last bit flipped, each action | 2,595–2,790 | `BadSignature` | 11,120,597–11,198,299 |
| 3,315 steps (the cap signature with its last layer at 480), through the post | 2,835 | Refused by the cap before the seventh layer is walked, `BadSignature` | 10,507,745 |
| 3,301 to 3,314 steps | | Cannot occur: every layer walks a multiple of 15 (`layerSteps_mod`) | |

The 3,315-step signature costs 860,437 gas less than the 3,300-step one, since the verifier stops before the seventh
layer; sent directly to the verifier it returns `false` at 10,473,547 gas. A signature further over the cap meets the
same check at the layer that passes 3,300, and the theorems below prove that check refuses whatever the total.
Steering to the cap is cheap at this level: about 1.7 × 10^3 hash evaluations for the exact 3,300-step pattern and
2.0 × 10^3 for the 3,315-step one. A uniform layer walks 480 steps or more with probability 2.4 × 10^-3.

The verifier gas theorem covers successful executions, including a return value of `false`. On the covered
forks without state gas, with address 2 warm and undelegated at message entry, such a run ends with at most
32,768 bytes of memory and spends at most 11,063,071 gas, 6,753 above the model's high estimate.

## Machine-checked proofs

[lean/](lean) holds Lean 4 theorems about the locally deployed verifier's 19,911 runtime bytes in
[lean/SlhCap/Code.lean](lean/SlhCap/Code.lean), SHA-256 `ee66b01aac065e2b5d82d7846c41c6bdb7ea2ceaaab2af985e612b49e36562b4`.
`node lean/gen-code.mjs --check` regenerates that file from a fresh build and checks it against the Keccak-256 the
account pins. The theorems are stated over Jaune's EVM semantics, the same base as the BrainChain contract proofs, and
checked by Lean's kernel. They are not reviews or measurements.

### The step check

These step through Jaune's semantics directly from the check's entry.

| Theorem | What it says about the bytes |
| --- | --- |
| `cap_refuses` | At pc 0x1d34, the step check, with a layer's `lengths` word `L`, the running total `T` and a return address on the stack: if `capWord L T` exceeds 3,300, a successful run is exactly the RETURN at 0x1d66 of the state the check's straight-line code reaches. No other instruction runs, so no hash and no call. |
| `cap_refuses_false` | That run returns the 32-byte word 0, ABI `false`, and leaves the world state unchanged. |
| `cap_continues` | Otherwise the check returns to its caller with `capWord L T` in place of its three arguments and memory unchanged. |
| `cap_layer_refuses`, `cap_layer_continues` | The same from the layer loop's call at 0x07b7: the checked total is the loop's running-total slot, and the new total is written back to that slot before pc 0x07c3. |
| `capWord_toNat` | For `T ≤ 3300`, `capWord L T = T + layerSteps L` with no wrap-around, where `layerSteps L` is the checksum `c` in the low 12 bits of `L`, plus 45, minus the three base-16 digits of `c`. |
| `layerSteps_eq`, `layerSteps_mod`, `layerSteps_ge`, `refused_total_ge` | `layerSteps L = 255a + 15b + 45` for the top two digits `a`, `b`: a multiple of 15 and at least 45. Totals therefore move in steps of 15, no signature walks 3,301 to 3,314 steps, and the least refused total is 3,315. |

### The call count

These run over the whole runtime. Blanc's lifter turns the bytes into a certificate of 106 entry trees, one per
function, loop head or shared tail (`SlhLift`, regenerated by `check.sh`), and a kernel check, `cert_check`, proves that
the trees describe the bytes. Blanc's lifting theorem then makes every successful execution a run of those trees.
`RunN` is that run relation with a count of its call-family steps, and `Exec.frameSpawns` counts the child frames an
execution's own frame spawns, a call to a precompile included.

| Theorem | What it says about the bytes |
| --- | --- |
| `frameSpawns_le_runN` | For any certified bytes, a successful execution from pc 0 is a counted run of entry 0 whose count is at least the number of child frames the execution spawns. |
| `chain_count` | `_chain` (0x228b) with start `s ≤ 15` makes exactly `15 - s` SHA-256 calls. |
| `xmss_count` | `_xmss` (0x1d6d) makes exactly `xmssRest L 0 51` calls: chain `c` starts at `startWord L c`, base-16 digit `50 - c` of its `lengths` word `L`, and walks to 15. |
| `walkSteps_lengthsWord`, `xmss_walks_counted` | For the `lengths` word `_lengths` computes from any root, that sum is `layerSteps L`: a layer walks exactly the steps `_admit` adds to the total. |
| `forsTriple15`, `fors_count` | `_forsTriple` calls `_f` at most twice for the last group (`tree = 15`), so `_fors` (0x552) makes at most 17 calls. |
| `layers_start` | `_layers` (0x682) enters its loop with the layer counter and the running total both 0. |
| `layers_bound` | Every run of `_layers` makes at most 3,300 calls. A run that returns has walked all seven layers, each exactly `layerSteps L` calls. |
| `verifier_calls_le` | Every successful execution of the runtime from pc 0, on a fork without state gas (every fork before Amsterdam), spawns at most 3,317 child frames. |

The code's only call-family instructions are two `STATICCALL`s, one in `_f` and one in the loop of `_chain`, which
Solidity and the inline assembly direct at the SHA-256 precompile. `verifier_calls_le` bounds every child frame
whatever its target, so it bounds those calls: 17 for FORS and at most 3,300 for the WOTS+ chains.

The lifter needed two changes for these bytes, carried in
[lean/patches/0001-lift-mcopy-transfer-and-code-end.patch](lean/patches/0001-lift-mcopy-transfer-and-code-end.patch):
an `MCOPY` transfer (opcode 0x5e, three sites) with its soundness proof in `Blanc/Lift/Transfer.lean`, proved
like the other copy instructions, and a `--code-end` boundary so the producer does not decode the SHA-512 constant
table after 0x43a2 as instructions. The producer is not trusted: the kernel checks the certificate it emits. With the
patch every one of the 53 certificates in Blanc's registry regenerates byte-identically.

### The gas charges

`RunX` is the same run relation with every control step charged exactly (10 for `JUMPI`, 8 for `JUMP`, 1 for
`JUMPDEST`), proved from the bytes the certificate checks at each control node. Gas is tracked through `adj`, the gas
left plus the price of the memory used so far: every instruction lowers `adj` by its static charge alone, whatever
memory it touches, so the memory price enters once, at the end (`gas_le_of_adj`). A frame is `Ready` when address 2
is undelegated and warm. Every walk also carries the memory size: `MemOk` holds the byte image and a size of at most
32,768 bytes, and each store, copy, SHA-256 call window and `RETURN` is shown to end at or below that, from the free
pointer and from the prefix state the verifier reads at `hashes + 0x20`.

| Theorem | What it says about the bytes |
| --- | --- |
| `runX_of_exec` | For any certified bytes, a successful execution from pc 0 on a fork without state gas is a `RunX` of entry 0. Blanc is unchanged, so the registry certificates are unaffected. |
| `gas_le_of_adj` | The gas a stretch of execution uses is the fall in `adj` plus the price of the final memory. |
| `cost_add` to `cost_mcopy` (`SlhGas/Cost.lean`) | Every instruction the verifier uses lowers `adj` by exactly its static charge; the copies by `3 + 3 × ⌈len / 32⌉`. |
| `processMessage_sha256_clean_gas` | A SHA-256 child that succeeds keeps the gas it was given less `60 + 12 × ⌈len / 32⌉`. |
| `cost_staticcall_sha`, `ready_staticcall_sha` | A `STATICCALL` to SHA-256 from a ready frame on a covered fork keeps the frame ready, and when it pushes a nonzero flag it lowers `adj` by exactly `100 + 60 + 12 × ⌈len / 32⌉`: 208 for a 110-byte input. |
| `chain_loop_gas`, `chain_gas` | `_chain` (0x228b) from start `s ≤ 15` in a ready frame returns ready, having lowered `adj` by exactly `chainGas s`: 70 when `s = 15`, else `424 + 325 × (15 - s)`. Each hash is 325, of which 208 is the call. Every byte below the free pointer it found is unchanged. |
| `sched_gas`, `rounds_gas`, `blocks_gas` | In `_hash` (SHA-512), the message schedule costs exactly 13,716, and each pass of the block loop, one 128-byte block with its schedule and 80 rounds, exactly 32,344. |
| `zero_gas`, `copy_gas`, `pad_gas`, `tail_gas`, `fill_gas` | From its fill step with padded length `n`, `_hash` zeroes `⌈n/32⌉` words at 57 each, copies `⌈len/32⌉` words at 73 each, pads (20 without padding, 100 with) and compresses `⌈n/128⌉` blocks: exactly `fillGas n len mode`. |
| `hash_gas` | `_hash` (0x086b) from a ready frame, with the free pointer `fp` at 0x40 below `2^64` and the message's length word `len` at an address at least 32 below `fp`, returns ready having lowered `adj` by exactly `hashGas len mode`: `1,252 + fillGas len len 0` without padding, `1,269 + fillGas n len mode` with it, `n` being `len + 144` rounded down to a multiple of 128. The length is read after the 80 round-constant stores above `fp`, so the proof carries memory as a byte image (`MemOk`, `ImgWord`) through them. Every word below `fp` ends as it was (`hash_frame` keeps every byte). |
| `finish_gas` | `finish` (0x2204) costs exactly `90 + hashGas len 1`; a message over 8,192 bytes only reverts. |
| `h_gas`, `h_gas_value` | `_h` (0x2398), SLH-DSA's `H`, from a ready frame with `fp` at least 0x60 and `fp + 0x80` below `2^64`, allocates its 70-byte block at `fp`, hashes it through `finish` and returns one word having lowered `adj` by exactly `549 + hashGas 70 1`, which is 35,189. Every word below `fp` ends as it was. |
| `t_frame`, `t_gas_value` | `_t` (0x1c3d), SLH-DSA's `T` over a WOTS+ public key, with `fp` at 0x40 and the buffer's length word `len` between 0x60 and `fp`, costs exactly `662 + 3 × ⌈(len + 22) / 32⌉ + 3 × ⌈len / 32⌉ + hashGas (len + 22) 1` (the zeroing `CALLDATACOPY`, the `MCOPY` of the endpoints and the hash) and restores the free pointer, so every byte below `fp` is unchanged. Over 1,224 endpoint bytes that is 331,312. |
| `add_gas`, `mul_gas`, `sub32_gas`, `mul32_gas`, `add32_gas` | Solidity's checked arithmetic helpers return the sum or product for exactly 54, 70, 69, 82 and 69. |
| `xmss_loop_gas`, `xmss_auth_gas`, `xmss_gas` | `_xmss` (0x1d6d) from a ready frame, with `fp` at 0x40 and its address words at `base`, at least 0xc0 below `fp`, returns one word having lowered `adj` by exactly `687,009 + Σ chainGas (startNibble L c)` over its 51 chains, plus 11 for each set bit among the low nine bits of the tree index word at `base + 0x60` (a right child takes 11 more gas than a left one): 659 plus `_chain` per chain, then `_t`, then 35,737 per authentication level. The index term is at most 99 (`authBits_le`). |
| `xmss_frame` | The same run of `_xmss` leaves every byte below its address words at `base + 0x40`, and from `base + 0xc0` up to `fp`, as it was, and puts the free pointer back. |
| `sha512_frame`, `sha512_gas_value` | `_sha512` (0x0360), SHA-512 of a whole message as `H_msg` uses it, with the message's length word between 0x60 and `fp`, costs exactly `158 + hashGas len 2` and leaves every byte below `fp` as it was: 67,516 over the 143-byte first input, 67,443 over the 116-byte MGF1 block. |
| `cost_return`, `admit_gas` | `RETURN` leaves `adj` unchanged: it charges only the memory expansion it adds. `_admit` (0x1d34) returns the new running total for exactly 126, or ends the call with `RETURN false` for exactly 119. |
| `chains_le`, `layers_loop_gas`, `layers_gas` | A layer's 51 chains cost at most `21,624 + 325 × walkSteps L`, so a layer costs at most 709,564 (`layerMax`: 832 of loop work, `_admit`, address words and the checked offset, `_xmss`'s 687,009, 424 a chain, 99 for the index bits) plus 325 a step. The steps add up to the running total, which `_admit` holds at 3,300, so every run of `_layers` (0x0682) from a ready frame, returning or ending at the cap, lowers `adj` by at most 6,039,521 (`layersMax` = `7 + 7 × 709,564 + 325 × 3,300 + 66`). A returning run moves the free pointer by 0x540 and keeps every byte below 0x40 and from 0x60 up to the free pointer it found. |
| `ctriple_gas`, `ftriple_gas` | The three-lane SHA-512 code `_fors` uses: one compression of three messages in parallel 64-bit lanes (0x2811) costs exactly 49,225, and `finishTriple` (0x251f), padding and finishing three 70-byte inputs, exactly 52,932. Neither changes a byte below the free pointer. |
| `tin_gas`, `f_gas` | `_treeInput` (0x246b) costs exactly 387 and `_f` (0x1f2b), a FORS leaf with its one SHA-256 call, exactly 946; both keep every byte below the free pointer. |
| `step_gas` | `_forsTripleStep` (0x2039), one level of three FORS trees, costs at most 55,207 and keeps every byte below its group's three node pointers. |
| `tloop_gas`, `triple_gas` | `_forsTriple` (0x1762) builds three FORS trees (two for the last group) from their leaves through 14 levels for at most 783,049, puts the free pointer back and keeps every byte below it. |
| `iloop_gas`, `int_gas` | 0x0445 reads `len` bytes of the digest into a word for exactly `198 × len + 54`, reading memory only: 5,994 for the 30 FORS index bytes. |
| `floop_gas`, `fexit_gas`, `fors_gas` | `_fors` (0x0552) from a ready frame, with its address words at `base`, at least 0xc0 below `fp`: 6,160 to set up the 17 roots and read the indices, at most 783,857 for each of the six groups, and 134,076 for the public key's address words and `_t` over the roots (408 bytes, 133,902), so at most `forsMax` = 4,843,378. It keeps every byte below `base + 0x40`, and from `base + 0xc0` up to `fp`, and puts the free pointer back. The measured worst case is 4,841,540: the bound counts the last group, which builds two trees, as three. |
| `hashGas_padded`, `hashGas_128` | With padding, `hashGas` is 34,640 at 70 bytes, 67,285 at 116, 67,358 at 143, 133,159 at 430 and 330,416 at 1,246; without padding it is 34,559 at 128. |
| `slice_gas`, `load24_gas`, `cat_gas`, `enc1_gas` to `enc4_gas` | The calldata slice at 0x40f0 costs exactly 95 and the `bytes24` load at 0x4117 at most 109. The append at 0x414f costs exactly `65 + 3 × ⌈L / 32⌉`, and the encoders built on it (0x4166 for `M'`, 0x41d3 for `R ‖ PK ‖ M'`, 0x41ff for the MGF1 block, 0x42ee for the seed block) a constant plus 3 per copied word: 182, 198, 128 and 147 at the verifier's lengths. None writes below its destination. |
| `alloc64_gas`, `seed_gas` | 0x3fce allocates 64 bytes for exactly 82. The seed block (0x048f) pads `PK.seed` to one 128-byte block and compresses it once for exactly 35,122, 34,559 of it the compression, and moves the free pointer by 0x80. |
| `run_gas` | `_run` (0x00ff) from a ready frame, with the free pointer at least 0x80 and a 48-byte key, lowers `adj` by at most `runMax` = 11,057,147, whether it returns or `_layers` ends the call at the cap: 2,840 for its own code, slices, encoders and seed-block work, plus the two `_sha512` calls, the two index reads, the seed compression, `forsMax` and `layersMax`. |
| `arg_gas`, `decode_gas`, `check_gas`, `verify_gas` | The ABI decoder (0x402a, with 0x3fec for each `bytes` argument) costs exactly 512. 0x00ab calls `_run` only for a 48-byte key and a 16,224-byte signature, and otherwise returns false. Every run of `verifyDigest` (0x004e) ends the call within `717 + runMax`. |
| `ctx_gas`, `abi_gas`, `dispatch_gas`, `dispatch_gasLeft` | The dispatcher (entry 0) sets the free pointer to 0x80, refuses value and calldata under four bytes, and picks one of four selectors. `verifyDigest` is the dearest: every run of the contract from a ready frame that does not revert lowers `adj` by at most `callMax` = `804 + runMax` = 11,057,951 and ends with at most 32,768 bytes of memory, so it spends at most `callMax` plus the price of its final memory. The other three selectors cost at most 417. |
| `dispatch_mem`, `dispatch_gasMax` | From a ready frame with empty memory, every run of the contract that does not revert ends with at most `memMax` = 32,768 bytes of memory (1,024 words, priced at 5,120) and spends at most `gasMax` = `callMax + 5,120` = 11,063,071. |
| `ready_initDevm`, `verifier_gas` | The frame a message starts is ready when the message lists address 2 as accessed and the state holds no delegation at address 2. From the bytes: every successful execution of the 19,911-byte runtime from pc 0, on a covered fork without state gas, in the frame a message starts with address 2 warm and undelegated, spends at most 11,063,071 of the message's gas and ends with at most 32,768 bytes of memory. |

### The account's gas

The account's 8,974 runtime bytes, as the bound run deployed them with its immutables (verifier, TaskBoard and token
addresses, suite, owner key hash, chain id 31337), are embedded in [lean/SlhAcct/Code.lean](lean/SlhAcct/Code.lean),
SHA-256 `8b0fdbaaedfd7b7d4aa4eaa39efdf910d1a0e8cf5e6efaffa1423bfa560cbc94`, and regenerated by the same
`gen-code.mjs --check`. The same lifter turns them into a second certificate (`SlhAcctLift`, 87 entry trees).

| Theorem | Statement |
| --- | --- |
| `acct_runX` | Every successful execution of the account's bytes from pc 0, on a fork without state gas, is a run of its certificate with every control step charged exactly. |
| `processMessage_verifier_gas` | A message carrying the verifier's bytes to an address that is not a precompile, with no value, on a covered fork, listing address 2 as accessed while address 2 holds no delegation, that ends cleanly spends at most 11,063,071 of its gas. |
| `cost_staticcall_verifier`, `accessCost_le` | The account's `STATICCALL` to the verifier, from a frame where address 2 is warm and undelegated and the verifier's bytes sit at the called address, lowers `adj` by at most the access charge (at most 2,600) plus 11,063,071 when it succeeds, and leaves address 2 warm and undelegated. |
| `tx_frames_warm2` | Every frame of a transaction on a covered fork has address 2 in its accessed set. |
| `cost_sload_St`, `cost_sstore_St`, `sstoreCost_le'` | `SLOAD` lowers `adj` by exactly 100 for a warm slot and 2,100 for a cold one; `SSTORE` by exactly `sstoreCost`, at most 22,100. |
| `cost_keccak`, `cost_log` | `KECCAK256` lowers `adj` by `30 + 6 × ⌈len / 32⌉` and `LOGn` by `375 + 8 × len + 375 × n`, each extending memory over its window. |
| `cost_extcodehash_St`, `cost_extcodesize_St`, `codeReadSurcharge_zero` | `EXTCODEHASH` and `EXTCODESIZE` lower `adj` by the access charge; covered forks add no code-read surcharge. |
| `cdbytes_gas`, `encbytes_gas`, `alloc_gas`, `decbool_gas`, `tail60_gas` | The account's calldata `bytes` accessor (0x1dd1) costs exactly 139, its `bytes` encoder (0x1e03) exactly `89 + 3 × ⌈len / 32⌉`, `finalize_allocation` (0x1b42) exactly 88 and the `bool` decoder (0x1f22) exactly 74. |
| `verify_args`, `verify_enc`, `verify_post`, `verify_gas` | The account's `_verify` (0x1f3a), from a frame where address 2 is warm and undelegated and the verifier's bytes sit at `verifier`, with a 48-byte key and a 16,224-byte signature in the auth: every run that returns lowers `adj` by at most `verifyW` + 11,063,071, with `verifyW` = 5,303 (408 for the hash check and calldata reads, 1,861 for the encoding, at most 2,600 and 100 for the two accesses, at most 334 to decode the answer), and keeps its memory inside the caller's window. |
| `cost_callK`, `cost_staticcallK`, `vn_callK`, `vn_staticRK` | Under the stated hypotheses `CalleeGasK` and `CalleeOutK` (each message the account can send to `A`, running `A`'s code `C` in a world whose code at the listed addresses is pinned, with its static flag and input selector fixed, leaves at least its gas less `B n` and returns at most `n` bytes), the account's value-free `CALL` (from a frame that is not static) or `STATICCALL` to `A` lowers `adj` by at most `A`'s access charge and `B` of the input size, when `C` is not a delegation. |
| `codeKeep_run`, `codesAt_keep`, `sstore_nonstatic` | Every step of the account, calls included, keeps the code at each address that has code; a successful `SSTORE` runs in a frame that is not static. The post's walk uses both to pin its token and TaskBoard messages. |
| `post_dispatch`, `post_head`, `post_c1` to `post_c4a`, `ialloc_gas`, `hashIntent_gas` | `postTask` from the dispatcher to `_verify`'s return (0x705): the selector, the ABI checks, `nonReentrant`, the session's expiry, the intent's nonce, expiry and bounty checks, the intent's hash and `_verify`, at most 42,545 + 9 × ⌈L / 32⌉ besides `_verify`'s 5,303 and the verifier, for a brief URI of `L` bytes. |
| `rdata_gas`, `vcr_gas`, `optret_gas`, `fcall_gas`, `outflow_gas` | The helpers around the token and TaskBoard calls, under `CalleeGasK` and `CalleeOutK` (a callee's output is at most `n` bytes): the return-data copy (0x205c) at most 300 + 3 × ⌈n / 32⌉, `verifyCallResultFromTarget` (0x22b0) at most 2,700, `_callOptionalReturn` (0x2245) at most 6,000 + 3 × ⌈n / 32⌉ plus `B` of the input size, `functionCall` (0x208b) at most 3,000 + 3 × ⌈n / 32⌉ plus `B`, and the outflow check (0x20b3, a `balanceOf` and the comparison) at most 3,400 + `Bbal 36`. Each keeps every byte from 0x60 up to the free pointer it found. |
| `post_c4b`, `post_c5`, `post_c8`, `post_end` | `postTask` after `_verify`: the nonce and budget writes and the `balanceOf` read, at most 54,000 + `Bbal 36`; `forceApprove` of the bounty with its retry, at most 19,200 + 3 × `Bappr 68`; the TaskBoard call, `approve` of 0 with its retry and the outflow check, at most 27,000 + 3 × `Bappr 68` + `Bbal 36` + `Bb` of the call's input; the answer's check, the `posted` write, the log, the guard's reset and `RETURN`, at most 49,300. |
| `postTask_gas` | Every run of the account from pc 0 with `postTask`'s selector, on a covered fork, from an empty frame where address 2 is warm and undelegated and the verifier's bytes sit at `verifier`, whose brief URI has `L` < 2^32 bytes, with the token and the TaskBoard as `Callees` says (their code in the world, no delegation, and for `balanceOf`, `approve` and the TaskBoard's `post` a gas budget and a 1,024-byte output bound), that halts lowers `adj` by at most `postW L` + `verifyW` + 11,063,071 + `postB`, with `postW L` = 192,045 + 9 × ⌈L / 32⌉ and `postB` = 6 × `Bappr 68` + 2 × `Bbal 36` + `Bb` of the TaskBoard call's input (0xa4 + 32 × ⌈L / 32⌉ bytes), and ends with at most 18,080 + 32 × ⌈L / 32⌉ bytes of memory. |
| `RunXQ`, `runXQ_of_exec` | A successful execution of certified bytes from pc 0 is a run of the certificate's entry 0 that keeps, at every instruction, the sub-derivation of the execution it starts from and a pc holding that instruction (`OnPath`). The account's walks are stated over this run, so a walk can name a state of the execution itself. |
| `postTask_prefix` | Every successful post (same frame as `postTask_gas`, no callee hypotheses needed) passes a `STATICCALL` to the verifier at a state of the execution itself, with the verifier warm, both call windows and the memory inside 18,080 + 32 × ⌈L / 32⌉ bytes, having lowered `adj` by at most `postPreW L` = 47,414 + 9 × ⌈L / 32⌉. |
| `fit_first`, `fit_second`, `fit_53` | For brief URIs of up to 68 words, at the measured budgets, both terms of `intrinsic + max(C + R, P + ⌈64/63 × gasMax⌉)` are at most 12,000,000; at 53 bytes they are 11,917,917 and 11,579,936. |
| `postTask_fits` | Given `PostGasDown` and `CalleesDown` (stated, not proved): a post that succeeds at any gas, with a brief URI of at most 2,176 bytes, canonical calldata, intrinsic gas at most 21,000 + 16 per calldata byte and the token and TaskBoard within the measured budgets, runs the same way in the frame a 12,000,000 gas limit leaves. |
| `fit_first_board`, `postTask_fits_board` | `CalleeGasK` bounds every message to the callee's code whatever the storage holds, and the TaskBoard's `post` costs more than the bound run's 209,404 in other states (appeals on, an unset guard slot, cold or clean token slots). With the board's budget a hypothesis of at most 290,204, the largest the first term allows at the 3,300 cap, the post fits 12M for brief URIs up to 64 bytes, exactly 12,000,000 at two words. `postTask_fits_proved` below replaces the hypothesis with the board's proved budget. |
| `rootPre_gas`, `incr_gas`, `AtVerifier` | The root actions' shared pieces: `_rootPrecheck` (0x1e41: the chain, the suite, the owner's key hash, the epoch, the nonce and the expiry) costs at most 3,772 and leaves a 48-byte key and a 16,224-byte signature; the nonce increment (0x1cb6) costs exactly 70. `AtVerifier exc M P` is `PostAtVerifier` for any action: the execution passes the verifier's `STATICCALL` at a state of its own, with both windows and the memory inside `M` bytes, having lowered `adj` by at most `P`. |
| `revokeAll_gas`, `revokeAll_prefix`, `revokeAll_fits` | `revokeAll` from pc 0 to `STOP`: at most `raW` = 78,793 besides `_verify` and the verifier, at most 18,272 bytes of memory, and at most `raPreW` = 35,552 before the verifier call. Given `RevokeAllGasDown` (stated, not proved), at its canonical 16,580 bytes of calldata it runs the same way in the frame a 12,000,000 gas limit leaves; the two terms are 11,435,796 and 11,562,957 (`ra_fit`), **437,043 under 12M**. |
| `revoke_gas`, `revoke_prefix`, `revoke_fits` | `revoke`: `rvW` = 107,449, 18,336 bytes, `rvPreW` = 40,132. Given `RevokeGasDown`, at 16,612 bytes the terms are 11,464,975 and 11,568,060 (`rv_fit`), **431,940 under 12M**. |
| `authorize_gas`, `authorize_prefix`, `authorize_fits` | `authorize`, the grant's `BadGrant` checks walked flag by flag (a set flag skips every later check and reverts): `auW` = 298,750 (the `Delegation`'s fresh slots), 18,560 bytes, `auPreW` = 38,905. Given `AuthorizeGasDown`, at 16,772 bytes the terms are 11,658,873 and 11,569,430 (`au_fit`), **341,127 under 12M**. |
| `withdraw_gas`, `withdraw_prefix`, `withdraw_fits` | `withdraw`, with the token as `WCallees` says (its code in the world, no delegation, `balanceOf` and `transfer` within budgets `Bbal` and `Btr`, at most 1,024 bytes back): `wdW` = 88,823 plus `Btr 68` + 2 × `Bbal 36`, 18,400 bytes, `wdPreW` = 35,820 (no token hypothesis: the walk stops before the token). The `transfer` data is encoded before `_verify` and sent after it; the walk carries its length word and selector across every write. Given `WithdrawGasDown` and `WCalleesDown`, with `balanceOf` at most 2,537 and `transfer` at most 100,000, at 16,644 bytes the terms are 11,553,533 and 11,564,270 (`wd_fit`), **435,730 under 12M**; the second term binds for any `transfer` budget up to about 111,000. `withdraw_fits_tok` takes the token's proved budgets instead (below). |

### The callees' gas

The token's 1,644 runtime bytes ([lean/SlhTok/Code.lean](lean/SlhTok/Code.lean), SHA-256
`cdd23ddd9e894a6d7b7cacf029e0422c6ebff58e585e0cae7a4273a188c8da77`) and the TaskBoard's 17,597
([lean/SlhBrd/Code.lean](lean/SlhBrd/Code.lean), SHA-256
`ddc3e2b8365517da7cd32ce79d49f89640ef4539bd70801f431cbeec1b2fba2d`, with the bound run's four immutables) are lifted
the same way (`SlhTokLift`, `SlhBrdLift`). The theorems in `SlhCallee` hold over every storage state: they assume
only which code sits at which address. Every path counts, reverts included: a revert or an exceptional halt ends the
frame inside the same bound and output limit.

| Theorem | Statement |
| --- | --- |
| `tok_balGas`, `tok_balOut` | Every `balanceOf` message to the token's code, static or not, leaves at least its gas less 2,546 and returns at most 32 bytes. |
| `tok_apprGas`, `tok_apprOut`, `tok_trGas`, `tok_trOut`, `tok_tfGas`, `tok_tfOut` | `approve` within 24,334, `transfer` within 29,640 and `transferFrom` (the TaskBoard's call) within 35,037, each returning at most 100 bytes. The measured worst states were 24,325 for `approve` and 2,537 for `balanceOf`; the walk charges every path at its dearest. |
| `brd_post`, `brd_post_fine` | A `post` message to the TaskBoard's code, not static, whose data carries the URI's offset word 0x80 (`BoardPostData`) in a world where the token's and the board's runtimes sit at their addresses, ends within `brdBudget n` of its gas for `n` bytes of data and returns at most 100 bytes. `brdBudget n` = 264,402 + 259 × ⌈(n − 0xa4) / 32⌉ + the price of the memory the walk allows (at least 40 words): 265,043 at the 228 bytes a URI of up to 64 bytes gives. It covers the guard, the decoder, the token's `transferFrom` and `balanceOf`, the task's storage, the URI's string copy and the `Posted` log. |
| `brd_postGas`, `brd_postOut` | The same as `CalleeGasK` and `CalleeOutK` budgets: every such message the account can send leaves at least its gas less `brdBudget` of its size and returns at most 100 bytes. |
| `post_c4a`, `post_c8` | The account's own encoder writes 0x80 at the URI's offset word, so every `post` message the account sends satisfies `BoardPostData`. Without that fact the board's decoder bounds the URI only by the data's length, which costs 1,036 more gas at 228 bytes. |
| `callees_proved`, `wcallees_tok` | `Callees` and `WCallees` hold with every budget proved: `balanceOf` 2,546, `approve` 24,334, `transfer` 29,640 and the TaskBoard's `brdBudget`. No budget is left as a hypothesis. |
| `fit_first_proved`, `fit_first_proved_2` | On those budgets the post's first term stays at least 25,000 under 12,000,000 for URIs of up to two words; at two words it is 11,974,512. |
| `postTask_fits_proved` | Given `PostGasDown` and `CalleesDown` (stated, not proved): a post that succeeds at any gas, with a brief URI of at most 64 bytes, canonical calldata and intrinsic gas at most 21,000 + 16 per calldata byte, with the token's and the TaskBoard's pinned runtimes at their addresses, runs the same way in the frame a 12,000,000 gas limit leaves. **25,488 under 12M.** |
| `withdraw_fits_tok`, `wd_fit_tok` | `withdraw` on the token's proved budgets: the terms are 11,482,074 and 11,564,270, **435,730 under 12M**. |

The [proof reproduction guide](lean/REPRODUCE.md) describes how to prepare the public Blanc sources.
[lean/check.sh](lean/check.sh) verifies that tree against [lean/model.sh](lean/model.sh), lifts the four
runtimes (verifier, account, token and TaskBoard),
rejects `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `axiom`, `opaque` and `unsafe`, builds the 93
modules, checks every statement pinned in
[lean/Claims.lean](lean/Claims.lean), confirms that no theorem depends on an axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and replays each module in a fresh kernel with `leanchecker`. The five
consumption bounds added on 17 December bring the total to 336 axiom checks and 100 pinned statement groups.

### Gas consumed by a successful action

The five [consumption theorems](lean/SlhCallee/Spent.lean) bound the cost of a **single successful run**
without assuming that the same run will succeed at a different gas limit. For each action the statement
is `start gas + intrinsic gas ≤ gas left at return + bound`. It includes the calldata allowance and
counts execution before any transaction-level refund.

| Action | Bound including intrinsic gas | Margin to 12M |
| --- | ---: | ---: |
| `authorize` | 11,658,873 | 341,127 |
| `postTask` | 11,970,304 | 29,696 |
| `withdraw` | 11,481,603 | 518,397 |
| `revoke` | 11,464,975 | 535,025 |
| `revokeAll` | 11,435,796 | 564,204 |

These are upper bounds for the pinned bytecode, initial frame and fork assumptions in
[Claims.lean](lean/Claims.lean). The post requires a brief URI of at most 64 bytes.
Each action has a calldata length bound and intrinsic cost of at most 21,000 plus 16 per byte.
The post's separate gas **supply** calculation includes an additional 4,208 gas for call forwarding,
giving 11,974,512. Its sufficiency still depends on the hypotheses below.

### Open proof obligations

Each 12M statement assumes that an action which succeeds with more gas produces the same result at the
calculated budget. The proofs establish the cost of the successful path. Showing that the EVM follows that
path at a lower gas limit still requires comparing executions at the two gas levels.

- The post requires `PostGasDown` for the account and `CalleesDown` for the token's `balanceOf` and `approve`
  and TaskBoard's `post`.
- Withdrawal requires `WithdrawGasDown` and `WCalleesDown`.
- Authorization, revocation and epoch reset require `AuthorizeGasDown`, `RevokeGasDown` and `RevokeAllGasDown`
  respectively. Their only external call is to the verifier.

These assumptions concern the specific runtimes, state conditions and execution profiles in the
[proof statements](lean/Claims.lean). A replacement token could consume more gas or change behavior based
on the gas available. The call-count and gas theorems cover successful runs. Functional correctness,
isolation and the remaining account security properties still require separate proofs.

## Compared with the ML-DSA-65 account

The [comparison](reports/comparison.json) uses the retained SLH flow and a local run of the ML-DSA-65 account
and verifier. [compare.mjs](compare.mjs) checks the ML creation code and helper runtime hashes against the
BrainChain testnet deployment record. Both runs use the same TaskBoard build, genesis and fee settings on
separate fresh nodes.

| Step | SLH-DSA-SHA2-192s gas | SLH calldata bytes | ML-DSA-65 gas | ML calldata bytes | SLH / ML gas |
| --- | ---: | ---: | ---: | ---: | ---: |
| Deploy verifier | 4,323,153 | 19,939 | 9,810,859 | 45,541 | 0.44 |
| Deploy account | 2,032,420 | 9,848 | 1,926,854 | 9,185 | 1.05 |
| Authorize session (root) | 11,322,794 | 16,772 | 1,891,500 | 41,796 | 5.99 |
| Post first task (session) | 11,439,857 | 16,900 | 2,079,433 | 41,892 | 5.50 |
| Post second task (session) | 11,409,009 | 16,900 | 2,024,861 | 41,892 | 5.63 |
| Revoke session (root) | 11,168,006 | 16,612 | 1,823,636 | 41,668 | 6.12 |
| Advance epoch, `revokeAll` (root) | 11,222,121 | 16,580 | n/a | n/a | n/a |
| Withdraw liquid balance (root) | 11,222,874 | 16,644 | 1,830,942 | 41,700 | 6.13 |
| Withdraw deadline refunds (root) | 11,156,271 | 16,644 | 1,812,300 | 41,700 | 6.16 |
| Reject replayed post (precheck) | 302,464 | 16,900 | 575,737 | 41,892 | 0.53 |
| Reject bit-flipped signature (full verification) | 11,174,271 | 16,900 | 1,808,690 | 41,892 | 6.18 |
| Reject post over the per-post cap (precheck) | 304,911 | 16,900 | 577,874 | 41,892 | 0.53 |

In these runs SLH used 5.5–6.2 times as much gas per comparable signed action and about 40% of the calldata.
The ML-DSA account carries its 38,112-byte expanded key in every call, making precheck rejections more expensive.
The ML-DSA verifier deployment includes its Keccak helper. The ML-DSA account lacks epoch reset and the
per-intent spend-cap field. Local median signing times were 1.82 s for SLH (including the signer's own
verification and step count) and 6.8 ms for ML-DSA-65. The measurements exclude Nitro parent-chain data fees.
An end-to-end fee comparison on BrainChain remains open.

## Reproduce

From this directory, use Node.js 24 or newer to run the tests and match the four Lean runtime byte arrays
against a fresh Solidity build. The account and board use the immutables from the retained boundary study.

```sh
npm ci --ignore-scripts
npm test
node lean/gen-code.mjs --check
```

To run Lean, follow the [Blanc setup instructions](lean/REPRODUCE.md) and run
`BLANC=/path/to/prepared/blanc bash lean/check.sh`. The byte comparison alone does not run Lean.

### Retained SLH runs

The runners check executable bytes. Another build of the same version can have a different hash.

| Executable | Required SHA-256 |
| --- | --- |
| Anvil 1.5.1 | `ecbb4b717269b7d59602dbc3fe73927b7cb29cc56b7a5a3e00d89fef2c91cc18` |
| OpenSSL 3.6.3 | `103fc7706cf6646f226d96f29242d81890363499afc730e7ef1fadd64b3a123c` |

```sh
replay_dir=$(mktemp -d)
node probe.mjs --anvil /path/to/anvil-1.5.1 --openssl /path/to/openssl-3.6.3 \
  --replay reports/account.json --out "$replay_dir/account.json"
node bound.mjs --anvil /path/to/anvil-1.5.1 \
  --replay reports/bound.json --out "$replay_dir/bound.json"
```

Each runner starts a fresh, nonforked Cancun Anvil node on loopback. No RPC endpoint or funded key is needed.
Keep outputs outside the package. The report and its companion `-transcript.json` must both be new files.
Replay checks the transcript digest, 43 source files and the installed dependency tree. It reuses recorded
inputs and compares the resulting actions, gas, checks and summaries against the retained fields. Timestamps
and output names can differ.

Omit `--replay` and choose new output paths for a fresh run. The account flow generates fresh signing keys.
The boundary study uses public test seeds and fresh signing randomness. Regenerating its steered inputs requires
the [native search](lib/steer.mjs), configured for `/usr/bin/clang` and the Homebrew OpenSSL headers and
static `libcrypto.a` under `/opt/homebrew/opt/openssl@3`. Replaying the boundary transcript skips that search.

### Replay the gas limits

For an independent execution of the signed transactions with Go and xz, follow the
[Geth instructions](lean/geth-replay/README.md). The fixture's uncompressed SHA-256 is
`d94bf24bf163e49eed2ca5868efe44e4766d6161b140a0aaaf3206da485c07c1`.

With the pinned Anvil above, the default command compares the entire new report against the retained file.
It regenerates the signed test transactions and checks the SHA-256 of their uncompressed fixture.
The optional output paths must be new.

```sh
node lean/gas-replay.mjs --anvil /path/to/anvil-1.5.1
# To retain a fresh report and cross-client inputs instead
out=$(mktemp -d)
node lean/gas-replay.mjs --anvil /path/to/anvil-1.5.1 \
  --out "$out/gas-replay.json" --fixtures-out "$out/fixture.json"
cmp reports/gas-replay.json "$out/gas-replay.json"
```

### Optional ML comparison from the public bundle

Use a fresh checkout with the public `../pq-agent` bundle alongside this package. Follow the sibling bundle's
`REPRODUCE.md` to bootstrap its six pinned dependencies before running these commands from `pq-slh-account`.
The build was tested with Forge 1.8.1 (`982849d`) and Solidity 0.8.30. The checker requires the exact retained
artifact hashes.

```sh
(cd ../pq-agent && npm ci --ignore-scripts && forge build --sizes)
comparison_dir=$(mktemp -d)
node lean/public-comparison.mjs --anvil /path/to/anvil-1.5.1 \
  --out "$comparison_dir/comparison.json"
```

The public deployment manifest omits fields required by the original [compare.mjs](compare.mjs).
The [public checker](lean/public-comparison.mjs) verifies the bundle and reconstructs the full manifest in a
temporary directory. It checks the original manifest digest and the creation and runtime code hashes, then
runs the unchanged comparison against the retained SLH account report. It requires the complete result
apart from its timestamp and the exact transcript bytes to match the [retained comparison](reports/comparison.json).

### Retained files

The original account, step-cap and comparison runs date to 16 December 2026. The three-limit replay and Geth
cross-check date to 17 December. The adjacent-limit and retry runs date to 19 December.
All use the same 3,300-step cap.

| Report | SHA-256 |
| --- | --- |
| [account.json](reports/account.json) | `499e8fff836261b552c18f75a2ba5e9f9430600479f86f6c77ce6e9654b371a0` |
| [account-transcript.json](reports/account-transcript.json) | `3705dcf80d33f85ccb4df9047f75d64a2cc81a3a938d3e4065b5ce758dace6b5` |
| [bound.json](reports/bound.json) | `063aa12b7fcf3d30aa6cb30a03ee5b657414c5f7c4109cd39d2dc3b2e22cfba3` |
| [bound-transcript.json](reports/bound-transcript.json) | `9459c8cd3636cc591154b972d970c76cd9f1fa0ce7d568b5d41ecbe7a5a16a3c` |
| [comparison.json](reports/comparison.json) | `3cfb761512c8bc36641d3beb311305724a154f7f09be6994df0dce53a1b49e16` |
| [comparison-transcript.json](reports/comparison-transcript.json) | `b5bb0c4c5f36bd5557524b2623fb13824f38cf1f093a10061980acc58e33a0fe` |
| [gas-replay.json](reports/gas-replay.json) | `6db40550842bbdae9d006ba53a9d475005a9b633a5def81de6e9ac7678796687` |
| [gas-replay-fixture.json.xz](reports/gas-replay-fixture.json.xz) | `4708c85de33d3432f9b7fcba3e6a20925b7dc6b62b98cfa0af62bbb8867b3026` |
| [geth-replay.json](reports/geth-replay.json) | `f98b4883608c993d83479ab22d515610a2cdcd3217e3fe68d6805efc8f08b76d` |
| [geth-boundary.json](reports/geth-boundary.json) | `2d0aab712700056a8f852a6ff0c3062487afdaa469dd48792f238bce0ed42767` |
| [anvil-boundary.json](reports/anvil-boundary.json) | `b16ab44920eb3dcbf63396b65b0a17cfc8e929232d229240cb16dfa7d9dc1f09` |

The transcripts contain public test inputs. Never use keys derived from the public test seeds for funds.

## Scope

All gas measurements come from local Cancun execution on Anvil or Geth. Transaction gas includes intrinsic calldata
charges. Network fees and Nitro parent-chain data costs remain unmeasured. The account is immutable and has
no root rotation or recovery. A receipt authenticates a worker's statement at signing time. It does not establish
current authorization, work quality or payment. The security of SLH-DSA and its hash functions is assumed.
The results support further testing of this restricted profile. Production suite selection remains open.
