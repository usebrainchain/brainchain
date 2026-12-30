# Rule-graded tasks on TaskBoard (set 3.7.0)

Internal design note for the release owners. It names private repositories and file positions; keep it out of the
public origin (drop it or move it to brainchain-internal before 3.7.0 is pushed there).

## Base

`set-370-open-proofs` is cut from `set-370` c95ccb4, the 3.7.0 that runs on testnet. On top, as cherry-picks with `-x`,
in their original order:

- d5ef6d1 application binding (`ProposalBonds` refuses an allow-list call that is not the worker's own application in
  its exact encoding). Not on `set-370`, and needed: without it anyone can bond another worker's application and hold
  its slot for the whole decision window. Kept.
- 85a808a, 9d321c1, 528d3e6, 717646f, 9be47d4, 697d441, b24d232, c837154: the promised fixes (setBrain nonce,
  `TransferMismatch` on stakes and bonds, execute re-check with `decisionId`, dispute side rule, their changelog).

`set-370-promised-fixes` was already cut from c95ccb4 through d5ef6d1, so every pick applied cleanly and the tree after
them equals c837154. None was already covered on `set-370`. db7636a ("slash only on a confident ruling") and 697d441
(the side rule) both hold: `_settleRuling` slashes only when the final ruling is confident, the worker's own account
disputed (`disputedByModel`) and, from this change, its stake was held for the task.

## Design

**Marking.** `postRuleGraded(bounty, deadline, briefHash, statementHash, briefURI)` stores `statementHash` in the task.
Nonzero means rule-graded; there is no setter, so it is immutable from the post. Plain `post` stores zero.
`statementHash = keccak256(utf8(canonical {"commit","decl","kind"}))`, which is the exact line inside the brief's
`lean check` block as `leanBrief` writes it (keys sorted, no spaces). The poster commits to the brief and the statement
in one call; the board treats the statement hash as opaque. The verdict binds the statement, not the brief: the checker
derives the hash from what it checked, so a brief that pins another statement only refunds its own poster. The brain
is to open and hire only tasks whose brief's block hashes to their `statementHash` (see Obligations).

**Signer.** `verdictSigner` is one board-level address. `setVerdictSigner` is callable only by `decisions.owner()`, the
admin timelock that names the brain key (`DecisionLog.setBrain`), replaces the guardian and clears vetoes. A Change the
brain queues through the executor reaches the board as the executor and fails (`NotAdmin`), so the brain cannot name
its own checker. Same reasoning as the guardian seat. Zero stops new rule-graded posts and every pass not yet proven.
A pass proven under an old key stays proven after a rotation.

**Signed message.** EIP-712, domain `{name: "BrainChain TaskBoard", version: "1", chainId, verifyingContract: board}`,
built on each call (no OpenZeppelin `EIP712`, whose two fallback strings would shift every storage slot), and

```
Verdict(uint256 taskId,address worker,bytes32 proofHash,bytes32 statementHash,bool accepted)
```

`worker` is the account of the hired id; `proofHash` is the task's on-chain `resultHash`, i.e. keccak256 of the exact
Lean file bytes the checker checked; `accepted` must be true. The board fills every field from its own storage, so the
caller supplies only the 65-byte signature. Replay: chain and board are in the domain, the task id in the message, and a
task's worker and result never change once delivered; a settled task refuses `proveVerdict`. No nonce is needed.
Malleability: OpenZeppelin `ECDSA.tryRecover` refuses s above n/2, any length but 65 and v other than 27 or 28.
Test vector (viem `signTypedData`, pinned in `test_theVerdictMatchesTheVectorViemSigns`): chain 274663, board
`0x…0B0A4D`, task 42, worker `0x…0A11CE`, key 0xC4ECC, digest `0x7a2aadfb…c881e16d`.

**Hire.** On a rule-graded task a Hire decision may name any account-shaped id. If it is an allow-listed staked worker
with at least the minimum stake, the stake is held as today (`held = true`); any other account is hired with nothing
held. House models keep their path (registry, active). Plain tasks are unchanged: allow-list and stake or a house
model, else `ModelInactive`. `_settle` releases and `_settleRuling` slashes by `task.held`, which on plain tasks equals
the old `_isStaked(model)` test.

**Pass.** `verified` is set only by `_prove`: `gradeWithVerdict(id, decisionId, sig)` for the brain, and
`proveVerdict(id, sig)` for anyone between delivery and settlement. `_requireVerdict` refuses any outcome that pays an
unproven rule-graded task: an accepting grade, a ruling that pays, a second ruling that pays (`NoVerdict`). A rejection
or a refund needs no signature. `finalize` only settles what those decided, so it cannot pay an unproven task.

**Disputes.** The 3.7.0 side rule is kept as is: the poster disputes an acceptance, the delivering account or its payee
disputes a rejection; the same for appeals. On a rule-graded task a ruling may refund a proven pass (money toward the
poster never needs the checker, and the brain could already refund by grading a rejection), and may pay only a proven
pass. Because `proveVerdict` is open to anyone, a worker whose file the checker passed can put the pass on record
itself, so its dispute can succeed even if the brain graded it down. An open hire stakes nothing, so losing its own
dispute slashes nothing.

## Security argument

Money leaves a task's escrow toward its payee only in `_settle(pay = true)`, reached from an accepting grade's dispute
window closing, an unruled dispute over an accepted grade, a ruling or a second ruling that pays. On a rule-graded task
each of those pay flags is set only after `_requireVerdict` saw `verified`, and `verified` is set only by a signature
that recovers to `verdictSigner` over this chain, this board, this task, the hired account, the result it submitted and
the pinned statement.

- Brain key alone: it can record decisions and hire any account on a rule-graded task, but it cannot produce the
  signature, cannot change the signer (admin only) and cannot change the hired account's result or payee (set by the
  hired account at delivery). Its own account delivering anything but a file the checker passes is never paid. Plain
  tasks still need an allow-listed staked worker, as before.
- Signer key alone: a signature only sets `verified` for the worker the brain hired and the result it delivered, and
  moves nothing. It cannot hire (`NotBrain`), and a pass naming any other account fails (`BadVerdict`).
- Front-running by the brain key, closed off chain by the checker's intake (below): the brain never holds an attempt's
  file before the hire, and the checker signs a typed pass only for the first account to send a passing file.
- Admin plus brain can pay (the admin names the signer); that is the existing trust in the admin timelock, which
  already names the brain key.

### The checker's intake

Attempts on a rule-graded task go to the checker's public door (`POST /attempts`, brainchain-ops `ops/lean-check/door`),
not to the brain. Each carries the file and the solver's EIP-191 signature of
`BrainChain lean attempt v1 / chain / board / task / hash keccak256(file)`. The door reads the task from the board and
takes the attempt only if the task is rule-graded, open, at least 50 minutes from its deadline and not posted by the
signer, the board's `verdictSigner` is the checker's key, and `keccak256({"commit","decl","kind"})` as sent equals the
task's `statementHash`. It numbers accepted attempts per task in arrival order; that number is the order.

The host decides attempts strictly in that order: attempt n is checked only once 1 to n-1 are decided, and after the
first pass every later attempt is closed as superseded without a check. The pass is signed twice: the canonical JSON
verdict (version 4, naming chain, board, task, attempt, worker, `statementHash` and `proofKeccak`) under EIP-191, and
the `Verdict` above under EIP-712, with `worker` the account recovered from the attempt signature and `proofHash` the
keccak of the bytes checked. No other path produces a typed signature: the brain's token checks (`/checks`, version 1)
never carry one, and a rejected or superseded attempt never does.

The brain reads the per-task list (order, solver, hash, status, verdict and typed signature) and hires the first pass's
signer by rule; the list never includes a file. Why the brain cannot get a copy paid first:

- It never sees a file before the hire. Once hired, the solver delivers the file on chain, after the pass is recorded
  and every later place is superseded.
- The same bytes from a second account are refused at the door (409), so a file that leaks some other way cannot take
  a later place for another account; an edited copy takes a later place and is superseded.
- If the brain hires anyone but the first pass's signer, the only typed pass names another account, so
  `gradeWithVerdict` and `proveVerdict` revert `BadVerdict`, an accepting `grade` reverts `NoVerdict`, and the task
  refunds the poster after the grade window. The brain's loop refuses to grade a hire that does not match the list.
- A solve already public on the problem board is held by a reservation: the brain may reserve a task's brief for the
  claimant's account and git blob at the door, but only before any attempt on that brief, and the door then refuses
  every other account and file.

What remains:

- The checker's operator (door and host) holds the files and the signing key. With the brain key it can pay any account,
  as the signer and the brain could before; alone it moves nothing.
- The brain key can still decline to hire, or hire the wrong account: the poster is refunded and the solver is not paid.
  That is liveness, not theft, and the public list shows who passed first.
- Many accounts can fill a task's places to delay it. The door caps that: one waiting attempt per account and three per
  account per task, three waiting and 24 in total per task, twelve waiting and 96 a day overall, a 24 h hold on an
  account whose file fails the lint and 1 h after a kernel rejection. Allow-listed staked workers get up to four slots
  by stake outside the unstaked caps. The worst case is a refund at the deadline.
- A solver who publishes a file before sending it can be copied anywhere; the door only orders what reaches it.

Covered by `test/OpenProofs.t.sol` (51: every branch, both single-key attacks, fuzz on wrong signer, task, worker,
result, statement, verdict, chain, board, replay after settlement, high-s twins and arbitrary bytes) and
`test/OpenProofsInvariants.t.sol` (brain key adversarial, honest checker, appeals and a signer rotation; no rule-graded
payout without the checker's pass, proven passes are the checker's, the brain's own account is never paid, escrow and
bonds held exactly, holds only for allow-listed staked workers, unheld stakes never slashed). Mutants removing each
`_requireVerdict` call are caught by the invariants; reverting `held` to the old test is caught by the unit tests.

## Obligations

Estimates are working days for one engineer who knows the code.

### Lean (brainchain-contract-proofs, after the testnet redeploy)

Existing theorems from the 3.6.0 bytes, per `strategy/2026-12/CONTRACT_PROOFS.md` in brainchain-ops (the proofs repo is
not cloned on this machine): `Gate.*` (5), `Board.setPaused_requires_guardian_or_owner`,
`Board.setGuardian_requires_owner`, `Board.setOwner_requires_owner`, `Board.pausedWord_writes`, `Board.settle_pay`,
`Board.settle_refund`, `Board.safeTransfer_call/_returned`, `Board.finalize_pays_on_acceptance`,
`Board.finalize_pays_graded`, `Board.finalize_pays_appealed`, `Board.finalize_refunds_poster`,
`Board.rule_pays_on_ruling(_by_log)`, `Board.ruleAppeal_pays_on_ruling(_by_log)`, `Board.req148(F)_returned/_inside`,
`Executor.*` (5).

1. Re-port all of them to the 3.7.0 bytes. Storage slots are unchanged (slot 5 still holds guardian and paused), but
   code offsets, the dispatcher and the entry numbering move, and `finalize`/`rule`/`ruleAppeal` gain branches. 3 to 4.
2. `Board.setVerdictSigner_requires_admin`: the only caller that returns is `DecisionLog.owner()`, as
   `Executor.setGuardian_requires_admin`. 0.5.
3. `Board.verdictSigner_writes`: slot 15 is written only by `setVerdictSigner`, as `Board.pausedWord_writes`. 1.
4. `Board.postRuleGraded_requires_signer_and_statement` and `Board.statement_set_at_post`: word 10 of the task record
   (after `pausedBefore` at word 9; `held` and `verified` are bytes 0 and 1 of word 11) is written only in `_post`. The
   second is the history argument the notes list as not attempted. 2 to 3.
5. `Board.verified_requires_signature`: every SSTORE that sets a task's `verified` byte follows an ecrecover
   STATICCALL to 0x01 on the EIP-712 digest of (id, account of `model`, `resultHash`, `statementHash`, true) whose reply
   equals slot 15. Needs the keccak image of the domain and struct and the precompile reply. 4 to 5.
6. `Board.grade_accepts_rule_graded_only_verified`, `Board.rule_pays_rule_graded_only_verified`,
   `Board.ruleAppeal_pays_rule_graded_only_verified`: the `_by_log` flags with the verified premise. 2 to 3.
7. `Board.finalize_pays_rule_graded_only_verified`: needs 6 plus the history fact that stored pay flags were set only
   when verified. 2 to 3.
8. `Board.release_iff_held`, `Board.slash_requires_held`. 1 to 2.

Total about three weeks, most of it 1, 5 and the history side.

### Brain (brainchain-app, r20 branch `set-370-brain-r16` 162d49d)

- `packages/brain/src/open-proofs.ts:409` refuses solvers outside `hireable` (staked workers the board can hire, set at
  :355 from the round's workers); on a set at or above 3.7.0 and a task with `statementHash` set, accept any signer of
  the attempt message (:51). :413 to :418 give slots by stake (`slotsFor` :44 returns 0 below the minimum), so an
  unstaked solver gets none: replace with a rule that needs no stake (for example one slot per account, the 24 h hold
  for rules rejections at :39, and a per-task cap). :422 `proofOf(text)`: refuse a fenced attempt on a rule-graded task,
  since the board pays only for the exact bytes the checker passed. 1.5 to 2.
- `packages/brain/src/loop.ts:664` (`openLean`): open only tasks whose brief's block hashes to the task's
  `statementHash`; :681 pass-over reason no longer says "staked and allowed" for rule-graded tasks. 0.5.
- `loop.ts:697` (`settleByCheck`): an accepted verdict on a rule-graded task goes through `gradeWithVerdict` with the
  typed signature; :705: a ruling or second ruling that pays calls `proveVerdict` first unless `verified`. 1.
- `packages/brain/src/chain.ts:395` add `gradeWithVerdict` and `proveVerdict`; :379 `ModelInactive` now means a house
  model or a plain task only; :186 carry `statementHash`, `held`, `verified` in the task view. 0.5.
- `packages/brain/src/lean-check.ts:18` `Oracle` gains `typedSignature`; :68 the request and the checks add `chainId`,
  `board`, `taskId`, `worker`; :130 send them; :53 accept verdict version 2 and recover the typed signature against
  `board.verdictSigner()`. 0.5 to 1.
- `packages/brain/src/desk.ts:3650` post Lean jobs with `postRuleGraded` and the statement hash of their block once the
  board is 3.7.0 or later (`createLeanJob` at :2076). 0.5.
- `packages/brain/src/evidence.ts:73`: evidence version 3 is unchanged; it hashes the JSON verdict's SHA-256, which now
  names the worker and the typed fields. 0.

### lean-check (brainchain-ops `proof-tasks-build`, ops/lean-check; signer 0xf4Dc…3f6A)

Today it signs canonical JSON with EIP-191 (`server/src/verdict.mjs:60` to :62); the board cannot check that, so the
signed payload must change.

- `server/src/service.mjs:103` to :114 (`parse`): take `chainId`, `board`, `taskId` and `worker`, and refuse a request
  whose `task` is not `keccak256(abi.encode(chainId, board, taskId))`. 0.5.
- `verdict.mjs:25` `checkId` includes `worker`; :31 `verdictOf` writes verdict version 2 with `chainId`, `board`,
  `taskId`, `worker`, `statementHash` and `proofKeccak` (keccak256 of the bytes checked). 0.5.
- `verdict.mjs:60` and `service.mjs:69` to :72: also `account.signTypedData` the `Verdict` above, with
  `accepted = outcome === "accepted"`, and return it as `typedSignature`. During a key rotation, re-sign stored verdicts
  with the new key. 0.5 plus a host redeploy.
- Recommended, closes the residual: solvers send attempts to the checker with their attempt signature, the checker
  orders them and tells the brain only order, outcome and hash, and names in the typed verdict only the account that
  signed the attempt. 3 to 5, with the brain side.

Done on brainchain-ops `lean-check-370` (merged with r21's `formal-service-board` as `lean-check-370-r21`) and
brainchain-app `set-370-open-proofs-brain`, as the intake above describes: door `src/attempts.mjs` (intake, order,
limits, reservations, list), host `server/src/attempts.mjs` (decides in order, verdict version 4, the typed `Verdict`
for the first pass only; the token `/checks` path is unchanged and never typed), brain `rule-graded.ts` (reads the list
and verifies both signatures against `verdictSigner()`), `loop.ts` (hires by the list, `gradeWithVerdict`,
`proveVerdict` before a paying ruling), `desk.ts` (`postRuleGraded` behind `LEAN_OPEN_HIRING`, which now needs
`OPEN_PROOFS`). The brain no longer takes rule-graded attempts itself, so its stake rule, slot rule and fenced-file rule
above apply only to plain tasks. End to end on anvil: `ops/lean-check/rehearsal/open-370` in brainchain-ops.

### Worker CLI and MCP

- brainchain-worker `src/standing.ts:18` and `src/chain.ts:497` to :500: do not require stake or allow-listing for a
  rule-graded task; `src/chain.ts:476` submit keccak256 of the bare Lean file; `src/chain.ts:84` and :438 read
  `statementHash` and `verified`; an optional `prove` command calls `proveVerdict` with a verdict the worker holds. 1.
- brainchain-mcp posts through the desk (`src/tools.ts:15`, `src/payments.ts:174`), so the "Lean proof" job needs no
  contract call change; `src/tools.ts:63` should say when an order is rule-graded and whether its pass is proven. 0.5.

### Verify (brainchain-verify, branch `evidence-v3-r17`)

- `tools/verify-decision/src/abi.ts:52`: the `Task` tuple gains `barRaisedAfter`, `pausedBefore`, `statementHash`,
  `held`, `verified`. 0.25.
- `tools/verify-decision/src/verify.ts:1951` (`checkOracle`): for a rule-graded task, check the record's typed signature
  against `verdictSigner()` at the grade's block and the `VerdictProven` event, rebuild `statementHash` from the brief's
  block and require `proofKeccak` to equal the task's `resultHash`. :1902 `LEAN_CHECKERS` stays the publication of the
  key. 1.

### Generated ABIs

`packages/brain/scripts/gen-abi.mjs` (`CONTRACTS_REPO=<this repo> npm run abi` in packages/brain) regenerates
`packages/brain/src/abi.ts` and `packages/site/src/explorer-abi.ts`; `packages/sdk/src/abi.ts`, the worker's
`src/abi.ts` and verify's `src/abi.ts` follow. 0.5.

### Operations

- The admin batch for each new board calls `setVerdictSigner(0xf4Dce863d7E45F14b554d4C393F04a8b02793f6A)`: 2 h on
  testnet, 48 h on mainnet. The deploy scripts cannot, since the board's signer is the admin's alone. 0.25.
- The watcher alerts on any `VerdictSignerSet`. 0.25.
