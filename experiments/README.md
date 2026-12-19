# Experiments

## SLH-DSA agent account under a 12M gas limit

The [local SLH-DSA-SHA2-192s experiment](pq-slh-account/README.md) runs the full account flow. An owner
limits a session's spending, the agent posts tasks and funds escrow, a worker signs a receipt and the owner
revokes authority. All 100 local test tokens returned after the unfilled tasks were refunded.

On 19 December 2026, [One gas short](pq-slh-account/README.md#one-gas-short) tested failed transactions
and retries. In all 65 local escrow cases, running out of gas after the token transfer rolled it back.
With one more unit of gas, the same signed instruction funded escrow once. Anvil and Geth each ran
276 transactions, including four owner cases. Both rejected every duplicate. The highest passing
gas limit in the sample was **11,546,767**.

On 17 December 2026, [Anvil](pq-slh-account/reports/gas-replay.json) and
[Geth](pq-slh-account/reports/geth-replay.json) each executed the same 207 signed transactions.
They covered 69 intents at three gas limits, with one first post per brief URI length from 0 to 64 bytes.
Both recorded a peak of **11,519,081 gas**. All receipts agreed on gas, status and logs. Raw state roots
differed because Anvil recorded empty and zero entries. [Replay with Go and xz](pq-slh-account/lean/geth-replay/README.md)
to check each transaction and both representations of state without an RPC endpoint or wallet.

This account uses a restricted 3,300-step signature profile. The [Lean results](pq-slh-account/lean/REPRODUCE.md)
describe the assumptions for the gas bounds. The SLH account has no public deployment or external audit.
The [Offchain roadmap](https://www.offchain.io/blog/news/Post-Quantum-Cryptography) informs the separation
between account authorization and the rest of the chain. BrainChain has not selected a production suite.

## PQ agent accounts

[pq-agent](pq-agent/) contains the standalone source and selected public evidence for the 6 December 2026 BrainChain testnet exercise. ML-DSA-65 root authorization granted a session key capped posting authority; the exercise posted tasks 559 and 560, verified a signed worker receipt, revoked the grant, and withdrew the unspent test tokens. The existing core contracts and deployed mainnet contracts are unchanged.

Use [REPRODUCE.md](pq-agent/REPRODUCE.md) for the public bundle instructions. The snapshot README also describes its original operations-repository layout. Copy the sibling directories outside this checkout before bootstrapping: the follow-up studies import the frozen account source, and bootstrap creates a local Git snapshot and downloads dependencies.

```sh
export_dir=$(mktemp -d "${TMPDIR:-/tmp}/brainchain-pq-evidence.XXXXXX")
cp -R experiments/pq-agent experiments/pq-evaluation experiments/pq-migration experiments/pq-followup experiments/pq-primitives experiments/pq-slh-verifier "$export_dir/"
cd "$export_dir/pq-agent"
node bootstrap.mjs
npm ci
node scripts/check-upstream.mjs
npm test
node scripts/verify-deployment.mjs reports/deployment.json --output reports/verified-again.json
node scripts/verify-receipt.mjs reports/work-receipt.json reports/receipt-context.json
npm run rehearse
cd ../pq-evaluation
npm ci --ignore-scripts
npm test
```

The commands verify the published receipt before rehearsal writes its own local receipt and context into `reports/`. Preserve the original bundle or use a separate copy for each check.

`BUNDLE.json` binds each included file and the exact public dependency revisions. Deployment, post-exercise verification and exercise reports all name source revision `d5e38cf74f565ab32ade83decc5fc4a1a020c79e` and source digest `239ac1fcc1da71e140da2a828ed3b641514640206387bf811b364c5ec9a7ded4`. That revision identifies the original source snapshot; private repository history is not included. The content digest is the reproducible comparison.

## Signature evaluation

[pq-evaluation](pq-evaluation/) adds a local ML-DSA-65 / SLH-DSA-192s comparison, 28 official NIST signature-verification sample checks against two implementations, 32 generated-key interoperability verdicts, and 34 local ML-DSA gas observations. The key-generation/signing extension exactly reproduces 20 official key-generation cases and 28 external/Pure signing cases in both implementations, with 56 additional cross-verification verdicts. Its reports bind the measured source files, public inputs and native executable versions/hashes. The frozen `pq-agent` bundle is unchanged; evaluation files are separate and are not covered by its `BUNDLE.json`.

See the [evaluation README](pq-evaluation/README.md) for exact commands, fresh output paths, OpenSSL capability requirements and the compatible Anvil calibration. The NIST corpus is downloaded into an ignored cache when requested; neither that cache nor native binaries are included here. Existing reports are not overwritten. The default installed Anvil used during this study failed the required Cancun gas calibration, so select a compatible executable before repeating resource measurements.

These are sample checks and local observations, not NIST certification, a security audit or an onchain SLH-DSA implementation. Pure signatures over the synthetic benchmark digest use an explicit nonempty context, which differs from the deployed account's empty context. Native interoperability and local CPU timings do not establish EVM costs or whole-chain quantum resistance.

## Migration and escrow follow-up

[pq-migration](pq-migration/README.md) rehearses an orderly handoff between two immutable ML-DSA accounts while both roots work. It covers revoked old grants, liquid funds, new session and worker contexts, delayed refunds to the old poster, and a session-spend race invalidating a stale inventory. Both roots sign an offchain certificate; the existing contracts do not enforce it as an atomic migration. Lost-root recovery and cross-algorithm migration remain planned.

[pq-followup](pq-followup/README.md) narrowly handles the original public tasks 559 and 560. Its retained six-case test uses a local fork at public block 8356 behind a read-only RPC proxy. It checks timeout gating, canonical refund events, third-party finalization, journal replay and a race after durable signing. The fork report remains local evidence. The separate [public cycle report](pq-followup/reports/public-cycle.json) now verifies actual refunds of both tasks and the final PQ-authorized 20-token withdrawal. All 100 funded tUSDG returned to the original recipient, the account and original escrow are empty, and revocation/spend counters remain intact. Both refunds had already been finalized by another sender when this session inspected the eligible state. The earlier nonce-3 inspector now correctly stops; use the complete-cycle verification command.

## Hash primitives

[pq-primitives](pq-primitives/README.md) checks unmodified, source-pinned SHA-512 and SHAKE256 implementations against 27 selected official NIST cases and 65 boundary/composition cases. Independent hash outputs, EVM calls and mined traces agree. Exact compiler settings matter: SHA-512 uses the legacy pipeline, SHAKE256 uses IR, and each runtime fits the EVM code-size limit. The earlier SHA-512 IR candidate was oversized. Local primitive gas includes wrapper overhead and cannot be extrapolated to a full SLH-DSA verifier or public-chain fees.

These sibling studies retain their own source hashes and local evidence. They do not change the original 56-file bundle, deployed account or core contracts. Follow each README for fresh output paths, dependencies and the difference between local fixtures, fork observations and public transactions.

## Compiler dependency profiles

For fresh primitive or full-verifier runs, apply the tested `tmp` 0.2.7 manifest profile from [pq-primitives/BUILD_PROFILES.md](pq-primitives/BUILD_PROFILES.md) or [pq-slh-verifier/BUILD_PROFILES.md](pq-slh-verifier/BUILD_PROFILES.md) in an external copy before `npm ci`. Both probes passed again with identical contract bytecode. The original root manifests preserve historical source hashes and include an older dependency with published advisories; those instructions explain its limited observed reachability and the patched profile.

## Full SHA2-192s reference

[pq-slh-verifier](pq-slh-verifier/README.md) implements a standalone SLH-DSA-SHA2-192s Pure verifier for a local EVM. Its 35 general and two fixed-context cases pass, including the 14 selected official signature-verification samples. A separate transcript checks intermediate roots; applicable final verdicts agree with Noble and OpenSSL. Its 7,999-byte runtime fits the code-size limit, and oversized fields are rejected before memory copying. The [code/evidence review](pq-slh-verifier/REVIEW.md) states its scope and limits.

Execution cost prevents using this reference under the current account relay profile: the retained valid fixed-context fixture used 38,706,094 gas and exhausted both 12-million and 30-million comparison budgets. Those failures have no verification verdict. Successful measurements use an enlarged 80-million transaction / 100-million block local envelope, not a BrainChain network-fit claim. No account integration, public deployment, full conformance certification or external audit is implied. Separate optimization and coverage studies follow below.

The separate [temporary-buffer experiment](pq-slh-verifier/MEMORY.md) reduces the same valid fixture to **35,904,277 gas**, a **7.24%** saving. All 37 paired cases, 35 intermediate transcripts and 20 allocation/composition cases pass. Both explicitly pinned dependency profiles reproduce identical bytecode and gas, with the original reference preserved. The variant still exceeds the 12M relay profile; further optimization, account binding and independent security review remain planned.

## Prefix reuse and broader valid-signature coverage

[pq-slh-prefix](pq-slh-prefix/README.md) reuses the unpadded SHA-512 state after the fixed seed block. The same valid fixture now uses **22,981,400 gas**, **40.63% less** than the reference and **35.99% less** than the memory variant. An actual local transaction succeeds with a 30M limit; a 12M transaction exhausts gas without a verdict. The 11,218-byte runtime fits the checked code-size limit. All 37 three-way comparisons, 35 intermediate transcripts, 63 continuation cases, 20 composition cases and 14 additional official valid signatures pass. Internal review independently reproduced compilation and a separate 63-case EVM continuation harness; it is not an external audit.

[pq-slh-coverage](pq-slh-coverage/README.md) isolates those 14 additional official valid signatures from 14 distinct keys, checking both unchanged earlier verifiers against Noble, OpenSSL and an independent Nodecrypto transcript. A fresh export reproduces all 28 mined verifications, 28 EVM transcripts, bytecode and receipt gas. The fixture retains public verification inputs only; complete NIST source hashes and extraction commands are provided.

## Sampled fixed intents below 12M

[pq-slh-budget](pq-slh-budget/README.md) reduces the same fixed 32-byte intent fixture to **11,109,359 gas**, with a successful local transaction capped at **12,000,000 gas**. All **32 fresh-key intent samples** pass actual transactions under that cap, using **11,103,722–11,238,475 gas**. The runtime is **20,918 bytes**. Packed SHA-512 scheduling and independent FORS lanes, reused temporary memory and direct SHA-256 precompile calls preserve the retained signature/transcript results.

The package retains 37 paired cases, 35 intermediate transcripts, 63 continuation cases, 20 helper compositions, 63 triple compositions and 38 full-hash cases, plus the 14 additional official valid signatures. The largest generic-message sample still costs **13,397,482 gas**. [Reproduction commands](pq-slh-budget/README.md#reproduce) pin the compiler, dependencies, native executables and fixtures; [internal review](pq-slh-budget/REVIEW.md) describes the checks and their limits.

The original measured packages remain unchanged. These standalone measurements cover sampled verifier calls
for the fixed 32-byte research context. The separate [account experiment](pq-slh-account/README.md) adds a
capped verifier, account and receipt integration, local relaying and gas analysis. Public-chain fees,
conformance certification, migration, recovery and external cryptographic review remain open.

## Public ML-DSA-65 experiment scope

This is an unaudited account experiment, not a quantum-resistant chain. The Keccak helper is pinned bytecode with no available upstream source generator. The root is immutable with no rotation or lost-root recovery. Negative checks are recorded `eth_call` summaries; their full signed calldata is excluded. Receipt verification authenticates the statement and expected context, not correct work, acceptance or payment. Parent-chain finality, sequencing, bridges, contract administration and existing worker settlement remain separate assumptions. Follow the [public roadmap](https://usebrainchain.com/roadmap#quantum) for remaining work.
