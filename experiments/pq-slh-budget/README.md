# SLH verification within the sampled 12M budget

This local SLH-DSA-SHA2-192s experiment verifies the retained 32-byte payload fixture in **11,109,359 gas**, down from 22,981,400 in the prefix-reuse version. An actual transaction signed with a **12,000,000 gas limit** succeeds and returns `true`. All **32 additional samples**, each using a fresh key and 32-byte payload, also succeed in actual 12M transactions.

| Retained measurement | Receipt gas |
| --- | ---: |
| Previous prefix implementation, same fixture | 22,981,400 |
| Current implementation, same fixture | **11,109,359** |
| 32 fresh-key, fixed-context samples | **11,103,722–11,238,475** |
| Largest additional official generic-message sample | **13,397,482** |

The candidate runtime is **20,918 bytes**, within the checked 24,576-byte limit. Receipt gas includes transaction intrinsic gas; the fixed adapter's calldata is 16,452 bytes. These measurements cover verifier calls on an isolated local EVM. They do **not** establish that every valid input, an outer account call or a complete relay transaction fits 12M. Generic message verification can still exceed that budget.

The [retained report](reports/budget.json) has SHA-256 `009ca7afe1b6a106e001e3b2f09ec1fd4f95df7c47daeea47bd78f1bafb0009f`. It binds 36 source/fixture files, compiler inputs, native executables and the installed dependency inventory. Existing measured packages and vendor files remain unchanged; [baseline.json](baseline.json) pins the copied reference material.

## Implementation

Public keys remain **48 bytes**, signatures **16,224 bytes**, and parameters remain those of FIPS 205 SLH-DSA-SHA2-192s. Pure framing is `00 || len(context) || context || message`. The generic interface retains its 8,192-byte message and 255-byte context limits. The fixed adapter verifies a 32-byte payload with the existing 37-byte research context `brainchain.slh-dsa-sha2-192s.local.v1`.

The implementation reuses the unpadded seed-prefix state, computes two consecutive scalar SHA-512 schedule words together, and evaluates three independent FORS nodes in packed lanes. It uses that same optimized SHA-512 core for Hmsg. WOTS chains reuse an exact 110-byte input buffer for the standard SHA-256 precompile at `0x02`, requiring call success and exactly 32 output bytes. The affected entry points are `view`; their argument types, result types and selectors are unchanged. Temporary arrays and scratch memory are reclaimed after scalar results have been extracted.

[ARITHMETIC.md](ARITHMETIC.md) explains lane independence, carry bounds, padding and allocation lifetimes. [derivation.json](derivation.json) records the source ancestry, exact parameter geometry, compiler settings and implementation changes. [REVIEW.md](REVIEW.md) records internal review and its limits; it is not an external audit.

## Retained checks

- **37 paired verification cases and 35 intermediate transcripts** match the previous prefix implementation, including the original 14 official signature-verification samples. Previous bytecode and gas must reproduce exactly.
- **14 additional official valid signatures**, from 14 distinct keys, pass the candidate and independent Noble, OpenSSL and Nodecrypto transcript checks. These include generic message/context boundaries; their largest observed cost exceeds 12M.
- **32 fresh-key samples** in [intents.json](intents.json) use the adapter's exact payload width and context. Each passes the independent signature/transcript checks and a mined transaction capped at 12M.
- **63 continuation cases, 20 helper-composition cases and 63 triple-compression cases** check raw cached states, digest outputs, lane independence/permutation, dirty padding, live caller memory, allocator restoration, the zero slot and newly allocated zero bytes.
- **38 full SHA-512 cases**, including nine official NIST samples, check complete digests against Node, Noble and OpenSSL. Retained boundaries include 111/112-byte padding and the maximum 8,521-byte framed Hmsg input. The internal helper accepts up to 16,384 bytes; that limit is outside this retained suite.

These are retained samples and regression checks, not exhaustive conformance certification, a memory-safety proof or a worst-case gas bound.

## Reproduce

Use a fresh copy of this complete directory, Node.js 24 or newer, and the exact native builds below. The package is self-contained; no sibling package installation is required.

```sh
npm ci --ignore-scripts
npm test
node probe.mjs \
  --anvil /path/to/anvil-1.5.1 \
  --openssl /path/to/openssl-3.6.3 \
  --out reports/new-budget.json
```

| Executable | Required SHA-256 |
| --- | --- |
| Anvil 1.5.1 | `ecbb4b717269b7d59602dbc3fe73927b7cb29cc56b7a5a3e00d89fef2c91cc18` |
| OpenSSL 3.6.3 | `103fc7706cf6646f226d96f29242d81890363499afc730e7ef1fadd64b3a123c` |

The runner refuses an existing output and checks the exact source, fixture, compiler, oracle-module and native-binary pins. It starts its own nonforked loopback Anvil node, accepts no RPC endpoint or operational-key input, and funds an ephemeral local sender. A 1,024-byte nonzero calibration call must consume 37,384 gas under Cancun. Native executable hashes do not pin shared libraries or the operating system.

The candidate uses Solidity **0.8.28**, the legacy pipeline, **10,000 optimizer runs**, Cancun and disabled bytecode metadata. The previous prefix build retains its original 200-run settings. Dependencies pin Noble post-quantum 0.7.1, Noble hashes 2.4.0, ethers 6.17.0, solc 0.8.28, tmp 0.2.7 and ws 8.23.0. General comparisons use enlarged 80M transaction / 100M block limits; the fixed-fixture and fresh-key budget checks use separately signed 12M transactions on that same isolated node. None of these settings is asserted to be a public-chain limit or Nitro fee estimate.

## Fresh sample preparation

[prepare-intents.mjs](prepare-intents.mjs) generates 32 random test keys, payloads and hedged signatures. To inspect another sample set without replacing the retained fixture:

```sh
node prepare-intents.mjs --out /tmp/brainchain-slh-new-intents.json
```

The retained [intents.json](intents.json) has SHA-256 `8bdfce0c9796f0a5b7b2fa5da342c6df222d4d80ad9c655075f5c579a8edc1ac`. It contains public verification inputs only. Regeneration produces different samples; the retained probe intentionally pins the existing fixture, so a new set needs a separately reviewed measurement profile. Test signing keys, seeds and signing entropy are not persisted. Clearing the caller-held secret buffers is not a process-wide memory-erasure guarantee.

## Scope

The 32-byte adapter is a local candidate for agent authorization. It does not enforce an account policy, bind a payload to an account/chain/nonce by itself, or replace the deployed ML-DSA account. Account and receipt integration, replay-domain binding, migration/recovery, actual relay costs and external cryptographic review remain separate work. The sample maxima do not guarantee that all possible 32-byte intents fit the budget.

This package is unaudited. It makes no production-suite selection, public-chain deployment, whole-chain quantum-resistance or “quantum proof” claim. Memory high-water use remains unmeasured; restoring the allocator does not shrink EVM memory or reclaim caller-owned buffers.
