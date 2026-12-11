# Local SLH-DSA-SHA2-192s verifier

This package implements and measures a complete, unaudited SHA2-192s verification transcript on an isolated EVM. It does not modify the deployed ML-DSA accounts, select a production suite, or establish quantum resistance for the chain.

## Reproduce

Use Node.js 24 or later, official Anvil **1.5.1**, and OpenSSL with SLH-DSA in its default provider. The retained run used OpenSSL **3.6.3**; executable hashes and runtime versions are recorded in the report.

```sh
cd ops/pq-slh-verifier
npm ci --ignore-scripts
npm test
npm run probe -- \
  --anvil /path/to/anvil \
  --openssl /path/to/openssl \
  --out reports/new-verifier.json
```

The probe refuses an existing output before starting work. It launches a nonforked loopback node, funds a generated Ethereum wallet locally, and generates fresh SLH signatures in memory. It accepts no RPC endpoint or operator-key input. Fresh signatures can change gas observations between runs.

The checked-in public fixtures can be independently regenerated from the pinned NIST corpus:

```sh
npm run prepare:vectors -- --out /tmp/brainchain-slh-vectors.json
shasum -a 256 /tmp/brainchain-slh-vectors.json
```

Expected fixture SHA-256: `a3f1ea7f80a1451a66dc70d9cd0cfc7b8e8f3cbd26e717280453e3bca6bc14c5`. Preparation checks the complete upstream files before extraction; it uses the sibling cache when available or fetches the pinned public NIST files. The probe itself checks the extracted fixture hash.

## Scope

The exact parameter set is `n=24, h=63, d=7, h′=9, a=14, k=17, w=16, len=51, m=39`: public keys are **48 bytes** and signatures **16,224 bytes**. `verifyPure` accepts messages up to **8,192 bytes** and contexts up to **255 bytes**. It applies Pure framing `00 || contextLength || context || message` exactly once.

`verifyDigest` accepts a 32-byte payload with the fixed 37-byte context `brainchain.slh-dsa-sha2-192s.local.v1`. This is a local research adapter without account, chain, action, nonce, expiry or spending-policy binding. Prehash verification and other parameter sets are unsupported.

The transcript exposes the message digest, tree/leaf indices, FORS root, seven XMSS roots and WOTS chain-step count. Fresh typed address constructors implement the 22-byte big-endian compressed addresses, including cleared type-specific fields.

## Retained results

[The report](reports/verifier.json) has SHA-256:

`3bde41a228b6def502181957e885ec8dc839d738c702902f33994309c4464a2c`

All **35 generic cases and two fixed-adapter cases** completed with the expected verdict. These include all **14 official external/Pure group-21 samples: two accepted and 12 rejected**. Intermediate transcripts match the separately written Nodecrypto implementation. Applicable cryptographic cases also agree with Noble and OpenSSL; local shape-policy cases are recorded separately. Three JavaScript tests pass.

Compilation uses Solidity **0.8.28**, Cancun, optimizer **200**, the non-IR pipeline and disabled metadata suffixes. The runtime is **7,999 bytes**. Vendored SHA-512 sources and license notices remain byte-identical to their pinned upstream versions.

| Observation | Receipt gas | Outcome |
| --- | ---: | --- |
| Fresh valid 32-byte fixed-context adapter | 38,706,094 | `true` |
| Same fresh fixture through generic Pure interface | 38,708,124 | `true` |
| Valid official case 282, 8,192-byte message | 42,032,757 | `true` |
| Largest completed case, official case 287 | 42,663,905 | `false` |
| Valid fixed-adapter fixture under 12M limit | 12,000,000 | Mined out of gas; no verdict |
| Same valid fixture under 30M limit | 30,000,000 | Mined out of gas; no verdict |

The successful measurements use a deliberately enlarged **80M transaction / 100M block** local envelope. The 12M comparison matches the existing ML relay profile; 30M is only a comparison budget. None is asserted to be a public network cap. Gas exhaustion is retained as status zero with `verificationResult: null`, never as an invalid-signature verdict.

Review found that the original entry points copied dynamic inputs before checking their bounds. External calldata guards now run first. Four 128 KiB key/signature/message/context regressions require less than 20,000 execution gas after subtracting exact Cancun calldata intrinsic gas; observed execution was **1,399–1,435 gas**.

## Remaining work

Independent cryptographic audit, broader positive/adversarial coverage, malformed-ABI testing, memory high-water measurement and optimization remain. Fixed loop counts are not a worst-case gas bound. Prefix-state reuse and allocation changes need separate transcript, memory and compiler review. The retained implementation uses the upstream SHA-512 scratch-memory convention; passing these tests is not a formal safety proof.

Fresh suite-bound accounts, replay protection, delegation, receipts, custody and migration require a separate integration. These local receipts establish neither Nitro fees nor public deployment readiness. No public transaction or account migration occurred.

## Primary sources

- [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf): Table 2, Pure verification, compressed addresses and SHA2 instantiation.
- [Pinned NIST ACVP signature-verification corpus](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigVer-FIPS205): external/Pure group 21, cases 281–294.
- [Pinned SCL SHA-512 implementation](https://github.com/get-smooth/crypto-lib/blob/5d261bd33446a6eb974f4478e36ff7dacf924120/src/hash/SCL_sha512.sol): exact provenance and retained notices in [upstream.json](upstream.json).
- [Official Anvil 1.5.1 release](https://github.com/foundry-rs/foundry/releases/tag/v1.5.1).
