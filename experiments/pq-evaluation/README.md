# Offline post-quantum signature comparison

This isolated harness compares ML-DSA-65, SLH-DSA-SHA2-192s and SLH-DSA-SHAKE-192s using `@noble/post-quantum` **0.7.1**. It does not import, change or deploy the ML-DSA agent account. It uses synthetic ephemeral keys and makes no network requests during benchmarking.

```sh
npm ci --ignore-scripts
npm test
npm run benchmark -- --samples 5 --warmup 2 --out reports/new-benchmark.json
```

The recorded report is [reports/benchmark.json](reports/benchmark.json). An existing report is never overwritten; use `npm run benchmark -- --out reports/another-run.json` for another run. The tests verify the checked-in report, its exact harness/package hashes, its public fixtures and rejection behavior. Installing packages needs access to the package registry unless already cached; executing the benchmark does not.

## Method

Every suite signs the same 32-byte SHA-256 digest of a fixed synthetic intent label, using the same explicit context. This is the pure signature API over that payload, not the standardized prehash-signature API. The nonempty evaluation context differs from the deployed ML-DSA account's empty context. The digest is synthetic and does not authorize an account action.

Each suite runs sequentially with one complete warmup round followed by three measured rounds by default. Each round generates a fresh key, signs once with the library's default hedged randomness, then verifies once. `performance.now()` measures each synchronous operation separately, including key-generation and signing randomness. Assertions, negative checks and hex serialization are outside those intervals. Use `--samples` (3–50) and `--warmup` (1–5) for longer runs.

Every warmup and measured round must verify its signature and reject a flipped message bit, a flipped signature bit and a different context. Failure prevents a successful report. The report retains individual timing samples, summaries and one public verification fixture per suite. Secret-key buffers are overwritten in `finally`; JavaScript and library internals prevent any guarantee that all memory copies are erased. No seed or secret key is written or logged, and no machine hostname or home path is collected.

## Interpretation

The recorded run used Node 24.14.0 on an Apple M4 Pro, with two warmups and five measured rounds per suite (`npm run benchmark -- --samples 5 --warmup 2`). Other coordinated browser, vector and local-chain workloads were paused during this run; operating-system load was not isolated. Median times in milliseconds:

| Suite | Public key bytes | Signature bytes | Key generation | Sign | Verify |
| --- | ---: | ---: | ---: | ---: | ---: |
| ML-DSA-65 | 1,952 | 3,309 | 1.339 | 6.874 | 1.601 |
| SLH-DSA-SHA2-192s | 48 | 16,224 | 169.925 | 1,801.718 | 1.708 |
| SLH-DSA-SHAKE-192s | 48 | 16,224 | 793.721 | 7,197.083 | 6.249 |

All five measured rounds per suite passed positive verification and each of the three rejection checks. Warmup checks also passed. The report tests reverify the retained public fixtures and test additional alterations. Memory use and isolated cold-start timing were not measured.

Measured byte counts are the actual canonical public-key and signature arrays returned by the library. They exclude ABI encoding, expanded onchain verifier keys, account envelopes, transaction overhead and data-availability costs. This harness makes no EVM gas or fee estimate.

Timings describe one JavaScript implementation on one host, with a small sample count. They do not establish production latency, onchain verification costs, independent FIPS validation or a security audit. An onchain SLH-DSA account remains unbuilt; changing the deployed account's signature suite requires separate implementation and verification work.

API behavior is documented in the [pinned library README](https://github.com/paulmillr/noble-post-quantum/blob/0.7.1/README.md). The standards are [FIPS 204 for ML-DSA](https://csrc.nist.gov/pubs/fips/204/final) and [FIPS 205 for SLH-DSA](https://csrc.nist.gov/pubs/fips/205/final).

## Independent verification

The [candidate review](CANDIDATES.md) records exact standard parameters, source revisions and the missing EVM primitives. No exact 192s EVM verifier was verified in that bounded review; the deployed account still uses ML-DSA-65.

[check-vectors.mjs](check-vectors.mjs) verifies all 28 external/Pure SHA2-192s and SHAKE-192s sample cases from a pinned NIST ACVP corpus against both Noble and OpenSSL. Its [retained report](reports/vectors.json) records 4 accepts and 24 rejects, including malformed signatures. Source byte lengths, SHA-256 hashes, Git blob IDs, group IDs and case counts must match. These sample checks are not a NIST validation certificate or complete FIPS conformance testing.

Use OpenSSL 3.5 or later with both suites available in its default provider. Set the executable path for your installation; the tool checks capability and records the actual version and binary hash. It does not record your executable path. The default OpenSSL on a machine may lack these algorithms.

```sh
npm run check:vectors -- --openssl /path/to/openssl --out reports/new-vectors.json
npm run check:vectors -- --openssl /path/to/openssl --offline --out reports/new-vectors-offline.json
node check-interop.mjs --openssl /path/to/openssl --out reports/new-interop.json
```

The first vector run downloads exact public files into `.cache/nist-slh-dsa`; the offline run validates that cache again. The cache is ignored by Git. Each output must be a new path.

The [interoperability report](reports/interop.json) covers Noble-generated benchmark fixtures and fresh OpenSSL-generated keys for both SLH suites. Both implementations verify both origins and reject changed messages, contexts and signatures: 16 cases and 32 matching verdicts. Native private keys exist only in a temporary directory with restricted permissions and are removed after the run. The report retains public evidence only. Both directions use Pure signatures with the explicit evaluation context; no prehash API is substituted.

## Official key generation and signing

[check-keygen-signing.mjs](check-keygen-signing.mjs) extends the same pinned NIST ACVP corpus to 20 key-generation cases and 28 external/Pure signature-generation cases across SHA2-192s and SHAKE-192s. Noble and OpenSSL exactly reproduce every supplied public/private key and signature. Signing includes 14 deterministic and 14 hedged cases with supplied test randomness; 56 cross-verification verdicts also agree. The [retained report](reports/keygen-signing.json) contains public outcomes and source hashes, not key bytes.

```sh
node check-keygen-signing.mjs --openssl /path/to/openssl --out reports/new-keygen-signing.json
node check-keygen-signing.mjs --openssl /path/to/openssl --offline --out reports/new-keygen-signing-offline.json
```

The recorded run used OpenSSL 3.6.3. The tool checks the required seed and test-entropy capabilities; an older implementation may verify signatures yet lack these test-generation controls. Four exact input files are checked by byte length, SHA-256, Git blob ID and selected group/case counts. The ignored cache contains official public test seeds and private-key fixtures. These must never be treated as operational keys. Native temporary key files are restricted and removed after execution.

The test-entropy option is for these fixtures only. This experiment does not test production entropy, randomized-signing distributions, internal/prehash interfaces, every parameter set, or FIPS-module certification. The benchmark package and frozen agent source remain unchanged.

The separate [onchain primitive probe](../pq-primitives/README.md) checks the SHA-512 and SHAKE256 building blocks required by these candidates. It is not a full SLH-DSA verifier.

## Local ML-DSA resource measurements

[mldsa-resources.mjs](mldsa-resources.mjs) measures the frozen account and real verifier on an ephemeral loopback Anvil chain. Install the prototype's pinned dependencies and Foundry first. It accepts a local Anvil executable and a fresh output path; it accepts no endpoint, public-chain or operator-key input.

```sh
npm run measure:mldsa -- --anvil /path/to/compatible/anvil --out reports/new-mldsa-resources.json
```

The [retained report](reports/mldsa-resources.json) contains 34 input shapes, mined receipts, decoded outcomes and call-trace counts. Each case restores an isolated snapshot and has an 8-million-gas limit. This run observed a valid direct verification at 1,752,268 gas and a valid delegated post at 2,078,814 gas. Wrong-length keys/signatures and policy failures stopped before invoking the verifier. A challenge mutation with a correctly sized signature still cost about 1.81 million gas through the account; random invalid signatures can fail earlier and are not a worst-case proxy.

Three direct-verifier calls with 32/64/128 KiB messages exhausted gas inside the helper. The highest observed receipt used 7,933,335 gas. These are explicit resource-exhaustion outcomes, not successful signature rejection verdicts. The account itself passes a 32-byte intent digest to the verifier. Its large altered-URI case still exercises calldata and hashing costs. Observed maxima from one generated-key sample are not a proven worst-case bound or Nitro fee measurements.

The runner first checks Cancun gas accounting with a 1,024-byte nonzero-data EOA call: exactly 37,384 gas. The installed Anvil 1.8.1 binary returned 61,960 despite reporting Cancun, matching the later calldata-floor rule; that run was rejected. An isolated official Anvil 1.5.1 passed calibration and produced the retained evidence. No global installation was changed. The calibration checks this gas rule, not every aspect of EVM conformance.

For the recorded macOS arm64 run, the [official Foundry 1.5.1 archive](https://github.com/foundry-rs/foundry/releases/download/v1.5.1/foundry_v1.5.1_darwin_arm64.tar.gz) had SHA-256 `b3bf1752be066e0877911721e0624058171c88fc5616e228937fe4620b41c40d`; its extracted Anvil binary had SHA-256 `ecbb4b717269b7d59602dbc3fe73927b7cb29cc56b7a5a3e00d89fef2c91cc18`. Other platforms need their corresponding official artifact and recorded provenance. The report records the compiler, source digest, dependency revisions and measured binary versions/hashes.

Receipt gas includes calldata intrinsic gas. Traces distinguish account prechecks, verifier execution and nested out-of-gas. The local transaction hashes disappear when Anvil exits; they are not public-chain evidence. This study does not audit the cryptographic implementation, reproduce the missing Keccak-helper source generator, or establish whole-chain quantum resistance.
