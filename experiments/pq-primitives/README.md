# EVM hash primitives for SLH-DSA candidates

This local probe evaluates unmodified SHA-512 and SHAKE256 implementations as building blocks for SLH-DSA-SHA2-192s and SLH-DSA-SHAKE-192s. It does not implement SLH-DSA verification or deploy anything to a public chain.

```sh
npm ci --ignore-scripts
npm run probe -- --anvil /path/to/anvil-1.5.1 --openssl /path/to/openssl --out reports/new-primitives.json
```

The [retained report](reports/primitives.json), SHA-256 `ea286bd1b10548d79364165e5c2d72260ff95b553046e8184eb241dd7f81b2fd`, passes 92 cases: 27 selected official NIST CAVP cases and 65 synthetic cases. Noble 2.4.0, OpenSSL 3.6.3, EVM calls and mined transaction trace outputs agree. The report retains exact inputs, expected outputs, compiler profiles, source/library/binary hashes, calldata costs, receipts and traces' checked outcomes. It contains no operational keys.

## Source and build profile

The [source manifest](upstream.json) pins byte lengths, SHA-256 and Git blob IDs. All vendored source and original notices are preserved. SHA-512 comes from [get-smooth/crypto-lib at 5d261bd](https://github.com/get-smooth/crypto-lib/tree/5d261bd33446a6eb974f4478e36ff7dacf924120); SHAKE256 comes from [pq-mldsa-verifier at 6518ba2](https://github.com/shaibuafeez/pq-mldsa-verifier/tree/6518ba2ed1cdcb73a3cc592188240599e61f260b). Neither is treated as audited by this experiment. The unused SHA-512 imports retain their upstream notices, including the Apache-2.0 notice in LibBytes.

Solidity 0.8.28 targets Cancun with optimizer runs 200 and metadata disabled. Each wrapper is compiled separately: SHA-512 uses the legacy pipeline, SHAKE256 uses IR. Runtime sizes are 3,249 bytes for SHA-512, 4,400 for SHAKE256 and 3,493 for the SHA-512 composition test, all within the 24,576-byte limit. The attempted SHA-512 IR build was 37,004 bytes; its composed variant also failed with a Yul stack error. No upstream assembly was relabeled memory-safe or changed to force compilation. Compiler choice is part of the retained experiment.

The runner starts a nonforked loopback Anvil 1.5.1 and first verifies Cancun intrinsic gas: a 1,024-byte all-nonzero call must consume 37,384 gas. All calls and signed transactions have a 10-million-gas limit. Source and binary hashes are rechecked before a successful report is written; existing output paths are refused.

## Correctness and cost observations

Tests cover empty inputs, SHA-512 padding around 111/112 and 127/128 bytes, SHAKE absorption around 135/136/137 bytes, endian-sensitive patterns and output squeezing across 136 bytes. SHA-512 composition checks consecutive hashes, deliberately dirty unused padding, unchanged input bytes and a live-memory sentinel. Wrapper inputs are bounded at 2,048 bytes and SHAKE output at 273 bytes.

Selected local gas observations:

| Primitive / input bytes / output bytes | Receipt gas | Execution plus wrapper gas |
| --- | ---: | ---: |
| SHA-512 / 116 / 64 | 110,619 | 87,383 |
| SHA-512 / 198 / 64 | 112,227 | 87,623 |
| SHA-512 / 558 / 64 | 244,303 | 213,983 |
| SHA-512 / 1,374 / 64 | 510,226 | 466,950 |
| SHAKE256 / 80 / 24 | 359,288 | 336,472 |
| SHAKE256 / 104 / 24 | 368,495 | 345,263 |
| SHAKE256 / 464 / 24 | 1,257,872 | 1,228,912 |
| SHAKE256 / 1,280 / 39 | 3,078,463 | 3,036,559 |

Execution plus wrapper gas subtracts calldata intrinsic gas. It still includes ABI decoding, bounds checks, dispatch, memory allocation and result encoding. These one-shot hashes include complete prefixes; optimized SLH implementations can cache prefix states. Do not multiply these figures into a full-signature estimate or treat them as public Nitro fees.

For the SHA2-192s candidate, FIPS 205 uses SHA-256 for PRF/F, SHA-512 for H/T_l, and SHA-512 plus MGF1-SHA-512 for H_msg. PRF_msg uses HMAC-SHA-512 during signing. The SHAKE-192s candidate uses SHAKE256. EVM Keccak256 is not a substitute. See [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final) and the [candidate review](../pq-evaluation/CANDIDATES.md).

Next work is the full standard transcript and verifier, external official signature vectors, malformed-input/resource tests, review of implementation and compiler assumptions, and an actual capped-account/receipt workflow. Selected primitive vectors do not establish exhaustive conformance, a worst-case gas bound, memory safety in every caller, FIPS certification or whole-chain quantum resistance.
