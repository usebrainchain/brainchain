# SLH-DSA candidate reconnaissance

Reviewed 2026-12-06. This is a comparison plan, not a production suite selection or an on-chain SLH-DSA result. The deployed ML-DSA account source was not changed.

## Engineering choice

Start the separate `ops/pq-evaluation` harness with **Pure SLH-DSA-SHA2-192s and Pure SLH-DSA-SHAKE-192s**, using pinned noble 0.7.1 and OpenSSL as independent implementations. Validate official NIST vectors, then test signatures in both directions over the same 32-byte agent digest, with an explicit context. Measure signing/verification latency, bytes, memory and cold/warm runs separately. Retain ML-DSA-65 as the deployed baseline; do not make a production choice from CPU timings.

No exact SHA2-192s or SHAKE-192s EVM verifier was verified in the repositories examined. This is a bounded search result, not proof that none exists. The next on-chain step needs a separately reviewed hash implementation and a complete standard-parameter port; it is not an account configuration switch.

Both candidates are FIPS 205 category 3: 48-byte public key, 96-byte secret key, 16,224-byte signature, 72-byte key-generation seed. Their parameters are n=24, h=63, d=7, h′=9, a=14, k=17, w=16, m=39. [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final), [pinned noble parameter declarations](https://github.com/paulmillr/noble-post-quantum/blob/a23736036d4d5b34dd3a9e0ee312fd43d00154ac/src/slh-dsa.ts)

**Important EVM constraint:** SHA2-192s uses SHA-512 for H_msg/MGF1 and multi-block tweakable hashes as well as SHA-256. A verifier for SHA2-128s that uses only the SHA-256 precompile cannot become SHA2-192s by changing lengths/constants. SHAKE-192s requires actual SHAKE256; EVM `keccak256` is not a substitute. Neither reviewed Solidity baseline implements these missing primitives. Reusing the existing ML-DSA Keccak helper would also retain its documented missing-generator provenance limitation. Benchmark hash primitives and establish reproducible source before choosing an EVM implementation direction. [pinned SHA2 instantiation](https://github.com/pq-code-package/slhdsa-c/blob/dbfe42e6b0268ba31d568166550ee5bffa3be67d/slh_sha2.c), [pinned noble SHAKE/SHA2 instantiations](https://github.com/paulmillr/noble-post-quantum/blob/a23736036d4d5b34dd3a9e0ee312fd43d00154ac/src/slh-dsa.ts)

## Reproducible source candidates

| Source pinned during this review | What it actually implements | Use and limits |
| --- | --- | --- |
| [Quantum Smart Wallet verifier, 868d1d1](https://github.com/andreysobol/quantum-smart-wallet/blob/868d1d11b8c24f7b787bc9db4b10bfb44743e9e6/slhsol/src/SlhDsaSha2_128s.sol) | Pure FIPS 205 SHA2-128s, explicit context up to 255 bytes, SHA-256 precompile; 32-byte key / 7,856-byte signature | Best readable Solidity baseline to inspect. MIT. Foundry pins Solidity 0.8.26, Cancun, optimizer 200, via-IR; uses MCOPY. Tests include message/key/context/length/mutation rejection. Research/unaudited; **not 192s**. Tests use its Rust-generated fixtures, so direct official-vector coverage must be added. Repository source read, not built in this reconnaissance. |
| [Kyvanta verifier, f360909](https://github.com/SHLOK333/Kyvanta/blob/f3609097280e54fa7e1cf0415e0546b91e5fccad/contracts/src/SlhDsaSha2128s.sol) | SHA2-128s only, despite its Rust code supporting all 12 sets | Secondary independent Solidity reference. Source declares MIT OR Apache-2.0. Solidity 0.8.28, optimizer 1,000,000, via-IR. Research prototype; Solidity tests are derived through its Rust implementation. Do not copy its reported native-precompile costs as deployed BrainChain costs. |
| [SPHINCS- SHA2-128-24, 61b63f1](https://github.com/nconsigny/SPHINCS-/blob/61b63f1aa07c630747db080f65fc5f9e23141d2d/src/sha/SLH-DSA-SHA2-128-24verifier.sol) | Source identifies SP 800-230 parameters n=16, h=22, d=1, a=24, k=6, w=4; 3,856-byte signature, empty-context external framing | Different parameter set from both requested FIPS 205 192s suites. Its Keccak/C-series and leanSPHINCS variants are also not interchangeable with SHAKE-192s. Useful engineering reference, not a drop-in standardized 192s candidate. |
| [noble 0.7.1, a237360](https://github.com/paulmillr/noble-post-quantum/tree/a23736036d4d5b34dd3a9e0ee312fd43d00154ac) | Exact SHA2-192s and SHAKE-192s, external Pure, prehash and internal interfaces | Already pinned in the prototype. Exports `slh_dsa_sha2_192s` and `slh_dsa_shake_192s` from `@noble/post-quantum/slh-dsa.js`. Use public `.sign/.verify` with `{context}` for Pure SLH-DSA. Preserve package integrity pin. |
| [slhdsa-c, dbfe42e](https://github.com/pq-code-package/slhdsa-c/tree/dbfe42e6b0268ba31d568166550ee5bffa3be67d) | Portable independent C implementation of all 12 FIPS 205 sets and internal/Pure/prehash APIs | Additional oracle: explicit parameter objects and C hash implementations. `make` builds `xfips205`; `test/acvp_client.py --version <pin>` runs official vectors. Project warns it is work in progress and not for production. Source inspected; not compiled/tested here. |
| [OpenSSL 3.5+ SLH-DSA API](https://docs.openssl.org/3.5/man7/EVP_SIGNATURE-SLH-DSA/) | Exact SHA2-192s and SHAKE-192s with external Pure context framing | Independent native oracle. Installed OpenSSL 3.6.3 was actually exercised below. Default message encoding is Pure `0x00 || len(ctx) || ctx || message`; do not turn it off for application signatures. OpenSSL documentation does not promise native HashSLH-DSA mode; prehash needs explicit encoding, so keep that separate. |

## Official-vector validation performed

Pinned NIST source: `usnistgov/ACVP-Server` commit **c719d09ba78c58c8a2083f0967c23fafb2e088bc**, directory [`gen-val/json-files/SLH-DSA-sigVer-FIPS205`](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigVer-FIPS205). [NIST ACVP SLH-DSA interface/test schema](https://pages.nist.gov/ACVP/draft-livelsberger-acvp-slh-dsa.html)

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `prompt.json` | 30,579,590 | `42c00dcb860901b310ab6b3b3e25c6cb18d473306cb6a173a8675e93c88245ad` |
| `expectedResults.json` | 39,216 | `f7a5744806df55bd603fbefc637f438756246f963cd5160c5596ec3c7919d3fe` |

Executed all **28 external/Pure sigVer cases** for the two requested suites against both noble 0.7.1 and OpenSSL 3.6.3. All results matched NIST: SHA2-192s group 21, tcIds 281–294, 2 accepts + 12 rejects; SHAKE-192s group 27, tcIds 365–378, 2 accepts + 12 rejects. Contexts are passed explicitly. These are sample-vector checks, not a NIST validation certificate, full conformance proof, timing claim or security audit.

Retained evidence is in [reports/vectors.json](reports/vectors.json), produced by [check-vectors.mjs](check-vectors.mjs). The runner fetches the two exact upstream files into an ignored cache, validates their hashes and case counts, and verifies both implementations. It records the measured native executable version/hash without machine paths. The original source documents are not vendored into this repository.

The native check uses `openssl pkeyutl -verify -pubin -keyform DER -inkey key.der -rawin -in message.bin -sigfile signature.bin -pkeyopt hexcontext-string:<hex-context>`. SPKI contains a 48-byte raw public key after prefix `3040300b0609608648016503040316033100` for SHA2-192s or `3040300b060960864801650304031c033100` for SHAKE-192s. The algorithm OIDs were also confirmed by `openssl list -signature-algorithms`.

The separate [interoperability report](reports/interop.json) adds generated-key cross-verification in both directions on the same 32-byte payload and rejects changed messages, contexts and signatures. Next validation should add NIST keyGen/sigGen, all supported internal/prehash cases where those interfaces are exposed, wrong-suite/truncation/extension negatives, and deterministic versus hedged signing. Explicitly label a Pure signature over an application digest as Pure SLH-DSA; it is not automatically HashSLH-DSA.

## Offchain alignment

Offchain's article describes conservative SPHINCS-family signatures as a leading candidate, coordination with Ethereum, and work on batching/compressing signatures into a proof. It does **not** select SHA2-192s, SHAKE-192s, or any named production parameter set. Our comparison is consistent with that research direction, not an Offchain endorsement or a claim that we have implemented Arbitrum's migration. [Offchain: Preparing Arbitrum for Post-Quantum Cryptography](https://www.offchain.io/blog/news/Post-Quantum-Cryptography)
