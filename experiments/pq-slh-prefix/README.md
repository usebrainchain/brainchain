# SHA-512 prefix-state reuse

This isolated SLH-DSA-SHA2-192s experiment reuses the SHA-512 compression state after the fixed `seed24 || zero104` block. It starts from the reviewed memory variant and changes H/T hashing only. SHA-256 F, Hmsg, parameters, Pure framing, address encoding and pre-copy guards remain unchanged.

The fixed parameters are `n=24, h=63, d=7, h′=9, a=14, k=17, w=16`, with 51 WOTS elements, 48-byte public keys and 16,224-byte signatures. Pure framing remains `00 || len(context) || context || message`; the generic interface permits messages up to 8,192 bytes and contexts up to 255 bytes. The 32-byte adapter retains context `brainchain.slh-dsa-sha2-192s.local.v1`.

The cached value is the complete eight-word chaining state after one **unpadded** block, not `SHA512(prefix)`. Each continuation copies those words into independent working variables and encodes the complete `(128 + suffix.length) * 8` bit length when padding. Seed scratch is reclaimed before the returned cache is allocated. The cache and caller-owned inputs remain live below the existing narrow H/T checkpoints.

The original packages are untouched. [baseline.json](baseline.json) pins copied public fixtures, reports and source. [derivation.json](derivation.json) describes the two derived implementations; original vendor files and license notices are preserved byte-for-byte.

## Measured result

For the same retained valid fixed-context signature:

| Implementation | Receipt gas |
| --- | ---: |
| Original reference | 38,706,094 |
| Memory reuse | 35,904,277 |
| Prefix reuse | **22,981,400** |

Prefix reuse saves **12,922,877 gas (35.99%)** relative to the memory variant and **15,724,694 (40.63%)** relative to the original. Its runtime grows from 8,037 to **11,218 bytes**, within the checked contract-size limit. The largest observed prefix cost is 26,353,439 among the retained cases and 26,417,432 among the additional official positives; these are sample maxima, not bounds.

The fixed fixture completed with a **30M transaction limit**, returning `true` at 22,981,400 gas. At **12M**, the transaction mined with status zero and an out-of-gas trace; its verification verdict is `null`. The 12M limit is the existing ML relay profile, and 30M is a comparison budget. Neither is asserted to be a public-chain limit. This result still exceeds the existing relay profile.

All gates below passed. The [retained report](reports/prefix.json) has SHA-256 `e921edbcd3c352b2444e43c2358596886937cbe741080476d1d85be5512712dd` and binds all 26 enumerated source/fixture files, compiler inputs and the installed dependency inventory. The original and memory runtime hashes remain exact. The four oversized-input guards remain at 1,399–1,435 execution gas after subtracting intrinsic gas.

## Reproduce

Use Node 24 or newer and the exact Anvil 1.5.1 and OpenSSL 3.6.3 binaries identified in the retained reference report:

```sh
npm ci --ignore-scripts
npm test
node probe.mjs \
  --anvil /path/to/retained-anvil \
  --openssl /path/to/retained-openssl \
  --out reports/new-prefix.json
```

The package explicitly pins Noble post-quantum 0.7.1, Noble hashes 2.4.0, ethers 6.17.0, solc 0.8.28 and tmp 0.2.7. The probe checks the compiler binary, loaded oracle modules and full installed file/link inventory. It refuses an existing output and accepts no RPC endpoint or operator-key input. It starts its own nonforked loopback node and funds only an ephemeral Ethereum wallet locally.

Compilation matches the earlier experiments: Solidity 0.8.28, optimizer 200, no via-IR, Cancun, no bytecode metadata. The 80M transaction and 100M block limits are deliberately enlarged local settings, not public-chain limits.

## Correctness gates

- **63 continuation cases:** three public test seeds across 21 suffix lengths, including 111/112, 127/128/129 and 239/240-byte boundaries, H/T suffixes and 8,192 bytes. Returned raw caches match pinned Noble state before final padding. Complete original, mutated-seed and zero-suffix digests match Node, Noble and OpenSSL.
- **20 composition cases:** repeated H/T/F operations preserve cached state, live inputs, sentinels, the zero slot and allocator checkpoints. Dirty padding and newly allocated zero bytes are checked.
- **37 retained cases** run against the original, memory and prefix contracts with identical public inputs. All **35 intermediate transcripts** match. Original and memory bytecode and gas must reproduce their retained reports exactly.
- The original **14 official signature-verification cases** retain their two accepts and 12 rejects. A separate **14 official valid signature-generation samples**, covering 14 distinct keys, add positive coverage. Their provenance is embedded in [coverage.json](coverage.json); no secret test-key material is retained.
- The four 128 KiB pre-copy guards are checked separately from signature verification. Lower-budget transactions use actual mined receipts and trace outputs; an exhausted transaction has no boolean verification verdict.

## Scope

These are local observations, not worst-case resource bounds, Nitro fee estimates, independent security audits or a production verifier recommendation. Passing continuation and signature tests does not prove memory safety or cryptographic correctness. Memory high-water use remains unmeasured; rewinding the allocator does not shrink EVM memory or reclaim caller-owned buffers.

The generic interface retains the original Pure message/context limits and the fixed adapter retains its existing 32-byte payload domain. This work does not change deployed accounts, select a production signature suite, implement account migration or establish chain-wide quantum resistance.

Primary specifications: [FIPS 180-4, SHA-512 padding and compression](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf), [FIPS 205, SLH-DSA](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf). The vendor provenance retains the exact [SCL revision](https://github.com/get-smooth/crypto-lib/tree/5d261bd33446a6eb974f4478e36ff7dacf924120).
