# Temporary-buffer reuse experiment

This isolated variant reduces the retained valid fixed-context signature from **38,706,094 to 35,904,277 gas**: **2,801,817 gas saved (7.24%)**. It is a measured reduction in local execution cost, not a public-chain fit or production-readiness result.

The [reference implementation and report](README.md) remain unchanged. No prefix-state optimization, hash algorithm, address encoding, parameter set or account integration changed.

## Reproduce

Both explicitly pinned dependency profiles reproduce the same bytecode, verification results and gas observations. Use the **tmp 0.2.7 profile** for new installations, as described in [BUILD_PROFILES.md](BUILD_PROFILES.md). In an external copy of this package, apply its two manifests and install:

```sh
cp profiles/tmp-0.2.7/package.json package.json
cp profiles/tmp-0.2.7/package-lock.json package-lock.json
npm ci --ignore-scripts
node memory-probe.mjs \
  --profile tmp-0.2.7 \
  --anvil /path/to/retained-anvil \
  --openssl /path/to/retained-openssl \
  --out reports/new-memory-tmp-0.2.7.json
```

To reproduce the historical installation, retain the original package-root manifests in a separate copy and select `--profile historical` (also the default):

```sh
npm ci --ignore-scripts
node memory-probe.mjs \
  --profile historical \
  --anvil /path/to/retained-anvil \
  --openssl /path/to/retained-openssl \
  --out reports/new-memory.json
```

Use the exact Anvil and OpenSSL executables recorded by the reference report. The output must be new. The runner launches a nonforked loopback node, uses an ephemeral Ethereum wallet and reuses only the reference's public SLH fixtures. It accepts no public RPC or operator-key input. The retained root manifests and all original reference files remain unchanged.

Historical mode requires all 17 original file pins. Patched mode permits only the two exact committed profile manifests; the other 15 historical files must still match. Both modes bind the loaded dependency entries, package hashes, Noble module, compiler binary, installed `tmp` version and complete installed file/link inventory. The report lists intentional manifest differences separately. Unknown profiles, wrong-profile manifests, changed historical source and altered installed `tmp` metadata were checked to fail before node startup.

Retained report SHA-256 values:

- [Historical comparison](reports/memory.json): `3f66d38d02b37bb6dcaf62e9fed8f0c8138ba753a4d9b50c9ad5b00d66369055`.
- [tmp 0.2.7 comparison](reports/memory-tmp-0.2.7.json): `59d08dd1af42283bc1482eeb36a45a64f2962b144a15e7fa0cb81ef378c372c9`.

## Allocation lifetime

The new `_f` and `_t` helpers save the free-memory pointer on entry, capture the digest as a scalar stack value, then restore that pointer. Only temporary buffers allocated after entry are reclaimed. `_h` has an outer checkpoint covering its pair buffer; `_t` restores its inner checkpoint before `_h` restores the outer one.

Caller-owned addresses, inputs, result structs, digests, FORS roots and WOTS endpoints precede these checkpoints and remain allocated. No loop-wide rewind occurs. The rollback assembly is unannotated; upstream SHA-512 source and its existing annotations remain unchanged. The three helpers become `internal` only to expose the same implementation to the composition test contract.

Restoring the allocator does not shrink already expanded EVM memory. It permits later temporary allocations to reuse that range. Total memory high-water use remains unmeasured, and caller allocations are not eliminated.

## Checks and observations

- All **35 generic and two adapter cases** run against both contracts with identical public inputs. This includes all **14 official samples**, with the original two accepts and 12 rejects. Every baseline receipt reproduces the historical gas exactly.
- Both contracts match all retained intermediate transcripts. Applicable signatures are rechecked with Noble and OpenSSL.
- **20 composition cases** cover changing lengths around 24/32/128 bytes and the 408/1,224-byte buffers. Independent Nodecrypto digests, poisoned padding, newly allocated zero bytes, the zero slot, live sentinels and per-helper allocator restoration all pass.
- All four **128 KiB pre-copy guards** remain at **1,399–1,435 execution gas** after subtracting intrinsic gas.
- The largest variant observation is **39,274,102 gas**, versus **42,663,905** for the same reference case. Runtime sizes are **8,037 bytes** for the variant and **7,999 bytes** for the unchanged reference.
- Historical mode preserves all **17 original files**; patched mode records exactly **two manifest substitutions** and preserves the other 15. The enumerated historical, addition and profile files, plus each installed dependency inventory, match before and after their runs. The inventories contain **2,136 entries historically** and **2,132 with tmp 0.2.7**. The reference runtime hash remains exact in both profiles.

Compiler settings and the enlarged **80M transaction / 100M block** local envelope match the reference comparison profile. These observations are not worst-case gas bounds, Nitro fees, memory-safety proofs or an audit. Prefix reuse, broader allocator changes, adversarial coverage and fresh account integration remain separate work. The original source, report and deployed accounts are untouched.
