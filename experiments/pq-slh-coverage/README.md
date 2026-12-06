# Official valid-signature EVM coverage

This package checks 14 additional official valid SLH-DSA-SHA2-192s signatures against the unchanged reference and temporary-buffer-reuse verifiers in the sibling `pq-slh-verifier` package. All 14 pass Noble, OpenSSL, a separate Nodecrypto transcript, both EVM transcripts and both mined verification calls. This is local conformance-sample coverage, not an account integration or public deployment.

The samples come from the pinned NIST ACVP **external Pure sigGen** groups 21 and 57. Group 21 contains seven deterministically generated signatures, cases 176–182; group 57 contains seven signatures generated with supplied test randomness, cases 488–494. This runner verifies the supplied signatures without generating new SLH keys or signatures. The fixture has 14 distinct public keys, messages from 1 to 8,192 bytes and contexts from 0 to 255 bytes, including both boundaries.

## Reproduce

Keep this directory alongside the complete, unchanged `pq-slh-verifier` directory. Only this package needs installation: the imported sibling transcript uses Nodecrypto, and Solidity compilation uses this package's compiler. Node.js 24 or later is required. From the directory containing both packages (`ops` in the operations repository, or `experiments` in the public export), copy them before installing or regenerating outputs:

```sh
export_dir=$(mktemp -d "${TMPDIR:-/tmp}/brainchain-slh-coverage.XXXXXX")
cp -R pq-slh-verifier pq-slh-coverage "$export_dir/"
cd "$export_dir/pq-slh-coverage"
npm ci --ignore-scripts
npm run probe -- \
  --anvil /path/to/anvil-1.5.1 \
  --openssl /path/to/openssl \
  --out reports/new-coverage.json
```

The probe requires the Anvil and OpenSSL executable hashes recorded in the sibling reports, which used Anvil 1.5.1 and OpenSSL 3.6.3. A different native build needs a separately reviewed profile. It starts a nonforked loopback node with no preloaded accounts, funds a generated local transaction sender, and accepts no RPC endpoint or operational-key input. Existing output paths are refused. Temporary native inputs and the local node are removed when the runner exits normally or throws.

This package pins `solc` 0.8.28, Noble 0.7.1, ethers 6.17.0, `tmp` 0.2.7 and `ws` 8.23.0. Its dependency manifests are separate from the historical experiments. `npm audit` reported zero known vulnerabilities on 6 December 2026; that registry snapshot is not a security review.

## Public fixture provenance

[vectors.json](vectors.json) is 551,551 bytes with SHA-256:

`be7d6ccb94495b8f34c005e05555f411c412bc34f4f31b1e8a4e44ee9872a913`

Regenerate into a fresh file:

```sh
npm run prepare:vectors -- --out /tmp/brainchain-slh-valid-vectors.json
cmp vectors.json /tmp/brainchain-slh-valid-vectors.json
```

For an existing local corpus, add `--offline --cache /path/to/sigGen`. The earlier evaluation cache is `../pq-evaluation/.cache/nist-slh-keygen-signing/sigGen`. Preparation accepts only the two immutable source URLs embedded in the script and validates each complete file's byte count, SHA-256 and Git blob ID before parsing it. It checks the parameter set, external/Pure interface, group uniqueness, generation mode and exact case IDs.

The original public test corpus contains signing keys and randomness. Preparation extracts the last 48 bytes of each 96-byte test key and confirms that they equal Noble's `getPublicKey` result. The retained fixture contains only group/case metadata, public key, official signature, message, context and expected valid verdict. It excludes test private keys, seeds and signing randomness. Full downloaded corpora remain in the ignored `.cache` directory; they are not included in the report or publication files.

Both source files are pinned to NIST ACVP revision `c719d09ba78c58c8a2083f0967c23fafb2e088bc`:

| Source | Bytes | SHA-256 |
| --- | ---: | --- |
| `sigGen/prompt.json` | 5,570,836 | `b261941fdb250fa3f8613a1109b344d40fc96907afc327b0517780b387d4ed8a` |
| `sigGen/expectedResults.json` | 32,595,492 | `4e0954ddcb751fd081ac46dcf96333cffb628ac6d1fcf1302804cd685b5cdeaf` |

The exact URLs and Git blob IDs are also retained in the fixture and report.

## Retained EVM results

[reports/coverage.json](reports/coverage.json) is 61,675 bytes with SHA-256:

`515d7c802b44389f84d069cfaba842924abaacf6ff16aa23223374573e27d172`

Both contracts receive identical calldata for every pair. Their 28 full EVM transcripts match the independent Nodecrypto message digest, tree/leaf indices, FORS root, all seven XMSS roots and WOTS chain-step count. All 28 signed verification transactions mine successfully, and their traced return values decode to `true`. The report retains the checked transcript, transcript-return digest, raw verification return bytes, calldata size/hash, intrinsic gas, canonical local receipts and measured gas for each case.

| Local receipt observation | Reference | Temporary-buffer reuse |
| --- | ---: | ---: |
| Smallest observed gas | 39,360,898 | 36,343,216 |
| Largest observed gas | 42,784,181 | 39,337,861 |
| Runtime bytes | 7,999 | 8,037 |
| Valid samples accepted | 14 | 14 |

Paired gas reductions range from 7.00% to 8.26%. All measured calls still exceed the existing 12-million-gas account relay budget. These are observations for the selected inputs, not worst-case bounds or public-chain fee estimates.

The run uses a deliberately enlarged **80M transaction / 100M block** local envelope on chain 31341. Before deployment, a 1,024-byte all-nonzero call must consume exactly 37,384 gas under Cancun. Both standard compiler-input hashes, creation/runtime hashes and source hashes must match the earlier reports. Solidity uses the non-IR pipeline, optimizer 200, Cancun and disabled metadata suffixes. Every existing sibling verifier file outside ignored dependency/cache directories is checked before and after the run; installed dependencies and native executables are rechecked too.

## Scope

These are official signing samples reused as valid verification cases. They extend the earlier signature-verification corpus; they do not replace its rejection cases. No malformed-ABI, adversarial-input, fixed-context adapter, production-entropy, public account or migration test is added here. Passing these samples is not exhaustive ACVP validation, NIST certification, an external audit, proof of allocator safety or evidence of whole-chain quantum resistance.

The source corpus and extracted public fixture are separately pinned. Preparation hashes the full corpus; the verification probe requires the exact extracted fixture. Native executable hashes do not pin shared libraries or the operating system. Ordinary process cleanup does not guarantee cleanup after forced termination.

- [Pinned NIST sigGen corpus](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigGen-FIPS205)
- [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf)
- [Reference implementation and evidence](../pq-slh-verifier/README.md)
- [Temporary-buffer-reuse experiment](../pq-slh-verifier/MEMORY.md)
