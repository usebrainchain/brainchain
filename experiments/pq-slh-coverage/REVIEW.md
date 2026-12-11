# Coverage review

Internal source and evidence review completed on 6 December 2026. This is not an external security audit or NIST certification.

The retained report is `reports/coverage.json`, SHA-256 `515d7c802b44389f84d069cfaba842924abaacf6ff16aa23223374573e27d172`. The public fixture is `vectors.json`, SHA-256 `be7d6ccb94495b8f34c005e05555f411c412bc34f4f31b1e8a4e44ee9872a913`.

Review independently checked both complete NIST source-file hashes and Git blob IDs, the exact group and case selection, public keys, messages, contexts and signatures. All 14 fixtures use distinct public keys. The retained field allowlist excludes secret test-key material and signing randomness.

A fresh external copy used the previously published sibling verifier source and installed this package with `npm ci --ignore-scripts`. Its full probe reproduced all 14 oracle verdicts, all 28 mined verifications and all 28 EVM transcripts. Compiler inputs, creation/runtime hashes, calldata hashes, return values and receipt gas matched the retained run. The two existing verifier implementations and their historical reports remained unchanged.

Source review checked dependency and native-executable pinning, canonical receipts, exact-input comparisons, before/after source inventories and loopback-only execution. These checks cover the selected official valid signatures. They do not establish exhaustive conformance, worst-case resource bounds, allocator safety, public-chain affordability or readiness to integrate the verifier into an account.
