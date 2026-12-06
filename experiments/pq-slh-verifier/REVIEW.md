# Local verifier review

Reviewed the Solidity implementation, Nodecrypto transcript, vector extraction, probe and retained report. No unresolved blocker remains for publishing this local research experiment. This review is not an independent cryptographic audit or production approval.

The reviewed report is `reports/verifier.json`, SHA-256 `3bde41a228b6def502181957e885ec8dc839d738c702902f33994309c4464a2c`.

## Checked

- Matched the fixed parameters, Pure framing, SHA2 message digest, compressed addresses, WOTS checksum, FORS indices and seven XMSS transitions against FIPS 205 and the pinned Noble implementation. Each hash constructs fresh address fields, including the different TREE and FORS_TREE keypair requirements.
- Recomputed all 13 recorded source hashes, the four upstream file and Git blob pins, dependency package hashes and native binary hashes. Recompiled the exact recorded standard input with Solidity 0.8.28; creation and runtime hashes match. The non-IR Cancun build has a 7,999-byte runtime.
- Independently compared all 14 extracted cases with the hash-pinned NIST source files. Reconstructed all 35 generic test inputs, checked their hashes, replayed every intermediate transcript and repeated the 25 applicable Noble generic checks and both adapter checks. Local shape-policy cases remain separate from cryptographic conformance cases.
- Recomputed ABI lengths, zero-byte counts and Cancun intrinsic gas for the retained calls. Checked the reported gas arithmetic and successful versus exhausted transaction status. All three JavaScript tests pass.
- Inspected native verification handling: an OpenSSL invocation error cannot become a rejected-signature verdict. The runner records only public fixtures, launches a nonforked loopback node and accepts no public RPC or operator-key input. The retained report passed a private-material and local-path scan.

## Resolved finding

The original external entry points converted message and context into memory before checking their limits. The final implementation checks every dynamic input length in calldata first. Four 128 KiB regressions require rejection below 20,000 execution gas after subtracting intrinsic gas; the retained observations are 1,399, 1,413, 1,435 and 1,424 gas. This distinguishes early rejection from merely returning false under a large gas allowance.

## Interpretation

The author-run mined evidence records 35 generic and two adapter calls with the expected results under the explicitly enlarged 80M transaction / 100M block local envelope. The fresh valid adapter used 38,706,094 gas; the largest completed case used 42,663,905 gas. The same valid adapter input exhausted both 12M and 30M limits, with mined status zero and no verification verdict. These are measured failures of those budgets, not rejected signatures or claims about a public network cap. This review reproduced compilation and offchain checks; it did not repeat the full local mining run.

The adapter has no account, chain, action, nonce, expiry or delegation binding. Integration, public-chain feasibility and fee measurement remain separate work. There is no classical fallback. The suite remains unselected, the implementation unaudited, and malformed ABI coverage, memory high-water use, broader adversarial coverage and formal resource bounds remain open. The upstream SHA-512 scratch-memory convention is exercised by these transcripts but has not received a formal memory-safety proof.
