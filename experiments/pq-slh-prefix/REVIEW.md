# Internal review

No unresolved blocker was found for publishing this local research experiment. This is an internal implementation and evidence review, not an external cryptographic audit or production approval.

Reviewed report: `reports/prefix.json`, SHA-256 `e921edbcd3c352b2444e43c2358596886937cbe741080476d1d85be5512712dd`.

## Checks performed

- Compared the derived SHA-512 constants, schedule, rounds and feed-forward block byte-for-byte with pinned SCL. The cache contains all eight chaining words after one unpadded 128-byte block. Continuation copies the state into working variables and encodes the complete prefix-plus-suffix length. F, Hmsg, parameters, framing and address logic remain unchanged.
- Reviewed cache allocation, narrow allocator checkpoints, read-only state use and composition lifetimes. The derived assembly adds no memory-safe annotation. Original vendor source and license files remain unchanged.
- Built a separate in-memory harness and ran 63 additional EVM continuation checks on nonforked loopback Anvil: three public seeds across 21 suffix lengths, using separately constructed suffix data. Returned raw states matched pinned Noble state after exactly 128 bytes and remained unchanged after continuation. Complete digests matched Nodecrypto and Noble, including empty input, 111/112, 127/128/129, 239/240 and 8,192-byte boundaries.
- Checked all 26 report-bound source files and the 2,132-entry installed file/link inventory. Recompiled all five exact compiler inputs and matched creation/runtime hashes. The prefix verifier runtime is 11,218 bytes.
- Reconstructed the 37 retained input/gas rows, checked 35 transcripts, and compared the reference and memory measurements with their historical reports. Independently checked the 63 continuation records, 20 composition records, calldata arithmetic and budget classifications. The retained runner also performs 189 strict OpenSSL SHA-512 comparisons alongside full Noble and Nodecrypto digests. All three unit tests pass.
- Matched all 14 additional positive fixtures against the exact NIST signature-generation prompt and expected-result corpora, including complete SHA-256/Git blob pins, group metadata, public keys, messages, contexts and signatures. They contain 14 distinct public keys. No secret test-key material was printed or copied into the review.
- Confirmed all 30 pre-existing files in the reference/memory package remained byte-identical. Checked the report and documentation for private material and personal local paths.

## Measured result and limits

The author-run mined evidence records 38,706,094 gas for the original fixed fixture, 35,904,277 for memory reuse and 22,981,400 for prefix reuse. Its actual 30M transaction completed with `true`; its 12M transaction exhausted gas with status zero and no verification verdict. The largest observed prefix cost across the retained and additional positive cases is 26,417,432 gas. These figures and the README agree. This review independently reproduced compilation and continuation execution; it did not repeat the complete mined comparison.

The experiment uses an enlarged 80M transaction / 100M block local envelope. Observed maxima are not worst-case resource bounds or public-chain limits. Memory high-water use, broader adversarial coverage and independent security audit remain open. Passing the composition checks is not a memory-safety proof. The adapter has no account policy or replay binding; this work neither integrates deployed accounts nor establishes chain-wide quantum resistance.
