# Internal implementation and reproduction review

The retained results reproduced from a clean external copy on 2026-12-06. No unresolved implementation blocker was found in the reviewed changes. This is an internal source and evidence review, not an external cryptographic audit, formal proof, exhaustive conformance certification or production approval.

Reviewed bytes:

| File | SHA-256 |
| --- | --- |
| `reports/budget.json` | `009ca7afe1b6a106e001e3b2f09ec1fd4f95df7c47daeea47bd78f1bafb0009f` |
| `src/SlhDsaSha2192sPrefix.sol` | `c3d68d69e7b53ce0de82170fd514665e075c99eb99bd1532d6af2048d5b863eb` |
| `src/Sha512Prefix.sol` | `722af0cb511c369e2a35a9a77d6c425c8943f7a4c7785b6c61a05feb33a00e13` |
| `intents.json` | `8bdfce0c9796f0a5b7b2fa5da342c6df222d4d80ad9c655075f5c579a8edc1ac` |

## Clean-copy reproduction

The copy excluded `.cache`, `node_modules` and logs. A fresh `npm ci --ignore-scripts` installation completed, all three `npm test` checks passed, and the unchanged `probe.mjs` ran with the pinned Anvil 1.5.1 and OpenSSL 3.6.3 executables. It wrote a new report and used its own nonforked loopback Cancun node, ephemeral funded sender and retained inputs. No exploration script, public RPC, operational key or public-chain transaction was used.

The new report's SHA-256 is `d29f80b4e375a43ca2462022a10059771383ade3915f77d28edae3d930d1e04b`. Every report field matched the retained report after excluding only `recordedAt`, `transactionHash` and `blockHash`, which change between independent runs. Gas costs, block numbers, limits, statuses, verdicts, expected digests, transcripts, compiler inputs, bytecode hashes and provenance all matched. The reproduction output remains local review evidence; `reports/budget.json` is the published retained report.

The comparison covered:

- All six builds, including the previous verifier and four helper harnesses.
- All 37 paired verification cases and the runner's 35 paired intermediate-transcript checks, including the original official positive and negative samples.
- All 14 additional official valid signatures, their independent oracle checks and complete intermediate transcripts.
- All 32 fresh-key, fixed-context intent samples, their independent oracle checks, complete transcripts and successful transactions signed with a 12,000,000 gas limit.
- All 63 continuation, 20 helper-composition, 63 triple-compression and 38 full SHA-512 cases.
- Both separately signed fixed-fixture budget observations, at 12M and 30M, and the 37,384-gas Cancun calibration transaction.

All 36 bound source and fixture files were independently rehashed in the original package and clean copy after execution. They matched the report, and the retained report itself remained unchanged. Fresh installation reproduced all 2,132 dependency-inventory entries with SHA-256 `09d649748965229f6b8cf67b7ebd01592d037ad4d5ea0ac8a4c0a8b34167c276`. Native executable hashes also remained unchanged. These checks do not pin the operating system or native shared libraries.

The candidate uses Solidity `0.8.28+commit.7893614a.Emscripten.clang`, its pinned compiler binary, the legacy pipeline, 10,000 optimizer runs, Cancun and disabled bytecode metadata. Its compiler-input SHA-256 is `b920ec678f5cc37f5d288a5517b527c56f4e9ce918d9d81b2340f325cdad1059`. Runtime size is 20,918 bytes; runtime Keccak-256 is `0xc3d2ba9a5900381050cb5a2b635bdb593e1c6bd95c9c967c90bfcf58528e3e20`. Previous bytecode, original 200-run compiler settings and every previous gas measurement also reproduced exactly.

## Source review

The direct SHA-256 chain uses 118 bytes of scratch memory starting at the entry free-memory pointer. Its exact 110-byte input contains the same 24-byte seed, 40 zero bytes, 22-byte address and 24-byte value. Clearing the low 112 bits of the packed address clears the complete four-byte step field and trailing padding; writing at raw offset 85 changes its final byte. Every reachable step is 0–14. The precompile consumes the input before copying its 32-byte output into offsets 86–117. This replaces the next 24-byte value without overwriting the address; the remaining eight bytes are outside the next hash input. Both staticcall success and exactly 32 bytes of return data are required, and the final scalar is masked to bytes24.

Each chain performs exactly `15 - start` hashes for starts zero through 15; start 15 returns without a call or scratch use. Scratch lies above the caller's live endpoint array, hash state and address. The helper does not change the free-memory pointer or zero slot, allocate an object or return a scratch pointer. `_chain`, `_xmss`, `_run`, `verifyPure`, `verifyDigest` and `transcript` change Solidity mutability from pure to view; their selectors and argument/result types are unchanged. `verifyPure` continues to mean the FIPS Pure signing mode. Masked nibble lengths bound the unchecked step counters.

Six FORS groups cover roots 0–16 in order. The last group duplicates root 16 in its third lane, reads that tree's valid signature material and discards the duplicate output. Its conditional index calculation avoids a fictitious eighteenth tree or negative shift. Global tree offsets, 14-bit digest windows, sibling distances and left/right ordering agree with the serial traversal. Each level derives the address from the current index before shifting it.

The scalar SHA-512 schedule computes two consecutive words in 128-bit-spaced lanes. Both depend only on previously available words; the odd-offset inputs combine the preceding vector's high lane with the following vector's low lane. Schedule and K+W destinations cover exactly words 0–79. Small-sigma results are masked before addition, and four 64-bit terms fit below 66 bits, so carries cannot reach the neighboring lane.

Triple compression uses three 64-bit lanes at bit offsets 0, 80 and 160. Each rotate half and logical shift is masked into its lane before combining. Round sums contain at most seven 64-bit terms, so carries fit within the 16-bit gaps. Constants match the pinned scalar table repeated in each lane. The specialized 70-byte suffix includes the exact padding byte and 1,584-bit total length after the already-compressed 128-byte seed block. Feed-forward and the first three words are extracted independently for each 24-byte output.

The constants array starts at the helper's entry free-memory pointer. Constants occupy its allocated data; schedule and working state use scratch memory at or above the updated pointer. No other allocation intervenes. Only scalar digests escape before the pointer returns to the now-dead constants header. FORS/XMSS checkpoints similarly preserve caller-owned state, roots and addresses while reclaiming temporaries. No new memory-safe assembly annotation is used.

Private SHA modes distinguish one unpadded seed block, continuation after 128 prior bytes, and complete SHA-512 from the standard IV with no prior bytes. The padded length is `128 * floor((length + 144) / 128)` and the final length field records the full bit count. The complete-hash wrapper's 16,384-byte limit covers the verifier's maximum 8,521-byte framed Hmsg input. The two Hmsg/MGF1 input expressions and the 39-byte digest extraction remain unchanged.

## Supporting exploratory checks

Separate local review wrappers checked 128 complete schedule blocks against a scalar recurrence, all 10,240 words; 256 original/direct WOTS chain calls across every start step and eight public contexts against Node SHA-256; and 368 packed WOTS-length cases against an independent model. Additional continuation, triple and full-hash wrappers checked cache preservation, lane permutations, a one-lane change, repeated calls, dirty padding, live caller memory, allocator restoration, the zero slot and fresh zero allocations.

The exploratory full-hash checks included 239/240-byte padding boundaries and the internal 16,384-byte limit. Those additional boundaries are not in the retained 38-case full-hash suite, which reaches 8,521 bytes. Exploration artifacts are excluded from the published package and are not required for the clean-copy reproduction above. Neither these executions nor the retained memory checks prove allocator safety or cryptographic correctness.

## Measured result and limits

The retained fixed fixture consumes 11,109,359 gas and succeeds at the actual 12M limit. The 32 unchanged additional fixed-profile samples consume 11,103,722–11,238,475 gas, leaving at least 761,525 gas within their direct-verifier transaction budgets. Receipt gas includes intrinsic transaction gas. These are measurements for the exact inputs, runtime and compiler; they are not a worst-case bound for all possible intents.

Generic verification is not uniformly below 12M: additional official valid samples reach 13,397,482 gas. The general comparison transactions use enlarged local 80M transaction and 100M block limits. No public-network gas cap or Nitro fee estimate follows from those settings.

An outer account or relay has not been measured with this verifier. Its policy work, replay-domain binding and EIP-150 forwarding overhead require separate implementation and transaction measurements. This experiment does not authorize an account, migrate deployed keys, select a production suite or establish whole-chain quantum resistance. External cryptographic review, broader input coverage and account integration remain open. Memory high-water use is also unmeasured; restoring the allocator does not shrink EVM memory or reclaim caller-owned buffers.
