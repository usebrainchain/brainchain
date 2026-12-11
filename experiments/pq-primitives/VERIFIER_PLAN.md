# SHA2-192s verifier implementation plan

Status: research and local implementation plan, 2026-12-06. This defines a testable SLH-DSA-SHA2-192s candidate; it does not select BrainChain's future signature suite or establish a deployable verifier. Work belongs in the separate `ops/pq-slh-verifier` experiment. The existing immutable ML-DSA-65 accounts and retained primitive evidence remain unchanged.

## References and fixed profile

The normative reference is [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf): Table 2; address rules in §4.3 and §11.2/Table 3; Algorithms 4, 5, 8, 11, 13, 17, 20 and 24; SHA2 category-3 instantiation in §11.2.2. Use the final standard, not a SPHINCS+ draft or a robust variant.

The executable comparison is Noble post-quantum **0.7.1**, tag peeled to commit `a23736036d4d5b34dd3a9e0ee312fd43d00154ac`: [SLH implementation](https://github.com/paulmillr/noble-post-quantum/blob/a23736036d4d5b34dd3a9e0ee312fd43d00154ac/src/slh-dsa.ts), [Pure framing](https://github.com/paulmillr/noble-post-quantum/blob/a23736036d4d5b34dd3a9e0ee312fd43d00154ac/src/utils.ts). Relevant functions are `chainLengths`, `hashMessage`, `computeRoot`, `internal.verify`, `genSha` and `getMessage`. Installed `slh-dsa.js` SHA-256 is `95c9292df4c2b371f6547d63ebe933d50c058f8068543285c665f4b54e14abe5`; `utils.js` is `01e9046ea3e45fe7569d3ae2881515d0a9446882d602255ab7627915aa0fd2af`. Noble is an independent comparison, not the specification.

| Parameter | Fixed value |
| --- | ---: |
| `n`, total height `h`, layers `d`, layer height `h'` | 24 bytes, 63, 7, 9 |
| FORS height `a`, trees `k` | 14, 17 |
| Winternitz `w`, `lg(w)` | 16, 4 |
| WOTS `len1`, `len2`, `len` | 48, 3, 51 |
| Message digest `m` | 39 bytes |
| Public key, signature | 48 bytes, 16,224 bytes |

Treat the public key as `PK.seed[24] || PK.root[24]`. Signature offsets are fixed: `R = [0,24)`, FORS `[24,6144)`, hypertree `[6144,16224)`. Each of 17 FORS records contains 24 bytes plus 14 authentication nodes, totaling 360 bytes. Each of seven XMSS records contains a 1,224-byte WOTS signature and 216-byte authentication path, totaling 1,440 bytes. Derive and assert these offsets once; never infer structure from untrusted array counts.

## Transcript and address rules

The generic test interface should implement **external Pure** verification: `M' = 0x00 || uint8(context.length) || context || M`, with context at most 255 bytes (FIPS 205 §10.3, Algorithm 24). Apply this once. Passing an already framed message to Noble's public `.verify` frames it again. HashSLH-DSA uses a different mode byte and hash OID; it is outside this candidate's interface.

The deployed ML-DSA account signs a 32-byte application digest with empty context; its frozen SDK and verifier apply ML-DSA Pure framing. The evaluation benchmark instead uses the explicit 34-byte `BrainChain/PQ-evaluation/intent/v1` context. Neither transcript silently becomes the new SLH account transcript. The separate local prototype's adapter is being designed for a 32-byte digest and the fixed 37-byte UTF-8 context `brainchain.slh-dsa-sha2-192s.local.v1`; this is an experiment domain, not a production account specification. A future account digest must bind suite/version, chain, account, verifier identity, board/token, action, limits, nonce and expiry. Signing an application digest through Pure is not the standard's HashSLH-DSA mode. Receipt signing needs its own fixed domain. Existing accounts cannot change their immutable root/verifier to adopt this adapter.

For SHA2, use the standard's 22-byte compressed address, not SHAKE's 32-byte address. Integers are big endian; all field widths remain explicit even when values fit in a byte.

| Byte range | Meaning |
| --- | --- |
| `[0,1)` | Layer |
| `[1,9)` | Tree |
| `[9,10)` | Type |
| `[10,14)` | Key-pair index |
| `[14,18)` | WOTS chain index or tree height |
| `[18,22)` | WOTS hash index or tree-node index |

Compression of a full address is `ADRS[3] || ADRS[8:16] || ADRS[19] || ADRS[20:32]`. `setTypeAndClear(type)` preserves only the first nine bytes, writes the type, and zeros the final twelve. When required, restore the key-pair index **after** clearing. Noble's `setAddr({type})` only writes a byte; it relies on distinct zero-initialized buffers and caller discipline. Copying that setter into a shared mutable Solidity address would be unsafe. Follow FIPS 205 §11.2, Table 3 explicitly.

| Domain | Required address state |
| --- | --- |
| WOTS_HASH = 0 | Current layer/tree/key pair; chain `0..50`; hash step starts at the message/checksum digit and stops at 14 |
| WOTS_PK = 1 | Clear suffix, restore key pair; chain/hash fields zero |
| TREE = 2 | Clear suffix including key pair; height `1..9`; parent index after shifting the child index |
| FORS_TREE = 3 | Layer 0, selected tree/key pair; leaf index `i*16384 + indices[i]`, height 0, then 14 parent steps |
| FORS_ROOTS = 4 | Clear suffix, restore key pair; height/index zero |

Types 5/6 are signing/key-generation domains and are unnecessary in a verifier. For each authentication node, order the pair from the current index bit before shifting; update the address to the **parent's** height/index before hashing. After an XMSS layer, the next leaf is the low nine bits of the current tree index, then the tree index shifts right by nine. The seventh layer has tree index zero. These transitions follow Algorithms 11, 13 and 17.

## H_msg and exact work

For this profile, with `Trunc24` meaning the first 24 output bytes:

```text
F(x24)      = Trunc24(SHA256(seed24 || zero40  || address22 || x24))
H(x48)      = Trunc24(SHA512(seed24 || zero104 || address22 || x48))
T_l(x24*l)  = Trunc24(SHA512(seed24 || zero104 || address22 || x24*l))
inner       = SHA512(R24 || seed24 || root24 || M')
H_msg       = MGF1-SHA512(R24 || seed24 || inner64, 39)
```

The MGF1 seed is 112 bytes. Since only 39 output bytes are needed, compute one SHA-512 over that seed followed by the four-byte big-endian counter `00000000`, then take its first 39 bytes. Do not truncate `inner` to 24 bytes. This is FIPS 205 §11.2.2 and [RFC 8017 Appendix B.2.1](https://www.rfc-editor.org/rfc/rfc8017.html#appendix-B.2.1).

Algorithm 20 then splits the result as follows:

- `md = digest[0:30]`: Algorithm 4 consumes its first 238 bits, most significant bit first, as 17 unsigned 14-bit FORS indices. The final two bits are unused.
- `tree = BE(digest[30:37]) & ((1<<54)-1)`: discard the two spare **high** bits of these seven bytes.
- `leaf = BE(digest[37:39]) & 511`: discard the seven spare **high** bits of these two bytes.

Do not concatenate the spare bits into another field. Keep the 54-bit tree index in a sufficiently wide unsigned integer throughout.

The following are derived operation counts for a complete fixed-profile verification path, not measured EVM costs:

| Work | Hash calls |
| --- | ---: |
| FORS leaves | 17 `F` |
| FORS authentication paths | `17*14 = 238` `H` |
| FORS root compression | 1 `T_17` |
| Seven WOTS public keys | Variable `F`; 7 `T_51` |
| XMSS authentication paths | `7*9 = 63` `H` |
| Message processing | One inner SHA-512 and one MGF1 SHA-512 |
| Signing PRF / HMAC | 0 |

For each WOTS message, let its 48 hexadecimal digits be `b_i` and `C = sum(15-b_i)`, so `0 <= C <= 720`. Encode the checksum as three hexadecimal digits; equivalently, shift `C` left four bits, encode two big-endian bytes and take their first three nibbles (Algorithm 8). The exact verification chain count is:

```text
F_steps = sum(15 - all_51_digits) = C + 45 - hexDigitSum(C)
45 <= F_steps <= 750
```

Enumerating the 721 possible checksum values confirms those bounds; all-`ff` and all-`00` 24-byte WOTS messages reach the endpoints. Across seven layers, total `F` calls including FORS are bounded by **332..5,267**. This does not claim that all seven extreme messages occur together in a valid SLH signature. The fixed work is **301 H + 8 T + 2 message-hash calls**; the corresponding SHA-512 invocation count is 311. Do not use the loose `51*15` WOTS bound as an exact count, or mistake these bounds for expected work, a gas bound, or a security proof. Rejecting invalid lengths before hashing does less work.

## Prefix reuse and what the primitive probe establishes

The [retained primitive report](reports/primitives.json), SHA-256 `ea286bd1b10548d79364165e5c2d72260ff95b553046e8184eb241dd7f81b2fd`, covers 92 cases, including 27 selected official hash vectors. Its complete one-shot SHA-512 input lengths align with the following verifier operations:

| Operation | Full input bytes | SHA-512 compression blocks before / after reusable seed prefix |
| --- | ---: | ---: |
| `H` | 198 | 2 / 1 additional |
| `T_17` | 558 | 5 / 4 additional |
| `T_51` | 1,374 | 11 / 10 additional |
| MGF1 counter block | 116 | 2 / no seed-prefix reuse |

The first 128-byte SHA-512 block of every `H`/`T` is identical for a public key. A correctly implemented streaming state can compress it once and clone the state **including the processed-byte count**, then absorb the address and operation input. For the 301 `H` and eight `T` calls, this reduces the derived compression work from 684 blocks to 376, including one prefix initialization. For a 32-byte message and the local adapter's 37-byte context, the two `H_msg` hashes add four blocks. These are arithmetic counts, not results from an optimized implementation.

Noble's `genSha` already uses per-key prefix-state cloning and reusable output buffers. Retained SCL SHA-512 exposes a one-shot function, so equivalent streaming/prefix support is **new work** requiring separate source, correctness tests and memory review. Never cache a finalized hash in place of an unfinished compression state. Keep each root alive across reuse of scratch outputs; do not retain aliases that a later hash overwrites.

`F` hashes a complete 110-byte SHA-256 input. Start with Solidity's SHA-256 operation and measure it separately. The existing probe did not measure this path. Its one-shot interface does not accept a precomputed chaining state; do not assume Noble's SHA-256 prefix optimization is available through that interface. No SHAKE or EVM Keccak256 operation substitutes for any of the SHA2 functions above.

The measured wrappers include ABI, memory and dispatch costs. **Do not multiply their gas figures by these counts to estimate SLH verification.** The current wrapper's 2,048-byte input cap also does not cover `H_msg` for the official 8,192-byte message. Full-verifier measurements require a separately bounded implementation and report.

## Implementation and acceptance gates

1. **Independent transcript first.** Implement the fixed-profile parser, address transitions, checksum, digest extraction and verification stages in the new experiment. Expose trace hashes/indices at `H_msg`, each FORS root, FORS compression, each WOTS public key and each XMSS root. Compare final verdicts with pinned Noble and OpenSSL; compare intermediate values where an independently instrumented implementation permits. Avoid generating trees or secret values: verification consumes the supplied authentication paths only.
2. **Bounded EVM reference.** Add a standalone Pure verifier accepting public key 48 bytes, signature exactly 16,224 bytes, context at most 255 bytes and message at most 8,192 bytes. This message cap covers the selected official corpus, not all FIPS-allowed messages. Use fixed loops, checked offsets and calldata slices; retain only bounded roots/chain endpoints and one reusable pair buffer. Add prefix-state optimization only after reference correctness, with identical transcript results and a separate build record.
3. **Official signature gate.** Use [NIST ACVP-Server](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigVer-FIPS205), revision `c719d09ba78c58c8a2083f0967c23fafb2e088bc`. Pin prompt SHA-256 `42c00dcb860901b310ab6b3b3e25c6cb18d473306cb6a173a8675e93c88245ad` and expected-results SHA-256 `f7a5744806df55bd603fbefc637f438756246f963cd5160c5596ec3c7919d3fe`. Require external/Pure group 21, cases 281–294, exactly **2 accept and 12 reject**, against the official verdicts and both implementations. Four rejection cases have signatures of 16,223/16,225 bytes; the other eight rejections must actually exercise the cryptographic path. Accepted cases include message/context lengths 8,192/0 and 1/74. Current [vector evidence](../pq-evaluation/reports/vectors.json) establishes only JS/native results, not EVM acceptance.
4. **Broaden positive coverage before integration.** Reuse the SHA2-192s deterministic and hedged official signatures from the retained [key-generation/signing evaluation](../pq-evaluation/reports/keygen-signing.json), and both directions of [native interoperability](../pq-evaluation/reports/interop.json). Consume only their public test messages, contexts, keys and signatures. Keep exact source provenance; selected vectors are not CAVP certification.
5. **Malformed/resource gate.** Check public-key/signature/context/message lengths before copying or hashing. Test empty and oversized inputs, truncated ABI heads/tails, offset arithmetic, trailing signature bytes, every signature-region boundary, wrong key/message/context/suite, Pure versus prehash, dirty padding and cross-call scratch aliases. Unit-test address type clearing, high tree bits, leaf bit 8, all 17 FORS offsets, checksum transitions and the deliberately ignored digest bits. Bound memory and chain loops; classify false verification, malformed ABI reverts and out-of-gas separately. Instrument expensive-call counts to show early length rejection performs none. Generate high-work valid-length invalid cases and late root mismatches; a normal valid signature is not a worst-case resource bound.
6. **Measured deployment gate.** Pin compiler, optimizer, metadata, source/runtime hashes, node binary and hardfork; calibrate calldata charging. Report actual signed gas limits, canonical local receipts, trace outputs, memory behavior and failure classification under a declared local budget. Preserve any out-of-gas result rather than calling it a semantic rejection or silently increasing the budget. A separate account integration follows only after this gate and code review: fresh suite-bound accounts, caps, revocation, replay protection, receipts and orderly migration must be tested again. No public deployment is part of this plan.

## ABI, fees and code-size constraints

A conventional `verifyPure(bytes,bytes,bytes,bytes)` call with a 48-byte key, 32-byte message, 16,224-byte signature and the local adapter's 37-byte context encodes to **16,644 bytes**, including selector, offsets, length words and padding. The reference's fixed-context `verifyDigest(bytes,bytes,bytes32)` adapter encodes the same key/signature to **16,452 bytes**. These sizes were checked with the current ethers ABI encoder; they exclude account-action arguments and transaction-envelope overhead. Use [Solidity's ABI rules](https://docs.soliditylang.org/en/v0.8.28/abi-spec.html#formal-specification-of-the-encoding), not raw signature size alone.

For the retained Cancun model, calldata contributes `4*zeroBytes + 16*nonzeroBytes` plus base intrinsic gas; the signature alone spans 64,896–259,584 data gas depending on byte content. This is not execution gas or a public fee quote. [EIP-2028](https://eips.ethereum.org/EIPS/eip-2028) and the later [EIP-7623 floor](https://eips.ethereum.org/EIPS/eip-7623) must not be mixed into one benchmark profile. Nitro also prices parent-chain posting separately, based on compressed transaction contribution and current pricing state: measure the actual target chain with [Arbitrum's fee model](https://docs.arbitrum.io/how-arbitrum-works/deep-dives/gas-and-fees). Do not assume the deployed Orbit chain's rules from an Anvil version label.

Enforce [EIP-170's 24,576-byte runtime limit](https://eips.ethereum.org/EIPS/eip-170) and [EIP-3860's 49,152-byte initcode limit](https://eips.ethereum.org/EIPS/eip-3860) in build checks. The retained SHA-512 wrapper is 3,249 bytes with the legacy Solidity 0.8.28 pipeline; its attempted IR build was 37,004 bytes. SHAKE's separate 4,400-byte IR wrapper is not part of this SHA2 verifier. Full linked code size and compiler behavior must be measured anew; split helper calls introduce additional code-identity, gas and memory-copy obligations. Primitive deployability does not establish full-verifier deployability, account safety or quantum resistance of the parent chain.
