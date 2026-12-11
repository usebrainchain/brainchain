# PQ agent account prototype

This testnet prototype authorizes agent spending with real ML-DSA-65 signatures. An immutable root key grants a session key a time window, per-task limit, and cumulative budget. The session posts escrowed tasks through BrainChain's existing `TaskBoard`; the root can revoke the grant and withdraw unspent tokens. The account has no ECDSA authorization or recovery path. ECDSA relayers pay gas but cannot authorize account actions.

The first public-testnet exercise passed on 6 December 2026 on chain `274630`, using account `0x67e0BFaFCFf98700D93FD2607d438E02A7e2727C`. A 10-token per-post / 25-token cumulative grant posted tasks 559 and 560 for 10 tUSDG each. A worker receipt verified in a separate process, invalid actions were rejected by simulation, and PQ root revocation blocked a previously valid session action. The root withdrew the 80 unspent tUSDG; 20 tUSDG remained in TaskBoard escrow. The restored encrypted root backup authorized the flow.

This is not a quantum-resistant blockchain. BrainChain's parent chain, sequencing, bridges, contract administration, and existing worker settlement remain outside this account's protection. ML-DSA-65's NIST category does not describe the security of this entire Keccak/EVM system. The implementation is an unaudited testnet experiment. See the [public exercise report](reports/exercise.json) and [deployment manifest](reports/deployment.json) for the recorded evidence; these observations do not establish finality or an independent security audit.

ML-DSA-65 is the implemented experimental suite, not a finalized production choice. The [updated roadmap](https://usebrainchain.com/roadmap#quantum) adds SLH-DSA authorization and migration evaluation following Offchain's PQ update. No hash-based verifier or algorithm switch is implemented here.

## Run locally

Requires Node.js 24 or later and Foundry (`forge` and `anvil`) on `PATH`.

```sh
git submodule update --init --recursive
cd ops/pq-agent
npm ci
node scripts/check-upstream.mjs
npm test
npm run rehearse
```

The upstream check verifies dependency revisions, rejects tracked edits and nonignored untracked dependency files, checks the Keccak helper hash, and runs 170 upstream JavaScript/vector checks. The Solidity tests exercise the real verifier separately from the account policy tests.

The rehearsal starts its own loopback Anvil instance with chain ID `274630`, generates an ephemeral relayer and temporary encrypted PQ key files, and stops Anvil when finished. It removes the original root file, restores its encrypted backup, checks that the identity is unchanged, and uses that root for the account flow. Temporary key files are removed at exit. It accepts no endpoint or live-key arguments and does not broadcast to a public chain. Its fixture token has six decimals and unrestricted minting for this test only.

The rehearsal deploys the actual pinned core `TaskBoard`, `DecisionLog`, and `ModelRegistry`. It funds the account with 1,000 fixture tokens, grants a 100-token per-post limit and 250-token total limit, and posts two 100-token tasks. It checks altered root grants, altered task content, ECDSA signatures, overspending, replay, and revocation against the real account and verifier. Negative cases use `eth_call`; successful actions are mined locally. Failed calls leave the checked nonces and spending unchanged.

An independent worker signs a work receipt, which a separate Node process verifies against independently supplied task context and worker identity. The root then revokes the grant and withdraws the remaining 800 tokens. The two task bounties remain in TaskBoard escrow at that point. The rehearsal advances the local clock past their deadlines and calls permissionless `finalize`; 200 tokens return to the original account. The restored root withdraws those later refunds. The grant remains revoked with 200 tokens charged to its cumulative budget. Hiring, grading, disputes and work payouts are not exercised.

Every successful account action uses the offline intent encoder's transaction data, decoded against the compiled contract ABI and checked against the contract's digest. The report binds the exact prototype source file hashes observed before the build; source changes during the run invalidate the report.

Public evidence is written to `reports/rehearsal.json`, `reports/work-receipt.json`, and `reports/receipt-context.json`. Reports contain no seeds or secret keys; local addresses cease to be usable after Anvil exits.

## Sign locally

`sdk/signer.mjs` generates ML-DSA-65 keys and signs 32-byte digests using pinned `@noble/post-quantum`. `sdk/intents.mjs` constructs domain-separated digests locally, binding the chain, account, board, token, action parameters, nonce, and expiry. The rehearsal compares these digests with contract views before signing. An RPC-provided digest alone is not an authorization request.

There are two distinct key hashes:

| Field | Bytes hashed | Use |
| --- | --- | --- |
| `signer.publicKeyHash` | Canonical 1,952-byte public key | Trusted worker identity in receipts |
| `signer.keyHash` | Expanded 38,112-byte verifier key | Root and session account authorization |

Signatures are 3,309 bytes. The verifier accepts an expanded key in calldata; the account binds its exact hash before verification. Key expansion is performed offchain and is not independently recomputed onchain from the canonical public key. The deployment script derives the expanded key from the supplied canonical root public key. The SDK is a prototype signer, not a hardware wallet or hardened key store.

The root identity, verifier, board, and token are immutable. There is no root rotation or lost-root recovery mechanism. Revocation applies to one grant ID, not every grant that uses the same session key. Revoke each outstanding grant separately. Cumulative limits count posted bounties and are not replenished by refunds.

The account has no route to TaskBoard's poster-only `raiseGradeBar`, `dispute` or `appeal` functions. This milestone exercises bounded posting and authorization, not the complete poster workflow. `finalize` is permissionless and returns eligible refunds to the original account, where the original root can withdraw them.

Changing signature families requires a new account implementation: this one also fixes ML-DSA key/signature lengths and its intent domain. While the root remains secure and usable, it can revoke sessions and withdraw available funds to a separately verified replacement. Existing task escrow remains associated with the old account; later refunds need separate handling. This is not recovery after a root compromise. The current receipt version likewise supports ML-DSA-65 only.

## Verify a receipt

```sh
node scripts/verify-receipt.mjs reports/work-receipt.json reports/receipt-context.json
```

The second file must come from the verifier's own task records and trusted worker enrollment. Required fields are `chainId`, `account`, `board`, `taskId`, `delegationId`, `requestHash`, `resultHash`, and `signerKeyHash`. Use decimal strings for numeric fields and the canonical public-key hash for `signerKeyHash`. Copying those expectations from an untrusted receipt defeats the identity and task-context check. A valid receipt authenticates the signed statement; it does not prove correct work, acceptance, or payment.

## Retain and restore a testnet key

`scripts/key.mjs` stores a 32-byte ML-DSA-65 seed in a versioned file encrypted with AES-256-GCM and fixed scrypt parameters (`N=131072`, `r=8`, `p=1`). Public identity, suite, KDF parameters, salt and nonce are authenticated. Files must be owned by the operator and mode `0600`; creation requires a private parent directory and never overwrites an existing file. Use a strong, unique passphrase and keep the encrypted backup and passphrase separately. This prototype does not provide hardware isolation or guaranteed memory erasure.

Passwords enter through a private file descriptor, never a command-line value or environment variable. The descriptor must reach EOF after 1–1,024 bytes. Bytes are used exactly; no trailing newline is stripped. For an interactive shell with `read -s`, this pattern reads without echoing and sends the bytes through a pipe:

```sh
read -r -s pq_passphrase
printf '%s' "$pq_passphrase" | node scripts/key.mjs create "$HOME/.config/brainchain/pq-testnet/root.json" --password-fd 3 3<&0 > root-public.json
unset pq_passphrase
```

Store the encrypted file in an independent backup location with the same permissions. Restore a copy into a private directory, unlock it with `key.mjs check`, and compare all public identity fields against the original `root-public.json`:

```sh
read -r -s pq_passphrase
printf '%s' "$pq_passphrase" | node scripts/key.mjs check "$HOME/.config/brainchain/pq-testnet-restored/root.json" --password-fd 3 3<&0 > restored-public.json
unset pq_passphrase
```

`key.mjs inspect FILE` displays only public metadata with `authenticated:false`; it does not prove that the encrypted seed matches. `check` unlocks, regenerates and verifies the identity before returning `authenticated:true`. These fields are local tool output, not an attestation. Repeat creation for separate session and worker keys. No real operator keys are created by the tests or retained by the rehearsal.

## Review and sign an account action offline

Use the [operator format](OPERATOR.md) for trusted account context and structured requests. Confirm the account, board, token and root identity from your own deployment records; for posting, independently confirm the grant ID and expanded session-key hash. Do not copy trust expectations from an untrusted request. The commands make no RPC calls.

```sh
node scripts/intent.mjs review request.json context.json
```

Review every action parameter and copy the displayed digest into `pq_digest`. Amounts are raw token units. Signing requires that exact reviewed digest, so a changed recipient, grant, amount, context or nonce cannot silently replace the reviewed action:

```sh
read -r -s pq_passphrase
printf '%s' "$pq_passphrase" | node scripts/intent.mjs sign "$HOME/.config/brainchain/pq-testnet/root.json" request.json context.json signed-intent.json --reviewed-digest "$pq_digest" --password-fd 3 3<&0
unset pq_passphrase
node scripts/intent.mjs verify signed-intent.json context.json
```

The envelope contains the reviewed request, signature and exact zero-value account transaction, but no secret key. Offline verification checks the signature and transaction encoding, not current nonce, balance, grant state, chain availability or fees. The separate relay command below verifies deployed code and simulates before a new broadcast. Signed envelopes authorize their actions until used, expired or invalidated; handle them accordingly.

Workers can sign receipt input with a retained worker key:

```sh
read -r -s pq_passphrase
printf '%s' "$pq_passphrase" | node scripts/sign-receipt.mjs sign "$HOME/.config/brainchain/pq-testnet/worker.json" receipt-input.json work-receipt.json --password-fd 3 3<&0
unset pq_passphrase
node scripts/verify-receipt.mjs work-receipt.json receipt-context.json
```

## Check and prepare public testnet

```sh
npm run preflight:testnet
```

This read-only check records the chain ID, one pinned block, board/token runtime hashes, token binding, pause state and task limits in `reports/testnet-preflight.json`. It rechecks the block hash and chain ID after reading. It sends no transaction, uses no keys and omits the RPC endpoint from the report. An old head warns because an idle Nitro chain can stop producing blocks; liveness remains unproven by these reads. Paused boards, future timestamps and invalid configuration still fail. Optional ArbGasInfo calls record the chain's transaction and block gas limits. Runtime hashes are observations, not audited source verification.

After creating and restoring the intended root, prepare a deployment from its public identity:

```sh
npm run deploy:testnet -- --owner restored-public.json
```

Alternatively set `OWNER_PUBLIC_KEY` to a canonical ML-DSA-65 public key as a `0x`-prefixed 1,952-byte hex string, generated and retained by your intended root signer, and run `npm run deploy:testnet`. The root secret is never needed by this script. Do not provide a keystore to `--owner`.

```sh
npm run deploy:testnet
```

The default command compiles, checks pinned dependencies and compiler settings, and writes `reports/deployment-plan.json`. It makes no RPC calls and sends no transactions. The plan includes public-key bindings, upstream revisions, the prototype's own revision/dirty state and source content hashes, compiler settings, creation hashes and the helper runtime hash. Source changes during preparation or before sending invalidate the plan.

Only an explicit send command broadcasts:

```sh
npm run deploy:testnet -- --owner restored-public.json --send --journal "$HOME/.config/brainchain/pq-testnet/deployment-journal.json" --relayer-keystore "$HOME/.config/brainchain/pq-testnet/relayer.json" --relayer-password-file "$HOME/.config/brainchain/deployer.pass"
```

The relayer file options unlock an owned private Ethereum V3 scrypt keystore for testnet gas. A trailing line ending in that keystore's password file is removed for compatibility with the existing operator files. `RELAYER_PRIVATE_KEY` remains an alternative to those two options; never supply both. `RPC_URL` optionally selects an endpoint; its reported chain ID must be `274630`. Transactions are also signed for that chain ID. The board and token addresses come from the pinned core testnet manifest; the script checks that board code exists and its token matches. This pins the configured address and token, not an independently audited TaskBoard runtime identity.

The script deploys the exact pinned Keccak helper, this project's direct `PQVerifier`, and the account. It provides no arbitrary-verifier option. It reconstructs the exact verifier/account runtime from local artifacts and compiler AST immutable references, checks every code and identity binding at a canonical block hash, then writes `reports/deployment.json`. Board/token administration, the RPC endpoint and parent-chain finality remain separate assumptions.

Each transaction is signed and durably recorded in the journal before broadcasting. Retry the same command with the same journal and source commit: it resumes only the recorded bytes, verifies canonical receipts and runtime code, and refuses nonce conflicts, changed parameters or failed transactions. Gas and fee caps apply, with a cumulative worst-case budget per journal. The deployment and exercise journals have separate budgets; check the combined available balance before running both. The journal stores signed public transactions, never private keys. It uses private files, atomic writes and an exclusive lock. A stale lock requires explicit inspection and `clearDeploymentLock(path, expectedLockId)` from `sdk/deployment-journal.mjs`; it is never silently removed. Freeze the source commit before sending and keep it available for recovery.

## Verify and relay a deployed account

```sh
node scripts/verify-deployment.mjs reports/deployment.json --output reports/verified-deployment.json
node scripts/relay.mjs --envelope signed-intent.json --context context.json --deployment reports/deployment.json --relayer "<public relayer address>" --output relay-plan.json
```

Verification rebuilds and checks dependency pins, source hashes and every account/verifier immutable against the onchain runtime. The default relay command performs the same code checks plus signature verification, current-state simulation and gas estimation. It unlocks no wallet and sends no transaction. A new broadcast requires `--send`, `--journal`, `--relayer-keystore` and `--relayer-password-file` in addition to those arguments. Unknown transactions are re-simulated before broadcasting; already-mined evidence can be recovered after intent expiry without executing the action again. Use a new output file for the send evidence. Repeating a completed send accepts only an identical existing evidence file.

## Public exercise and evidence bundle

`scripts/exercise-testnet.mjs --deployment reports/deployment.json` verifies the deployment and prints a read-only plan. Its explicit `--send` flow requires retained root/session/worker keys, their passphrase file, an encrypted relayer keystore, a private journal and an output directory. It uses 100 faucet test tokens, a 10-token per-post cap and 25-token cumulative cap, then posts two 10-token tasks, checks signed receipts and rejection cases, revokes the grant and withdraws the 80 unspent tokens. The existing 20-token escrow remains subject to TaskBoard settlement. The runner records its requests before submitting them and resumes the same envelopes and journal stages.

`scripts/export-evidence.mjs --output NEW_DIRECTORY` produces a standalone source bundle with exact public dependency pins and a bootstrap script. Public deployment, verification, exercise and receipt evidence is opt-in through explicit file arguments. The exporter excludes operator keys, passphrases, deployment journals, raw relayer transactions, caches and private repository history. Exporting writes local files only; it does not publish or upload the bundle.

## Pinned implementation and limits

- [ETHDILITHIUM](https://github.com/ZKNoxHQ/ETHDILITHIUM/tree/ccdc874beed00253e5ed7818c0c4d40fb3989ccc), revision `ccdc874beed00253e5ed7818c0c4d40fb3989ccc`, supplies the actual calldata ML-DSA-65 verifier. `src/PQVerifier.sol` imports that implementation directly. Other upstream branches contain different parameter sets.
- [BrainChain core](https://github.com/usebrainchain/brainchain/tree/9a056ff7e27f1a416cb7634b5e0da244d6c1e87a), revision `9a056ff7e27f1a416cb7634b5e0da244d6c1e87a`, supplies the task contracts and testnet address manifest.
- Solidity `0.8.30`, Cancun, IR compilation, and 1,000,000 optimizer runs are required. The deployment script asserts artifact metadata matches these settings.
- The Keccak helper is pinned by runtime hash `0x4afb4435879cdf8e50474c7aab2bc3a679caed432550ad6dba64f509309a817b`. Its original core source generator is unavailable upstream. Tests and bytecode pinning do not replace a reproducible source build or independent audit.
- The verifier, account, SDK, expanded-key encoding, gas behavior on the actual Orbit chain, and deployment process still need independent review. This prototype does not establish a system-wide NIST security category or a “quantum proof” claim.

The broader migration plan is in [public quantum roadmap](https://usebrainchain.com/roadmap#quantum).
