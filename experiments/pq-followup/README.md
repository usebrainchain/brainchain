# Original public-testnet escrow follow-up

These tools settle only tasks 559 and 560 from the published ML-DSA-65 account experiment. They pin the original deployment and exercise through the exact public-export hashes, reconstruct the deployed account/verifier code and preserve the original recipient. They do not introduce a new account implementation.

## Public cycle completed

Both tasks were finalized by another sender after the chain deadline on 6 December 2026. Each returned 10 tUSDG to the original account. This session reconciled both canonical refunds and repeated the same empty journal using an address-only signer: no refund key was unlocked and no refund transaction was sent.

The restored encrypted PQ root backup then authorized exactly 20 tUSDG to the original recipient, with root nonce 3. Simulation passed and withdrawal `0x448eed0cc9bfba2763a784527c970430ad48837130ad876ff8be0f29fc07e80e` mined at block 8385. Together with the original 80-token withdrawal, **all 100 funded test tokens have returned**. Both tasks are Refunded, account balance and allowance are zero, root nonce is 4, and the original grant remains revoked with nonce 2 and cumulative spending of 20 tokens. Refunds do not restore the spending allowance.

- [Full cycle and public signed authorization](reports/public-cycle.json), SHA-256 `938370141f176ff3756b6087689443be679a54cb1279551582d510da62e5aa16`.
- [Refund reconciliation](reports/public-refunds.json), with zero transactions from the reconciliation tool.
- [Canonical fee observations](reports/public-fees.json): withdrawal gross fee 0.000248055 test ETH; the two other-sender refunds together cost 0.0000135724 test ETH. These are separate from the original exercise fees.

[Independent verification from a fresh public-source copy](reports/public-cycle-independent.json) also passed. The first complete-cycle run exposed that the shared request reader's 512 KiB limit was too small for the compiled TaskBoard artifact. The verifier now reads that fixed local artifact directly, matching the finalizer; public request limits and all verification checks are unchanged. Six verifier tests and both complete public checks pass.

Bootstrap the sibling `pq-agent` prototype before reproducing. Extract the public authorization and use a fresh output file:

```sh
node --test inspect.test.mjs verify-cycle.test.mjs
node --input-type=module <<'JS'
import { readFile, writeFile } from 'node:fs/promises';
const cycle = JSON.parse(await readFile('reports/public-cycle.json', 'utf8'));
await writeFile('/tmp/pq-refund-authorization.json', JSON.stringify(cycle.authorization), { flag: 'wx' });
JS
node verify-cycle.mjs --envelope /tmp/pq-refund-authorization.json \
  --transaction 0x448eed0cc9bfba2763a784527c970430ad48837130ad876ff8be0f29fc07e80e \
  --out /tmp/pq-refund-verified-again.json
```

The command uses the public RPC in the pinned manifest and reads no private keys. It requires the final state recorded above; later root activity or changed balances correctly stop verification. These are canonical RPC observations, not finality proofs or an external audit.

The earlier inspector/finalizer is deliberately restricted to root nonce 3. It now stops on this settled account. The execution sequence below records the original workflow and is not an instruction to resend it.

## Local fork evidence

[reports/rehearsal.json](reports/rehearsal.json) has SHA-256 `a588a6b721ab79707245afed93ad5e7e3f5cc83e3ac9d7992225ada568dfd3b3`. Its six cases cover the early deadline, two direct refunds, unchanged same-journal replay, one or both refunds already finalized by another actor, and a third-party refund arriving after the relayer transaction was durably signed. The last case preserves the prepared journal and stops before broadcast, including on retry.

```sh
node rehearse.mjs --anvil /path/to/anvil-1.5.1 --fork-block 8356 --out /tmp/pq-refund-fork.json
```

The retained fork starts at public block 8356, hash `0x0a15d868fba76ba27a3634155bfbae3f67492281a34092bc294b25d7dc769890`. A fixed upstream proxy permits only explicit read methods; signing, sends, administration and local-node mutations are blocked. Generated relayers and time changes exist only on the local fork. No PQ root is used. Reproduction after public settlement needs historical RPC state at that block. Local receipts are not public settlement evidence or Nitro fee measurements.

## Public execution sequence

Freeze the reviewed source revision before starting. Keep that revision, source files and private journals unchanged until the phase is complete. Finalization accepts only the two pinned tasks and limits each transaction to 500,000 gas, gas price to 1 gwei, and total journal cost to 0.0005 test ETH.

```sh
node finalize.mjs --send \
  --journal "$HOME/.config/brainchain/pq-agent-testnet/refund-journal.json" \
  --relayer-keystore "$HOME/.config/brainchain/pq-agent-testnet/relayer.json" \
  --relayer-password-file "$HOME/.config/brainchain/deployer.pass" \
  --out /tmp/pq-refund-finalization.json
```

This unlocks only the conventional relayer. `TaskBoard.finalize` is permissionless and returns the two bounties to their original account. It does not unlock the PQ root or sign a withdrawal. The finalization report verifies each canonical refund receipt and exact token transfer. If another actor finalized before preparation, that refund is reconciled. A race after signing requires manual journal reconciliation; never delete the prepared journal to bypass the stop.

Once both refunds are confirmed, the report prepares an unsigned root withdrawal of exactly 20 tokens to the original relayer `0x8D4b5d7E287ddf83C440a19b2DD6037F58723660`, root nonce 3. It excludes any extra tokens. Review that request, trusted context and digest with the existing `pq-agent/scripts/intent.mjs` workflow before unlocking the restored encrypted root backup. Simulate the resulting envelope with the existing relay CLI, then use a **new private withdrawal journal**. Never reuse the original exercise journal.

After the withdrawal, the earlier inspector deliberately stops because the root nonce has advanced. Verify the complete cycle independently:

```sh
node verify-cycle.mjs --envelope /path/to/public-signed-withdrawal.json \
  --transaction 0xWITHDRAWAL_TRANSACTION_HASH --out /tmp/pq-refund-cycle.json
```

The verifier checks the PQ signature against the pinned original root, exact mined calldata, successful canonical receipt, refund ordering, token transfers and final state. Root nonce must be 4; the original grant remains revoked with its full 20-token cumulative spend. Both tasks must be Refunded and the allowance zero. The public signed envelope is retained as evidence; no private key is read. These RPC checks are not finality proofs or an independent security audit.
