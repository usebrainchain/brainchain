# Original public-testnet escrow follow-up

These tools settle only tasks 559 and 560 from the published ML-DSA-65 account experiment. They pin the original deployment and exercise through the exact public-export hashes, reconstruct the deployed account/verifier code and preserve the original recipient. They do not introduce a new account implementation.

The tasks each hold 10 test tokens. They become eligible for an unfilled-task refund when the **chain timestamp exceeds 1796522384**: earliest 6 December 2026 at 01:59:45 UTC / 02:59:45 Copenhagen. Host time alone does not satisfy this condition. The original account is `0x67e0BFaFCFf98700D93FD2607d438E02A7e2727C` on chain 274630.

Bootstrap the sibling `pq-agent` prototype before running these commands from this directory. Reads use the public RPC in its pinned deployment manifest; the CLI accepts no endpoint override.

```sh
node --test inspect.test.mjs verify-cycle.test.mjs
node inspect.mjs --out /tmp/pq-refund-inspection.json
node finalize.mjs --out /tmp/pq-refund-dry-run.json
```

Each output must be a new file. Inspection reads the account, grant and tasks at a canonical block. Unexpected root activity, changed code, a task outside the unfilled/refunded states, or changed grant spending stops the workflow. The revoked grant must retain nonce 2 and spending of 20 tokens. The root remains at nonce 3 until the separate final withdrawal.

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
