# Orderly PQ account migration rehearsal

This local experiment moves authority and balances between two existing immutable ML-DSA-65 agent accounts while both roots still work. It does not rotate a root in place, recover a lost root, or migrate to SLH-DSA. No public chain or operator key is used.

Bootstrap the sibling `pq-agent` prototype first so its pinned dependencies, compiler artifacts and source check are available. Then run:

```sh
npm test
npm run rehearse -- --anvil /path/to/anvil-1.5.1 --out reports/new-rehearsal.json
```

The [retained report](reports/rehearsal.json) records source and runtime hashes, both root signatures, inventories, worker receipt contexts, receipts and negative cases. Its SHA-256 is `dca65ac2c8e4961308e48f6ef6bf96470785330607945a061c146b00ac551a3b`. The runner creates a nonforked loopback node and generated in-memory keys. Chain ID 274630 is used for SDK compatibility; its transaction hashes are local artifacts, not public-testnet transactions.

## What passed

The old account starts with 100 fixture tokens. Two grants post tasks holding 20 and 15 tokens in escrow. An inventory binds the old/new accounts, canonical block, runtime hashes, roots, grants, task history, nonces, worker context and expiry. Both roots sign separate certificate roles, proving possession of the new key and authorization by the old root.

All old grants are revoked before the current inventory is compared with the approved one. The old root moves the 65 liquid tokens to the new account. A fresh grant posts a 10-token task there, and the worker is enrolled under the new account context. Old worker receipts cannot be replayed as new-account receipts.

After the two unfilled old tasks expire, their 35 tokens return to the original poster: the old account. A second valid old-root withdrawal forwards those tokens to the new account. The final accounting is old account 0, new account 90, new escrow 10. Cumulative spending on the old grants remains charged at 20 and 15; refunds do not renew delegation budgets.

The retained run has 26 main-branch transactions, including four deliberately mined reverts, and 21 negative checks. A separate three-transaction branch makes an old session post after certificate creation. The live inventory comparison rejects the stale balances, task set and spending after revocation. Snapshot restoration keeps that branch out of the successful migration accounting.

## Enforcement and remaining work

The dual-root certificate is strict offchain metadata. It is never submitted to the existing contracts. Onchain enforcement comes from the existing signed revoke, withdraw, authorize and post intents, including their domains, nonces, amounts and expiry. The workflow is not atomic; there is no global freeze. A still-working old root can create another grant or change the balance, which requires a fresh plan.

Inventory completeness assumes honest canonical RPC history from trusted deployment blocks. Root events are reconciled against the root nonce; session posts and spend are reconciled against storage. This is not an event-inclusion proof. Tasks already hired, paid, disputed or appealed need their own settlement treatment. The account still lacks those poster-only workflows.

Production migration needs a durable operating journal, an explicitly enforced migration/recovery policy, broader task outcomes, independent review and a tested way to retain or recover old authority until escrow is settled. The current immutable root has no independent lost-key recovery. The classical relayer, TaskBoard administration, parent chain and helper provenance remain outside this rehearsal's protection.
