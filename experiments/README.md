# Experiments

## PQ agent accounts

[pq-agent](pq-agent/) contains the standalone source and selected public evidence for the 6 December 2026 BrainChain testnet exercise. ML-DSA-65 root authorization granted a session key capped posting authority; the exercise posted tasks 559 and 560, verified a signed worker receipt, revoked the grant, and withdrew the unspent test tokens. The existing core contracts and deployed mainnet contracts are unchanged.

Use [REPRODUCE.md](pq-agent/REPRODUCE.md) for the public bundle instructions. The snapshot README also describes its original operations-repository layout. To keep dependency downloads and the bootstrap's local Git snapshot outside this checkout:

```sh
export_dir=$(mktemp -d "${TMPDIR:-/tmp}/brainchain-pq-evidence.XXXXXX")
cp -R experiments/pq-agent/. "$export_dir/"
cd "$export_dir"
node bootstrap.mjs
npm ci
node scripts/check-upstream.mjs
npm test
node scripts/verify-deployment.mjs reports/deployment.json --output reports/verified-again.json
node scripts/verify-receipt.mjs reports/work-receipt.json reports/receipt-context.json
npm run rehearse
```

The commands verify the published receipt before rehearsal writes its own local receipt and context into `reports/`. Preserve the original bundle or use a separate copy for each check.

`BUNDLE.json` binds each included file and the exact public dependency revisions. Deployment, post-exercise verification and exercise reports all name source revision `d5e38cf74f565ab32ade83decc5fc4a1a020c79e` and source digest `239ac1fcc1da71e140da2a828ed3b641514640206387bf811b364c5ec9a7ded4`. That revision identifies the original source snapshot; private repository history is not included. The content digest is the reproducible comparison.

This is an unaudited account experiment, not a quantum-resistant chain. The Keccak helper is pinned bytecode with no available upstream source generator. The root is immutable with no rotation or lost-root recovery. Negative checks are recorded `eth_call` summaries; their full signed calldata is excluded. Receipt verification authenticates the statement and expected context, not correct work, acceptance or payment. Parent-chain finality, sequencing, bridges, contract administration and existing worker settlement remain separate assumptions. Follow the [public roadmap](https://usebrainchain.com/roadmap#quantum) for remaining work.
