# Experiments

## PQ agent accounts

[pq-agent](pq-agent/) contains the standalone source and selected public evidence for the 6 December 2026 BrainChain testnet exercise. ML-DSA-65 root authorization granted a session key capped posting authority; the exercise posted tasks 559 and 560, verified a signed worker receipt, revoked the grant, and withdrew the unspent test tokens. The existing core contracts and deployed mainnet contracts are unchanged.

Use [REPRODUCE.md](pq-agent/REPRODUCE.md) for the public bundle instructions. The snapshot README also describes its original operations-repository layout. Copy both sibling directories outside this checkout before bootstrapping: the local resource study imports the frozen account source, and bootstrap creates a local Git snapshot and downloads dependencies.

```sh
export_dir=$(mktemp -d "${TMPDIR:-/tmp}/brainchain-pq-evidence.XXXXXX")
cp -R experiments/pq-agent experiments/pq-evaluation "$export_dir/"
cd "$export_dir/pq-agent"
node bootstrap.mjs
npm ci
node scripts/check-upstream.mjs
npm test
node scripts/verify-deployment.mjs reports/deployment.json --output reports/verified-again.json
node scripts/verify-receipt.mjs reports/work-receipt.json reports/receipt-context.json
npm run rehearse
cd ../pq-evaluation
npm ci --ignore-scripts
npm test
```

The commands verify the published receipt before rehearsal writes its own local receipt and context into `reports/`. Preserve the original bundle or use a separate copy for each check.

`BUNDLE.json` binds each included file and the exact public dependency revisions. Deployment, post-exercise verification and exercise reports all name source revision `d5e38cf74f565ab32ade83decc5fc4a1a020c79e` and source digest `239ac1fcc1da71e140da2a828ed3b641514640206387bf811b364c5ec9a7ded4`. That revision identifies the original source snapshot; private repository history is not included. The content digest is the reproducible comparison.

## Signature evaluation

[pq-evaluation](pq-evaluation/) adds a local ML-DSA-65 / SLH-DSA-192s comparison, 28 official NIST sample checks against two implementations, 32 cross-implementation verdicts, and 34 local ML-DSA gas observations. Its reports bind the measured source files, public inputs and native executable versions/hashes. The frozen `pq-agent` bundle is unchanged; evaluation files are separate and are not covered by its `BUNDLE.json`.

See the [evaluation README](pq-evaluation/README.md) for exact commands, fresh output paths, OpenSSL capability requirements and the compatible Anvil calibration. The NIST corpus is downloaded into an ignored cache when requested; neither that cache nor native binaries are included here. Existing reports are not overwritten. The default installed Anvil used during this study failed the required Cancun gas calibration, so select a compatible executable before repeating resource measurements.

These are sample checks and local observations, not NIST certification, a security audit or an onchain SLH-DSA implementation. Pure signatures over the synthetic benchmark digest use an explicit nonempty context, which differs from the deployed account's empty context. Native interoperability and local CPU timings do not establish EVM costs or whole-chain quantum resistance.

This is an unaudited account experiment, not a quantum-resistant chain. The Keccak helper is pinned bytecode with no available upstream source generator. The root is immutable with no rotation or lost-root recovery. Negative checks are recorded `eth_call` summaries; their full signed calldata is excluded. Receipt verification authenticates the statement and expected context, not correct work, acceptance or payment. Parent-chain finality, sequencing, bridges, contract administration and existing worker settlement remain separate assumptions. Follow the [public roadmap](https://usebrainchain.com/roadmap#quantum) for remaining work.
