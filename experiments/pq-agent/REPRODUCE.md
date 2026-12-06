# Reproduce the PQ agent experiment

Requires Node.js 24+, Git and Foundry with Solidity 0.8.30. This directory contains a source snapshot and explicitly selected public reports. It includes no operator keys, transaction journals or private repository history.

Run from this directory:

```sh
node bootstrap.mjs
npm ci
node scripts/check-upstream.mjs
npm test
npm run rehearse
```

Bootstrap checks bundle file hashes, records a neutral local source snapshot, and fetches only the public dependency commits listed in BUNDLE.json. Network access is required for public Git and npm dependencies. Rehearsal starts its own local Anvil chain; it does not submit public transactions.

When reports/deployment.json is included, independently verify its deployed code:

```sh
node scripts/verify-deployment.mjs reports/deployment.json --output reports/verified-again.json
```

When a receipt and its context are included:

```sh
node scripts/verify-receipt.mjs reports/work-receipt.json reports/receipt-context.json
```

Check the worker identity and task context against your own trusted records. Receipt verification alone does not establish work correctness or payment. Exercise summaries contain transaction hashes and check results; separate negative-call calldata files are excluded. Export validates and projects report fields, but does not independently prove their assertions. The verification command checks live code against the local build.

BUNDLE.json records the original source revision and content digest. The bootstrap commit has a new local revision; it does not recreate private history. The source content digest is the reproducible comparison. README.md and OPERATOR.md retain links to the broader operations repository where applicable.
