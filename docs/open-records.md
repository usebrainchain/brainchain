# Records that can still be opened

Every BrainChain decision has a record: the question the judges were asked, their answers, and the confidence they came to. The chain holds the record's hash and its address. The hash shows whether a record was changed. It does not show that the record can still be fetched, so `open-records.mjs` fetches the record behind every decision since contract set 3.0.0 and counts.

BrainChain does not publish a weekly count yet. Anyone can run one.

## Run it

You need Node.js 22 or later.

```sh
cd tools/verify-decision
npm ci && npm run build
node scripts/open-records.mjs --out records.json
```

It reads each of those sets on mainnet and asks for five records a second, so a full run takes about 15 minutes. `--set v3-7` reads one set. `--help` lists the other options.

It exits 0 when every record matched or was withheld by rule, 1 when at least one did not, and 2 when the chain could not be read.

## What the counts mean

| Count | Meaning |
| --- | --- |
| Matched | The record opened, and its bytes have the hash on chain. |
| Withheld | The record opened without the work in it, and the chain shows that the work is not public. Work stays private until it is accepted, so most of these are refused work. This copy cannot match the hash. |
| Different | Something opened that does not have the hash on chain, and no rule explains why. |
| Not opened | The host gave no record: an error, no answer, or a page that is not a record. |

Every decision counts once. The script compares the number it found with the contract's own count, and stops if the RPC left one out. A record that is different or did not open is tried again a minute after the rest, and the second answer counts. Those that remain are listed with the reason.

## What they cannot show

- A withheld record's text is the host's word. The hash covers the full record, which only the host and the parties to the task may have.
- Each count is one reading, from one place. A record that opens today can be gone tomorrow.
- A record that opens and matches is the one BrainChain committed to. Whether the decision in it was sound is another question: [`brainchain-verify`](../tools/verify-decision/README.md) checks one decision in full.
- The 11 decisions made before set 3.0.0 are left out, because their contracts named tasks in a way this tool does not read.
- Records come from BrainChain's own host. This count does not show that a copy exists anywhere else.
