# Cross-check the SLH gas sweep with Geth

This is a local replay of 207 signed transactions. Each of the 69 intents runs with a 15M gas limit, a 12M
limit and the corresponding account budget. All 65 first posts branch from the same authorized state, one
per URI length from 0 to 64 bytes. The other four intents authorize the session, withdraw funds, revoke it
and advance the epoch. The checker uses Geth's Cancun transaction processor on chain ID 31337.

Run `bash check.sh` to reproduce this sweep and the [failure, retry and duplicate study](#failure-retry-and-duplicate)
covering another 276 transactions.

## Reproduce the original sweep

Run from this directory with Go 1.24 or newer and `xz`. The initial build downloads the pinned modules.
Once built, the checker reads local files only. It needs no Anvil binary, RPC connection or signing key.

```sh
set -eu
work=$(mktemp -d)
export GOWORK=off
go mod download
go mod verify
CGO_ENABLED=0 GOPROXY=off go build -mod=readonly -o "$work/check" .
xz -dc ../../reports/gas-replay-fixture.json.xz > "$work/fixture.json"
"$work/check" -fixture "$work/fixture.json" > "$work/geth-replay.json"
cmp "$work/geth-replay.json" ../../reports/geth-replay.json
```

The [Anvil report](../../reports/gas-replay.json) pins the uncompressed fixture SHA-256. To regenerate the
fixture from the recorded test keys, run [gas-replay.mjs](../gas-replay.mjs) with `--fixtures-out` pointing
to a new JSON file using the [package instructions](../../README.md). The [Geth report](../../reports/geth-replay.json)
records the two input hashes and SHA-256 hashes of the checker's source and module files. The checker requires
[go-ethereum v1.16.7](https://github.com/ethereum/go-ethereum/tree/b9f3a3d964ed3d31e710ec7dd66da9181477ecb2)
with the module checksum in [go.sum](go.sum).

## What the checker compares

For every signed transaction, the checker verifies the transaction hash, signed gas limit, calldata hash,
intent digest, successful receipt and gas used, ordered event logs, top-level return data and call count.
It checks that one direct call to the verifier returns true, compares gas forwarded and spent there, and
counts SHA-256 calls. This is a transaction-level comparison. It does not validate consensus, prove gas
sufficiency for other inputs or measure network fees.

### State roots

The raw post-state roots differ. The checker first rebuilds every Anvil account and storage trie from the
unaltered allocation and requires its raw root to match Anvil's. It then imports the same allocation into
Geth with two explicit changes.

- Anvil 1.5.1 records an empty account at the SHA-256 precompile address `0x02`. The checker omits it only
  after checking that balance, nonce, code and storage are all empty. [EIP-161](https://eips.ethereum.org/EIPS/eip-161)
  describes the clearing of touched empty accounts.
- When Anvil records an explicit zero storage value, the checker leaves that slot absent. Geth
  [deletes zero-valued slots](https://github.com/ethereum/go-ethereum/blob/b9f3a3d964ed3d31e710ec7dd66da9181477ecb2/core/state/state_object.go#L320-L338)
  from the storage trie.

The report's `states` map uses raw Anvil roots as keys. Each entry gives the corresponding Geth root,
whether the empty precompile account was omitted and the exact zero-valued slot keys by contract.
Every transaction runs on a separate copy of the converted initial state. Its resulting root must equal
the root independently computed from the converted final allocation. This includes balances and nonces
for the relayer and miner. The checker never substitutes an expected value for an execution result.

## Failure, retry and duplicate

On 19 December 2026 we reused the signed instructions from the 207-transaction sweep.
We varied the relayer's transaction envelope while keeping the agent or owner's authorization
and the entire account calldata intact. [Geth v1.16.7](../../reports/geth-boundary.json) and
[Anvil 1.5.1](../../reports/anvil-boundary.json) each executed the same 276 new local transactions.

For each of 69 intents, let **L** be the gas limit predicted from its successful 12M execution.
The direct control and the three-step sequence below begin at the same state.

| Branch | Supplied gas | Expected and observed result on both clients |
| --- | ---: | --- |
| Direct control | L | Success with the original gas charge, logs, return data and application state |
| Sequence, block 1 | L − 1 | Failure with no logs or application changes |
| Sequence, block 2 | L | Same authorization succeeds with a fresh relayer nonce |
| Sequence, block 3 | 12,000,000 | Duplicate rejected before any external call |

There is **no restore between the three blocks**. For the retry the relayer signs a new outer transaction.
The SLH signature is unchanged. The relayer pays for failed attempts and uses up an outer nonce each time.
Only a successful action consumes the corresponding agent or owner authorization.

| Action | Cases | Passing L | Receipt gas on success | Duplicate error |
| --- | ---: | ---: | ---: | --- |
| Authorize | 1 | 11,311,858 | 11,251,729 | BadNonce |
| Post and fund escrow | 65 | 11,425,422–11,546,767 | 11,397,736–11,519,081 | BadNonce |
| Withdraw | 1 | 11,291,987 | 11,157,620 | BadNonce |
| Revoke | 1 | 11,348,631 | 11,181,401 | GrantRevoked |
| Revoke all | 1 | 11,316,472 | 11,146,786 | StaleEpoch |

The 65 task cases are separate first posts on the same initial grant. They cover one signed input for each
brief URI length from 0 to 64 bytes. The other four cases exercise distinct owner actions.

### Where the failure happens

The most demanding case has a 37-byte brief URI. At **11,546,766 gas**, the verifier and the TaskBoard call
both return successfully. Anvil records the board reading a zero balance, receiving 5,000,000 base units of
the six-decimal test token, and reading the increased balance. Geth independently reads that balance at
the faulting instruction. The outer account then tries to reset its reentrancy guard at program counter
2378 with 2,300 gas left. [EIP-2200](https://eips.ethereum.org/EIPS/eip-2200) requires more than 2,300
for a storage write. This late failure discards the transfer, posting, grant updates and logs.

At **11,546,767 gas** the guard reset succeeds. Execution plus intrinsic gas costs 11,544,581 before
refunds. The 25,500 refund reduces the receipt to **11,519,081 gas**. A relayer that supplied just
the receipt amount would miss the observed threshold by 27,686. The highest threshold is **453,233**
below the 12M budget. All 65 posts hit this storage rule at L − 1. In the four owner calls it is the
verifier that runs out of gas under [EIP-150](https://eips.ethereum.org/EIPS/eip-150) forwarding.

### Reproduce both studies

From this directory, run `bash check.sh` with Bash, Go 1.24 or newer and xz. Preserve LF line endings.
The first run downloads and verifies Go modules. The script then disables the Go module proxy, builds the
[original replay](main.go), compares its output byte for byte and runs the [boundary tests](boundary_test.go)
without test caching. No funded key, node, Anvil installation or RPC connection is required. The test
regenerates local chain 31337 transactions with the fixture's public relayer key. It checks the original
12M envelopes before signing the new ones. Never fund this key.

The [comparator](compare_test.go) checks the retained Anvil evidence against the fresh Geth run.
It verifies the four transaction hashes per intent and rebuilds all 276 raw Anvil roots from the fixture
allocations and the expected deltas. It uses the [same conversion](#state-roots) to check each Geth root.
The direct control matches the original post-state. The retry includes one extra relayer charge and
nonce increment from the failure and, for posts, a one-second increase in `postedAt`. Anvil materialized
an empty SHA-256 account on the first failure. No other changes are allowed on a rejection.

To rerun Anvil itself, install the [pinned package dependencies and binary](../../README.md#retained-slh-runs).
The retained Anvil executable is a macOS arm64 build. From this directory use the following commands.

```sh
set -eu
work=$(mktemp -d)
xz -dc ../../reports/gas-replay-fixture.json.xz > "$work/fixture.json"
node ../anvil-boundary.mjs --anvil /path/to/anvil-1.5.1 \
  --fixture "$work/fixture.json" --boundaries ../../reports/geth-boundary.json
```

This [Anvil run](../anvil-boundary.mjs) rebuilds the contracts, deploys to a fresh loopback node, checks
the runtime hashes and compares both successful call trees with their original trace after excluding
gas forwarded. It verifies the complete state dumps on failures and retries. The direct and underfunded
cases share a parent. Parent hashes and PREVRANDAO can differ from the original sweep. The Geth trace
checker rejects accesses to block history or PREVRANDAO on the successful paths.

### Why these limits work for the recorded paths

The [Geth tracer](trace_test.go) walks each successful frame and tracks its largest entry-gas requirement.
It takes the maximum of the frame's total gas spent before refunds, the cost before each storage write plus
2,301, and the cost through each call's overhead plus the gas needed to supply its child.
For a child requiring n positive units, the parent needs n + floor((n − 1) / 63) after call overhead.
A zero requirement needs zero. The top-level calculation adds intrinsic gas.

The tracer checks that each GAS opcode feeds the next zero-value CALL or STATICCALL and that the observed
forwarding matches the Cancun rule. It rejects unsupported calls, native balance reads and child failures.
The path digest records ordered program counters and frame entries and exits including call types, targets,
input and output hashes and gas spent. It excludes forwarded gas, stack and memory contents. The direct
control and retry match the baseline path digest, gas used, ordered logs and return value for each intent.

[TraceBudget.lean](TraceBudget.lean) proves that the scan computes the necessary and sufficient limit
**for the fixed trace model**. It covers nested calls, returned gas, the storage rule and intrinsic gas.
Check it independently with Lean 4.35.0 using `lean -DwarningAsError=true TraceBudget.lean`.
It imports only Std. The theorem does not validate Geth's trace extraction, prove that bytecode always
follows the same path at lower gas, or close the [open account obligations](../../README.md#open-proof-obligations).
The measurements cover these local fixtures. They do not predict fees on a live rollup, certify the
cryptography, or establish that arbitrary signed actions will fit in 12M gas.
