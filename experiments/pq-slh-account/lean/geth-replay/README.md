# Cross-check the SLH gas sweep with Geth

This is a local replay of 207 signed transactions. Each of the 69 intents runs with a 15M gas limit, a 12M
limit and the corresponding account budget. All 65 first posts branch from the same authorized state, one
per URI length from 0 to 64 bytes. The other four intents authorize the session, withdraw funds, revoke it
and advance the epoch. The checker uses Geth's Cancun transaction processor on chain ID 31337.

## Reproduce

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
