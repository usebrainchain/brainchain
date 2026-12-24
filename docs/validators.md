# Validators

Every BrainChain block is posted to Robinhood Chain in batches, and validators assert the resulting state on the rollup contract there. Withdrawals wait on those assertions: one is confirmed after about seven days without a rival. This page shows how to check who validates BrainChain and what they have done, with no key and no stake.

## Check the validators

With Node.js 22 or later, from a clone of this repository:

```sh
node tools/validators.mjs
```

It reads the rollup contract on Robinhood Chain and prints:

- who may validate, and what each has staked;
- how many assertions each address posted and confirmed in the last 30 days, and on how many of the days that had any;
- any rival assertions, which mean two validators disagreed about the state.

Reading 30 days through the public RPC takes about a minute. `--days 7` is quicker, `--rpc` names another RPC and `--network testnet` reads the testnet.

The exit code is 0 when nothing is wrong, 1 on a finding and 2 when something could not be read. Each finding is a line that starts with `FAIL`.

## Compare with your own node

The contract shows what validators claimed. To check the claims, run [a watchtower](https://usebrainchain.com/docs/run-a-watchtower), which computes every block itself, and pass its address:

```sh
node tools/validators.mjs --node http://localhost:10000
```

Each assertion names a block hash and a send root, the commitment to withdrawals. Your node must hold that block with that send root. BrainChain's public RPC works here too, but then you are comparing BrainChain with itself.

## Check one validator

```sh
node tools/validators.mjs --validator 0xDb17025a3C237d57ad5cC9A96cdA4B628e7A4b65
```

This also fails if the address is not on the allowlist, or if it posted or confirmed nothing on a day that had assertions.

BrainChain has one validator today, the address above, and BrainChain runs it. The rollup's owner can add others to the allowlist.

## What a validator leaves on chain

A Nitro validator's strategy decides what this check can see. This is how Nitro v3.11.5 behaves:

| `node.staker.strategy` | While it agrees with the assertions | When it disagrees |
| --- | --- | --- |
| `Watchtower` | Nothing on chain | Logs it |
| `Defensive` | Nothing on chain | Posts a rival assertion with its stake |
| `ResolveNodes` | Confirms assertions once their waiting period ends | Posts a rival assertion and opens a challenge |
| `MakeNodes` | Posts new assertions and confirms old ones | Posts a rival assertion and opens a challenge |

A `Defensive` validator that never disagrees looks the same on chain as one that is switched off. Only `ResolveNodes` and `MakeNodes` leave a record of regular checking.

A Nitro validator confirms only assertions that match the state its own node computed. The contract cannot tell whether an address runs unmodified Nitro, so a confirmation shows that the address acted, and `--node` shows whether the state was right.
