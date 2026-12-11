# Offline operator formats

These are templates; replace angle-bracket fields from independently verified deployment and task records. The CLI accepts only BrainChain testnet chain ID `274630` and ML-DSA-65. Decimal quantities must be strings. Unknown fields, suites, actions and expired requests are rejected.

## Trusted account context

```json
{
  "version": "brainchain.account-context.v1",
  "suite": "ML-DSA-65",
  "chainId": "274630",
  "account": "<deployed account address>",
  "board": "<immutable TaskBoard address>",
  "token": "<immutable token address>",
  "ownerKeyHash": "<root expanded-key hash>",
  "delegation": {
    "id": "<authorized grant digest>",
    "keyHash": "<session expanded-key hash>"
  }
}
```

`delegation` is required for a post and optional for root actions. The account and session use the expanded-key `keyHash`; worker receipt expectations use the canonical `publicKeyHash`. A trusted context is operator-maintained data, not proof of deployed bytecode, current policy or key ownership.

## Action request

```json
{
  "version": "brainchain.account-intent.v1",
  "suite": "ML-DSA-65",
  "context": {
    "chainId": "274630",
    "account": "<deployed account address>",
    "board": "<immutable TaskBoard address>",
    "token": "<immutable token address>"
  },
  "action": "authorize",
  "parameters": {
    "grant": {
      "keyHash": "<session expanded-key hash>",
      "perPostCap": "100000000",
      "totalCap": "250000000",
      "validAfter": "<decimal Unix timestamp>",
      "validUntil": "<later decimal Unix timestamp>"
    },
    "nonce": "<current ownerNonce as a decimal string>",
    "expiry": "<decimal Unix timestamp>"
  }
}
```

For other actions, keep the same outer shape and replace `action` and `parameters`:

| Action | Exact parameter fields | Required signer |
| --- | --- | --- |
| `authorize` | `grant` as above, `nonce`, `expiry` | Root |
| `post` | `id`, `bounty`, `deadline`, `briefHash`, `briefURI`, `nonce`, `expiry` | Session bound to the trusted grant |
| `revoke` | `id`, `nonce`, `expiry` | Root |
| `withdraw` | `to`, `amount`, `nonce`, `expiry` | Root |

`id`, `keyHash` and `briefHash` are 32-byte `0x` hex strings. `to` is the withdrawal recipient. `briefURI` is a string limited by this tool to 4,096 UTF-8 bytes. `bounty`, `amount`, limits, nonces and timestamps use unsigned decimal strings. Root actions share `ownerNonce`; each grant has its own posting nonce. Choose current limits and deadlines from the board's live configuration. The example amounts assume a six-decimal token only for illustration.

The CLI review shows the full normalized request, expected signer key and digest. Supply that exact digest with `--reviewed-digest` when signing. Do not derive it automatically from an unreviewed request in the same pipeline as signing. Verification recomputes the digest, verifies the PQ signature and requires exact calldata, target, chain and zero native-token value. It does not check live chain state or submit the transaction.

## Worker receipt input

The signing input contains exactly `chainId`, `account`, `board`, `taskId`, `delegationId`, `requestHash`, `resultHash`, `resultURI` and `issuedAt`. Use the same numeric and hash representations as the receipt verifier. The signer adds version `brainchain.work-receipt.v1` and its canonical public-key hash. Keep the separately trusted receipt-context file required by the verifier; receipt contents alone cannot establish worker identity or task expectations.

## Limits before public use

The key/backup drill demonstrates restoring the same root. It does not rotate a root, recover a lost password or root, migrate an account, or revoke every grant for a key at once. The signing tools and custody format need independent review. The first public-testnet deployment and bounded-posting exercise passed on 6 December 2026; its report records tasks 559 and 560, receipt verification, grant revocation and withdrawal of unspent funds. This does not exercise hiring, grading, disputes or work payouts. Each new deployment still requires relayer funding, a current network check, transaction reconciliation and measured resource limits.
