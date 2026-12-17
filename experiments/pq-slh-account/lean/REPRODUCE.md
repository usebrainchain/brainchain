# Reproduce the SLH account proofs

Run these commands from the directory containing `package.json` and `lean/`. The bootstrap
needs Bash, Git, tar, Python 3 and network access to the two public repositories below.

```sh
scratch=$(mktemp -d)
export BLANC="$scratch/blanc"
lean/bootstrap.sh "$BLANC"
lean/check.sh --lift-only
```

The bootstrap requires a new destination. It leaves the patches staged so the model can be
checked again without a local commit. The two printed Git tree IDs cover file contents,
paths and modes, independent of author or committer metadata.

| Source | Pin |
| --- | --- |
| [Blanc upstream](https://github.com/skbaek/blanc/tree/bdb298483ac6cf82e70732df378aa8b443f7ec1c) | `bdb298483ac6cf82e70732df378aa8b443f7ec1c` |
| [BrainChain patches 0001–0019](https://github.com/usebrainchain/brainchain-contract-proofs/tree/b19e99b1422ba319951c605a16652e1bd4b3360d/lean/patches) | `b19e99b1422ba319951c605a16652e1bd4b3360d` |
| Tree after the 19 public patches | `93aead88e4c8949a6adf547b19646ab2309ba9bb` |
| Tree after the [SLH lifter patch](patches/0001-lift-mcopy-transfer-and-code-end.patch) | `83206af4e6cd15591caadd5b0ac1bd6eb78918d6` |

Each check rejects a different staged tree or unstaged changes to tracked model files.
It exports the pinned tree to a fresh directory, checks the export and reverses the lifter
patch in a temporary Git index to recover the first tree ID. Untracked files, generated
modules and Blanc build artifacts from earlier runs stay out of the export. Only the listed
proof modules and newly generated certificates enter the build.

`--lift-only` checks the lengths and SHA-256 digests of the four embedded runtimes, regenerates
their lift certificates, assembles 93 modules and scans for forbidden tokens. It stops before
Lean checks any theorem. To tie the embedded bytes to a fresh Solidity build, use Node.js 24+
and the [package build instructions](../README.md#reproduce), including
`node lean/gen-code.mjs --check`.

## Full kernel check

Use Elan and Lake with the toolchain and dependency revisions pinned by Blanc. The first run
downloads Lean 4.35.0 if needed. The following cache request covers the Mathlib imports of
these sources and Jaune. It avoids fetching the entire Mathlib cache.

```sh
export LEAN_NUM_THREADS=2
(
  cd "$BLANC" || exit 1
  lake exe cache get \
    Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Data.Int.ModEq \
    Mathlib.Data.List.Chain Mathlib.Data.List.Lemmas Mathlib.Data.List.TakeDrop \
    Mathlib.Data.List.TakeWhile Mathlib.Data.Nat.Basic Mathlib.Data.Nat.Bitwise \
    Mathlib.Data.Nat.Find Mathlib.Data.Nat.Prime.Basic Mathlib.Data.UInt Mathlib.Data.Vector.Basic \
    Mathlib.Tactic.Clear_ Mathlib.Tactic.FinCases Mathlib.Tactic.Have Mathlib.Tactic.Linarith \
    Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Util.Notation3
)
lean/check.sh
```

Full runs reuse `$BLANC/.lake/packages` for dependencies only. Use a fresh bootstrap and
trusted dependency cache for an independent check. Blanc tree IDs do not authenticate
downloaded package artifacts or the Lean toolchain.

Look for a final `PASS` after the build, statement checks, axiom reports and kernel replay.
The [verifier bound](SlhGas/Run.lean) covers gas spent in a successful execution under
its fork and precompile assumptions. The [account consumption bounds](SlhCallee/Spent.lean) add
the account, callee and intrinsic costs of each successful action under the stated input bounds.
The [12M post sufficiency result](SlhCallee/Acct.lean)
also requires a successful execution, the specified deployment and calldata bounds, and
the `PostGasDown` and `CalleesDown` hypotheses. These checks do not establish signature
security or guarantee that arbitrary transactions succeed.
