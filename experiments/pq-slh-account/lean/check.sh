#!/usr/bin/env bash
# Machine-checks the SLH-DSA verifier theorems on the verifier's compiled bytes: the step cap
# (SlhCap), the call count (SlhCount) and the gas charges (SlhGas) over the lifted certificate
# (SlhLift); and the account theorems (SlhAcct) on the account's bytes as the bound run deployed
# them, over their lifted certificate (SlhAcctLift); and the callee theorems (SlhCallee) on the token's and the
# TaskBoard's bytes as the bound run deployed them, over their lifted certificates (SlhTokLift, SlhBrdLift).
#
# Prepare the public Blanc sources with lean/bootstrap.sh. See REPRODUCE.md for the full check.
# --lift-only checks the four byte strings, lifts and trust-surface scan without invoking Lean.
#
#   BLANC=/path/to/prepared/blanc lean/check.sh
#
# The bytes in SlhCap/, SlhAcct/, SlhTok/ and SlhBrd/Code.lean are checked here against the SHA-256 they
# declare; run `node lean/gen-code.mjs --check` on a machine with the Solidity build to tie them to
# the build (and the verifier's to the account's pinned Keccak-256).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
source "$HERE/model.sh"
BLANC=${BLANC:?set BLANC to the prepared Blanc checkout}
if [[ $# -gt 1 || ( $# == 1 && ${1:-} != --lift-only ) ]]; then
  echo "usage: lean/check.sh [--lift-only]" >&2
  exit 2
fi
SHA256=ee66b01aac065e2b5d82d7846c41c6bdb7ea2ceaaab2af985e612b49e36562b4
ACCT_SHA256=8b0fdbaaedfd7b7d4aa4eaa39efdf910d1a0e8cf5e6efaffa1423bfa560cbc94
TOK_SHA256=cdd23ddd9e894a6d7b7cacf029e0422c6ebff58e585e0cae7a4273a188c8da77
BRD_SHA256=ddc3e2b8365517da7cd32ce79d49f89640ef4539bd70801f431cbeec1b2fba2d
LIFT=(Cert CheckTries CheckPart0 CheckPart1 CheckPart2 CheckPart3 Check)
COUNT=(Count Walk Setup Tactic Facts Chain Helpers Xmss Fors Layers Top Lengths Bound)
GAS=(RunX Cost Sha Kit Mem Chain Sha512 Xmss Msg Layers Triple Fors Run)
ACCT=(Frame Cost RunQ Kit Call Verify PostKit Post PostTail Prefix PostFit RevokeAll Revoke Authorize Withdraw)
CALLEE=(RunE Fine Kit Call Ledger More LKit Bits Tok Keep BrdFn BrdCall BrdTf BrdTail BrdMid BrdHead Acct Spent)
MODULES=(Blanc.Lift.BrainChain.SlhCap.Code Blanc.Lift.BrainChain.SlhCap.Arith Blanc.Lift.BrainChain.SlhCap.Cap)
for m in "${LIFT[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhLift.$m"); done
for m in "${COUNT[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhCount.$m"); done
for m in "${GAS[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhGas.$m"); done
MODULES+=(Blanc.Lift.BrainChain.SlhAcct.Code)
for m in "${LIFT[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhAcctLift.$m"); done
for m in "${ACCT[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhAcct.$m"); done
MODULES+=(Blanc.Lift.BrainChain.SlhTok.Code Blanc.Lift.BrainChain.SlhBrd.Code)
for m in "${LIFT[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhTokLift.$m"); done
for m in "${LIFT[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhBrdLift.$m"); done
for m in "${CALLEE[@]}"; do MODULES+=("Blanc.Lift.BrainChain.SlhCallee.$m"); done
export PATH="$HOME/.elan/bin:$PATH"
START=$SECONDS
fail() { echo "FAIL: $*" >&2; exit 1; }
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

bytes_of() { # <Code.lean> <hex out>: the bytes a generated Code.lean holds, and their SHA-256
  python3 -I - "$1" "$2" <<'EOF2'
import hashlib, re, sys
text = open(sys.argv[1]).read()
body = text[text.index("def codeChunk0"):text.index("def code :")]
data = bytes(int(h, 16) for h in re.findall(r"0x([0-9a-f]{2})\b", body))
open(sys.argv[2], "w").write(data.hex())
print(len(data), hashlib.sha256(data).hexdigest())
EOF2
}
echo "== bytes in SlhCap, SlhAcct, SlhTok and SlhBrd/Code.lean"
got=$(bytes_of "$HERE/SlhCap/Code.lean" "$TMP/runtime.hex")
[[ $got == "19911 $SHA256" ]] || fail "SlhCap/Code.lean holds $got, expected 19911 $SHA256"
echo "verifier: 19911 bytes, sha256 $SHA256"
got=$(bytes_of "$HERE/SlhAcct/Code.lean" "$TMP/account.hex")
[[ $got == "8974 $ACCT_SHA256" ]] || fail "SlhAcct/Code.lean holds $got, expected 8974 $ACCT_SHA256"
echo "account: 8974 bytes, sha256 $ACCT_SHA256"
got=$(bytes_of "$HERE/SlhTok/Code.lean" "$TMP/token.hex")
[[ $got == "1644 $TOK_SHA256" ]] || fail "SlhTok/Code.lean holds $got, expected 1644 $TOK_SHA256"
echo "token: 1644 bytes, sha256 $TOK_SHA256"
got=$(bytes_of "$HERE/SlhBrd/Code.lean" "$TMP/board.hex")
[[ $got == "17597 $BRD_SHA256" ]] || fail "SlhBrd/Code.lean holds $got, expected 17597 $BRD_SHA256"
echo "board: 17597 bytes, sha256 $BRD_SHA256"

echo "== pinned Blanc model and lifter"
export GIT_NO_REPLACE_OBJECTS=1
[[ $(git -C "$BLANC" write-tree) == "$SLH_TREE" ]] || fail "unexpected model tree, see lean/REPRODUCE.md"
git -C "$BLANC" diff --quiet -- || fail "unstaged changes in the Blanc checkout"
# Only the pinned Git objects enter the build. Old generated sources and local .olean files stay out.
mkdir "$TMP/blanc"
git -C "$BLANC" archive "$SLH_TREE" | tar -xf - -C "$TMP/blanc"
(
  export GIT_INDEX_FILE="$TMP/model.index"
  git -C "$BLANC" read-tree "$SLH_TREE"
  git -C "$BLANC" --work-tree="$TMP/blanc" diff --quiet -- || fail "exported model differs from its pin"
  git -C "$BLANC" apply --cached --reverse "$HERE/patches/0001-lift-mcopy-transfer-and-code-end.patch"
  [[ $(git -C "$BLANC" write-tree) == "$PROOFS_TREE" ]] || fail "the lifter patch no longer matches the model"
)
if [[ ${1:-} != --lift-only && -d "$BLANC/.lake/packages" ]]; then
  mkdir "$TMP/blanc/.lake"
  ln -s "$(cd "$BLANC/.lake/packages" && pwd)" "$TMP/blanc/.lake/packages"
fi
BLANC="$TMP/blanc"
echo "verified $SLH_TREE"

echo "== lift the bytes (SlhLift, SlhAcctLift, SlhTokLift, SlhBrdLift)"
mkdir -p "$TMP/SlhLift" "$TMP/SlhAcctLift" "$TMP/SlhTokLift" "$TMP/SlhBrdLift"
(cd "$BLANC" && python3 -B scripts/lift/lift.py --blanc-root . --hex "$TMP/runtime.hex" --sha256 "$SHA256" \
  --namespace Blanc.Lift.BrainChain.SlhLift --code-import Blanc.Lift.BrainChain.SlhCap.Code \
  --code-ref Blanc.Lift.BrainChain.SlhCap.code --cert-out "$TMP/SlhLift/Cert.lean" \
  --check-out "$TMP/SlhLift/Check.lean" --jumps-out "$TMP/SlhLift/Jumps.lean" --check-literal-tries \
  --check-split-nodes 1600 --check-ranges 600 --check-parts 4 --fold --code-end 0x43a2 --max-run 120 |
  grep '^Counts:') || fail "lifter"
(cd "$BLANC" && python3 -B scripts/lift/lift.py --blanc-root . --hex "$TMP/account.hex" --sha256 "$ACCT_SHA256" \
  --namespace Blanc.Lift.BrainChain.SlhAcctLift --code-import Blanc.Lift.BrainChain.SlhAcct.Code \
  --code-ref Blanc.Lift.BrainChain.SlhAcct.code --cert-out "$TMP/SlhAcctLift/Cert.lean" \
  --check-out "$TMP/SlhAcctLift/Check.lean" --jumps-out "$TMP/SlhAcctLift/Jumps.lean" --check-literal-tries \
  --check-split-nodes 1600 --check-ranges 600 --check-parts 4 --fold --max-run 120 |
  grep '^Counts:') || fail "lifter (account)"
for c in Tok:token:TOK Brd:board:BRD; do
  IFS=: read -r n f v <<<"$c"
  sha=${v}_SHA256
  (cd "$BLANC" && python3 -B scripts/lift/lift.py --blanc-root . --hex "$TMP/$f.hex" --sha256 "${!sha}" \
    --namespace "Blanc.Lift.BrainChain.Slh${n}Lift" --code-import "Blanc.Lift.BrainChain.Slh$n.Code" \
    --code-ref "Blanc.Lift.BrainChain.Slh$n.code" --cert-out "$TMP/Slh${n}Lift/Cert.lean" \
    --check-out "$TMP/Slh${n}Lift/Check.lean" --jumps-out "$TMP/Slh${n}Lift/Jumps.lean" --check-literal-tries \
    --check-split-nodes 1600 --check-ranges 600 --check-parts 4 --fold --max-run 120 |
    grep '^Counts:') || fail "lifter ($f)"
done
inputs=("$HERE/Claims.lean" "$HERE/Axioms.lean")
for m in "${MODULES[@]}"; do
  d=${m#Blanc.Lift.BrainChain.}
  d=${d%.*}
  src=$HERE
  [[ $d == *Lift ]] && src=$TMP
  file="$src/$d/${m##*.}.lean"
  [[ -s $file && ! -L $file ]] || fail "missing or linked module $m"
  dest="$BLANC/Blanc/Lift/BrainChain/$d"
  mkdir -p "$dest"
  cp "$file" "$dest/"
  inputs+=("$dest/${m##*.}.lean")
done
echo "${#MODULES[@]} modules prepared"

echo "== trust surface: no sorry, admit, native_decide, implemented_by, extern, axiom, opaque or unsafe"
hits=$(grep -n -w -E 'sorry|admit|native_decide|implemented_by|extern|axiom|opaque|unsafe' \
  "${inputs[@]}" || [[ $? == 1 ]])
[[ -z $hits ]] || fail "forbidden tokens:"$'\n'"$hits"
echo "clean"

if [[ ${1:-} == --lift-only ]]; then
  echo "Four lifts generated. Lean elaboration and kernel replay were not run."
  exit 0
fi

echo "== build"
(cd "$BLANC" && lake build "${MODULES[@]}") > "$TMP/build.log" 2>&1 || {
  tail -40 "$TMP/build.log" >&2
  fail "lake build"
}
tail -1 "$TMP/build.log"

echo "== pinned statements (Claims.lean)"
(cd "$BLANC" && lake env lean -DwarningAsError=true "$HERE/Claims.lean") || fail "a pinned statement no longer matches"
echo "$(grep -c -E '^-- Slh(Cap|Count|Gas|Acct|Callee):' "$HERE/Claims.lean") statement groups match"

echo "== axioms"
axioms=$(cd "$BLANC" && lake env lean -DwarningAsError=true "$HERE/Axioms.lean") || fail "Axioms.lean"
printf '%s\n' "$axioms"
expected=$(grep -c '^#print axioms' "$HERE/Axioms.lean")
flat=$(tr '\n' ' ' <<<"$axioms")
reported=$(grep -o "depends on axioms: \[[^]]*\]\|does not depend on any axioms" <<<"$flat" | wc -l | tr -d ' ')
[[ $reported == "$expected" ]] || fail "expected $expected axiom reports, read $reported"
extra=$(grep -o 'depends on axioms: \[[^]]*\]' <<<"$flat" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' |
  grep -v -x -E 'propext|Classical\.choice|Quot\.sound' | sort -u || true)
[[ -z $extra ]] || fail "axioms beyond propext, Classical.choice and Quot.sound: $extra"
echo "$expected theorems, none beyond propext, Classical.choice and Quot.sound"

echo "== kernel replay (leanchecker)"
for m in "${MODULES[@]}"; do
  (cd "$BLANC" && lake env leanchecker "$m" > /dev/null 2>&1) || fail "leanchecker $m"
  echo "ok   $m"
done

echo "PASS in $(( (SECONDS - START) / 60 )) min $(( (SECONDS - START) % 60 )) s"
