#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C GIT_NO_REPLACE_OBJECTS=1
HERE=$(cd "$(dirname "$0")" && pwd)
source "$HERE/model.sh"
if [[ $# != 1 ]]; then
  echo "usage: lean/bootstrap.sh NEW_BLANC_DIRECTORY" >&2
  exit 2
fi

mkdir -- "$1"
BLANC=$(cd "$1" && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

checkout() {
  local dir=$1 repo=$2 rev=$3
  git init -q "$dir"
  git -C "$dir" fetch -q --depth=1 "https://github.com/$repo.git" "$rev"
  git -C "$dir" checkout -q --detach FETCH_HEAD
  [[ $(git -C "$dir" rev-parse HEAD) == "$rev" ]] || { echo "unexpected revision for $repo" >&2; exit 1; }
}

check_tree() {
  local tree
  tree=$(git -C "$BLANC" write-tree)
  [[ $tree == "$1" ]] || { echo "unexpected source tree $tree, expected $1" >&2; exit 1; }
  echo "verified $tree"
}

checkout "$BLANC" skbaek/blanc "$BLANC_BASE"
checkout "$TMP/proofs" usebrainchain/brainchain-contract-proofs "$PROOFS_REV"
patches=("$TMP"/proofs/lean/patches/*.patch)
[[ ${#patches[@]} == 19 ]] || { echo 'expected nineteen model patches' >&2; exit 1; }
git -C "$BLANC" apply --index --whitespace=nowarn "${patches[@]}"
check_tree "$PROOFS_TREE"
git -C "$BLANC" apply --index "$HERE/patches/0001-lift-mcopy-transfer-and-code-end.patch"
check_tree "$SLH_TREE"
