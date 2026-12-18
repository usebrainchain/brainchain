#!/usr/bin/env bash
# Builds the reference ERC-8183 job contract from its own repository and checks it against
# test/fixtures/erc8183-reference-142e669.json, the bytecode DeployErc8183Base.s.sol deploys.
#   build-reference.sh           build in a temporary directory and compare
#   build-reference.sh --write   build and rewrite the fixture (only when moving to another commit)
# The reference is built as its repository builds it: solc 0.8.28, EVM cancun, optimizer at 200 runs,
# OpenZeppelin contracts and contracts-upgradeable at the commits its submodules pin.
set -euo pipefail
REPO=https://github.com/erc-8183/base-contracts.git
COMMIT=142e669c1fd318486a4628395b629f033654dd06
SHORT=142e669
here=$(cd "$(dirname "$0")/../.." && pwd)
FIXTURE="$here/test/fixtures/erc8183-reference-$SHORT.json"
case "${1:-}" in "" | --write) ;; *) echo "usage: build-reference.sh [--write]" >&2; exit 2 ;; esac

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone -q "$REPO" "$work/base-contracts"
cd "$work/base-contracts"
git checkout -q "$COMMIT"
[ "$(git rev-parse HEAD)" = "$COMMIT" ] || { echo "the reference is not at $COMMIT" >&2; exit 1; }
git submodule update -q --init
forge build -q --skip test --skip script
python3 -I - "$work/base-contracts" "$FIXTURE" "${1:-}" <<'PY'
import json, subprocess, sys
root, fixture, mode = sys.argv[1], sys.argv[2], sys.argv[3]
art = json.load(open(f"{root}/out/ERC8183.sol/ERC8183.json"))
meta = art["metadata"]
creation = art["bytecode"]["object"]
commit = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
subs = subprocess.check_output(["git", "-C", root, "submodule", "status"], text=True).split("\n")
built = {
    "source": "github.com/erc-8183/base-contracts at " + commit + ", contracts/ERC8183.sol, built with the repository's own foundry.toml",
    "compiler": meta["compiler"]["version"],
    "evmVersion": meta["settings"]["evmVersion"],
    "optimizerRuns": meta["settings"]["optimizer"]["runs"],
    "libraries": sorted(" ".join(s.split()[:2]) for s in subs if s.strip()),
    "ERC8183": {"creationCode": creation},
}
if mode == "--write":
    json.dump(built, open(fixture, "w"), indent=1)
    open(fixture, "a").write("\n")
    print("wrote", fixture.rsplit("/", 1)[-1])
    sys.exit(0)
held = json.load(open(fixture))
for key in ("compiler", "evmVersion", "optimizerRuns", "libraries"):
    if held[key] != built[key]:
        sys.exit(f"{key} differs: the fixture says {held[key]}, the build {built[key]}")
if held["ERC8183"]["creationCode"] != creation:
    sys.exit("the creation code differs from the fixture")
print(f"ok: the reference at {commit[:7]} builds to the fixture's creation code ({len(creation) // 2 - 1} bytes)")
PY
