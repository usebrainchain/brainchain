#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export GOWORK=off CGO_ENABLED=0
go mod download
go mod verify
export GOPROXY=off

go build -mod=readonly -o "$work/check" .
xz -dc ../../reports/gas-replay-fixture.json.xz > "$work/fixture.json"
"$work/check" -fixture "$work/fixture.json" > "$work/geth-replay.json"
cmp "$work/geth-replay.json" ../../reports/geth-replay.json
echo "Reproduced 207 baseline transactions."
go test -count=1 -mod=readonly -v .
