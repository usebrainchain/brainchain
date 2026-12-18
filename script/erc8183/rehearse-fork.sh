#!/usr/bin/env bash
# Rehearses the deployment of BrainChain's ERC-8183 evaluator on a local fork of Base, from the owners' Safe to
# settled jobs, with fresh keys only. Nothing reaches Base: every transaction goes to an anvil fork on this machine,
# and the fork is stopped when the rehearsal ends, however it ends.
#
#   BASE_RPC_URL=<Base mainnet RPC> SAFE_OWNERS=<owner>,<owner> SAFE_SALT=<label> script/erc8183/rehearse-fork.sh
#
# 1. Creates the owners' Safe through Safe's factory, with the salt nonce keccak256(SAFE_SALT), as the owners will.
# 2. Runs script/DeployErc8183Base.s.sol with --broadcast from a fresh key, with a fresh key standing in for the brain.
# 3. Makes the Safe's calls the script prints, from the Safe itself (impersonated: the owners' keys never sign on a
#    fork), waits out the evaluator's delay and has a stranger accept the hook.
# 4. Runs jobs in USDC: a completion reversed on the client's appeal (refund and bond back), a completion confirmed
#    on appeal (bond to the provider), a completion with no appeal, and a budget over the cap (refused, then funded
#    at the cap and refunded at expiry). Every balance is checked after each.
#
# BASE_RPC_URL is never printed. PORT (default 8653) must be free.
set -euo pipefail
: "${BASE_RPC_URL:?set BASE_RPC_URL to a Base mainnet RPC}"
: "${SAFE_OWNERS:?set SAFE_OWNERS to the Safe owners, comma separated}"
: "${SAFE_SALT:?set SAFE_SALT to the label whose keccak256 is the Safe salt nonce}"
here=$(cd "$(dirname "$0")/../.." && pwd)
cd "$here"
PORT=${PORT:-8653}
RPC=http://127.0.0.1:$PORT

FACTORY=0x4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67   # SafeProxyFactory 1.4.1
SINGLETON=0x29fcB43b46531BcA003ddC8FCB67FFE91900C762 # SafeL2 1.4.1
FALLBACK=0xfd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99  # CompatibilityFallbackHandler 1.4.1
USDC=0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913
ORACLE=0x420000000000000000000000000000000000000F    # OP Stack GasPriceOracle
DECISION_LOG=0x53e0137e45C8bAc1018802aD36060cDda3B159F0
ZERO=0x0000000000000000000000000000000000000000
DECISION='(address,uint256,bytes32,bool,bool,uint16,uint256,address,uint256)'
BOND=1000000
BUDGET=10000000
CAP=25000000

fail() { echo "FAIL $*" >&2; exit 1; }
ok() { echo "ok    $*"; }

if lsof -nP -iTCP:"$PORT" -sTCP:LISTEN >/dev/null 2>&1; then fail "port $PORT is in use: set PORT"; fi
work=$(mktemp -d)
anvil --fork-url "$BASE_RPC_URL" --port "$PORT" --silent >"$work/anvil.log" 2>&1 &
ANVIL=$!
stop() {
  kill "$ANVIL" 2>/dev/null || true
  wait "$ANVIL" 2>/dev/null || true
  rm -rf "$work"
}
trap stop EXIT
for _ in $(seq 1 60); do cast chain-id --rpc-url "$RPC" >/dev/null 2>&1 && break; sleep 1; done
[ "$(cast chain-id --rpc-url "$RPC")" = 8453 ] || fail "the fork does not answer as Base (8453)"
echo "fork of Base at block $(cast block-number --rpc-url "$RPC"), anvil pid $ANVIL"

key() { cast wallet new --json | python3 -c 'import json,sys; print(json.load(sys.stdin)["data"][0]["private_key"])'; }
addr() { cast wallet address --private-key "$1"; }
call() { cast call --rpc-url "$RPC" "$@"; }
num() { awk '{print $1}'; }
balance() { call $USDC 'balanceOf(address)(uint256)' "$1" | num; }
now() { cast block latest -f timestamp --rpc-url "$RPC"; }
warp() { cast rpc evm_increaseTime "$1" --rpc-url "$RPC" >/dev/null && cast rpc evm_mine --rpc-url "$RPC" >/dev/null; }
eq() { [ "$1" = "$2" ] || fail "$3: expected $2, got $1"; }

# Sends a transaction and logs its gas and calldata size; a revert fails the rehearsal.
GAS_LOG="$work/gas"
send() {
  local from=$1 label=$2
  shift 2
  local out hash gas bytes
  out=$(cast send --rpc-url "$RPC" --json "$@" $from 2>&1) || fail "$label: $(echo "$out" | tail -1)"
  read -r hash gas < <(python3 -c 'import json,sys; r=json.loads(sys.argv[1]); print(r["transactionHash"], int(r["gasUsed"],16)) if r["status"]=="0x1" else sys.exit(1)' "$out") ||
    fail "$label reverted"
  bytes=$(($(cast tx "$hash" input --rpc-url "$RPC" | wc -c) / 2 - 1))
  printf '%s\t%s\t%s\n' "$label" "$gas" "$bytes" >>"$GAS_LOG"
}
as() { echo "--private-key $1"; }
# Expects a revert carrying the custom error `sig`.
refused() {
  local label=$1 sig=$2
  shift 2
  local out selector
  selector=$(cast sig "$sig")
  if out=$(cast send --rpc-url "$RPC" "$@" 2>&1); then fail "$label went through"; fi
  echo "$out" | grep -qiE "${selector#0x}|${sig%%(*}" || fail "$label reverted for another reason: $(echo "$out" | tail -1)"
  ok "$label is refused with $sig"
}

DEPLOYER_KEY=$(key); BRAIN_KEY=$(key); CLIENT_KEY=$(key); PROVIDER_KEY=$(key); STRANGER_KEY=$(key); OTHER_KEY=$(key)
BRAIN=$(addr "$BRAIN_KEY"); CLIENT=$(addr "$CLIENT_KEY"); PROVIDER=$(addr "$PROVIDER_KEY")
for k in "$DEPLOYER_KEY" "$CLIENT_KEY" "$PROVIDER_KEY" "$STRANGER_KEY"; do
  cast rpc anvil_setBalance "$(addr "$k")" 0xDE0B6B3A7640000 --rpc-url "$RPC" >/dev/null
done

# 1. The Safe, as the owners create it.
SALT_NONCE=$(cast to-dec "$(cast keccak "$SAFE_SALT")")
OWNERS="[$SAFE_OWNERS]"
THRESHOLD=${SAFE_THRESHOLD:-$(echo "$SAFE_OWNERS" | tr ',' '\n' | grep -c .)}
SETUP=$(cast calldata 'setup(address[],uint256,address,bytes,address,address,uint256,address)' "$OWNERS" "$THRESHOLD" $ZERO 0x $FALLBACK $ZERO 0 $ZERO)
CREATE=$(cast calldata 'createProxyWithNonce(address,bytes,uint256)' $SINGLETON "$SETUP" "$SALT_NONCE")
SAFE=$(call $FACTORY "$CREATE")
SAFE=$(cast to-check-sum-address "0x${SAFE: -40}")
[ "$(cast code "$SAFE" --rpc-url "$RPC")" = 0x ] || fail "a contract already exists at the Safe's address $SAFE"
send "$(as "$DEPLOYER_KEY")" "create the Safe" $FACTORY "$CREATE"
eq "$(call "$SAFE" 'getThreshold()(uint256)' | num)" "$THRESHOLD" "Safe threshold"
eq "$(call "$SAFE" 'VERSION()(string)')" '"1.4.1"' "Safe version"
ok "Safe $SAFE created: owners $(call "$SAFE" 'getOwners()(address[])'), threshold $THRESHOLD"

# 2. The deployment, broadcast to the fork.
deploy_log="$work/deploy.log"
SAFE=$SAFE BRAIN=$BRAIN DEPLOY_ERC8183=true FOUNDRY_BROADCAST="$work/broadcast" \
  forge script script/DeployErc8183Base.s.sol --rpc-url "$RPC" --private-key "$DEPLOYER_KEY" --broadcast --slow \
  >"$deploy_log" 2>&1 || { grep -v "private" "$deploy_log" | tail -15 >&2; fail "the deployment"; }
pick() { awk -v k="erc8183 $1" 'index($0, k) { print $NF; exit }' "$deploy_log"; }
IMPLEMENTATION=$(pick implementation); JOBS=$(pick jobs); EVALUATOR=$(pick evaluator); HOOK=$(pick hook)
for c in "$IMPLEMENTATION" "$JOBS" "$EVALUATOR" "$HOOK"; do
  [ "$(cast code "$c" --rpc-url "$RPC" | wc -c)" -gt 4 ] || fail "no code at $c"
done
python3 - "$work/broadcast/DeployErc8183Base.s.sol/8453/run-latest.json" >>"$GAS_LOG" <<'PY'
import json, sys
run = json.load(open(sys.argv[1]))
names = ["deploy the job contract implementation", "deploy the job contract proxy", "deploy the evaluator", "deploy the hook"]
receipts = run["receipts"]
if len(receipts) != 4 or any(r["status"] != "0x1" for r in receipts):
    sys.exit("the deployment did not send four successful transactions")
for name, tx, r in zip(names, run["transactions"], receipts):
    print(f"{name}\t{int(r['gasUsed'], 16)}\t{len(tx['transaction']['input']) // 2 - 1}")
PY
ok "deployed: job contract $JOBS (implementation $IMPLEMENTATION), evaluator $EVALUATOR, hook $HOOK"
SAFE=$SAFE BRAIN=$BRAIN forge script script/DeployErc8183Base.s.sol --sig "status()" --rpc-url "$RPC" >"$work/status.log" 2>&1 ||
  fail "status() after the deployment"
grep -q "ready for a first job false" "$work/status.log" || fail "the deployment is ready before the Safe's calls"

# 3. The Safe's calls, as the script printed them, from the Safe.
cast rpc anvil_impersonateAccount "$SAFE" --rpc-url "$RPC" >/dev/null
cast rpc anvil_setBalance "$SAFE" 0xDE0B6B3A7640000 --rpc-url "$RPC" >/dev/null
n=0
while read -r _ to data; do
  n=$((n + 1))
  send "--from $SAFE --unlocked" "safe call $n" "$to" "$data"
done < <(grep '^ *safe-call ' "$deploy_log")
eq "$n" 5 "number of Safe calls"
cast rpc anvil_stopImpersonatingAccount "$SAFE" --rpc-url "$RPC" >/dev/null
ok "the Safe's five calls went through"
refused "acceptHook before the delay" 'TooEarly()' $(as "$STRANGER_KEY") "$EVALUATOR" 'acceptHook(address)' "$HOOK"
warp 86400
send "$(as "$STRANGER_KEY")" "acceptHook" "$EVALUATOR" 'acceptHook(address)' "$HOOK"
SAFE=$SAFE BRAIN=$BRAIN forge script script/DeployErc8183Base.s.sol --sig "status()" --rpc-url "$RPC" >"$work/status.log" 2>&1 ||
  fail "status() after the Safe's calls"
grep -q "ready for a first job true" "$work/status.log" || fail "the deployment is not ready after the delay"
ok "a stranger accepted the hook after one day; status() reads ready"

# 4. Jobs, paid in USDC on the fork.
for who in "$CLIENT" "$PROVIDER"; do
  cast rpc anvil_dealERC20 "$who" $USDC 0x5F5E100 --rpc-url "$RPC" >/dev/null # 100 USDC
  eq "$(balance "$who")" 100000000 "USDC dealt to $who"
done
send "$(as "$CLIENT_KEY")" "client approves the job contract" $USDC 'approve(address,uint256)' "$JOBS" 1000000000
send "$(as "$CLIENT_KEY")" "client approves the hook" $USDC 'approve(address,uint256)' "$HOOK" 1000000000
send "$(as "$PROVIDER_KEY")" "provider approves the hook" $USDC 'approve(address,uint256)' "$HOOK" 1000000000
PINNED=$(cast abi-encode 'f(uint256,uint32,uint32)' $BOND 86400 172800)
DELIVERABLE=$(cast keccak "the provider's result")
next_decision=900001

open_job() { # budget label: creates a job, sets its budget, and prints its id
  local expires=$(($(now) + 4 * 86400))
  send "$(as "$CLIENT_KEY")" "createJob ($2)" "$JOBS" 'createJob(address,address,uint48,string,address,uint256)' \
    "$PROVIDER" "$EVALUATOR" "$expires" "$2" "$HOOK" 0
  local id
  id=$(call "$JOBS" 'jobCounter()(uint256)' | num)
  send "$(as "$PROVIDER_KEY")" "setBudget ($2)" "$JOBS" 'setBudget(uint256,address,uint256,bytes)' "$id" $USDC "$1" 0x
  echo "$id"
}
fund_and_submit() { # id budget label
  send "$(as "$CLIENT_KEY")" "fund ($3)" "$JOBS" 'fund(uint256,address,uint256,bytes)' "$1" $USDC "$2" "$PINNED"
  send "$(as "$PROVIDER_KEY")" "submit ($3)" "$JOBS" 'submit(uint256,bytes32,bytes)' "$1" "$DELIVERABLE" 0x
}
decision() { # id appeal accept confidence
  echo "($JOBS,$1,$DELIVERABLE,$2,$3,$4,274663,$DECISION_LOG,$next_decision)"
}
signed() { # key decision
  cast wallet sign --no-hash --private-key "$1" "$(call "$EVALUATOR" "hashDecision($DECISION)(bytes32)" "$2")"
}
decide() { # id appeal accept confidence label
  local d
  d=$(decision "$1" "$2" "$3" "$4")
  send "$(as "$STRANGER_KEY")" "decide ($5)" "$EVALUATOR" "decide($DECISION,bytes)" "$d" "$(signed "$BRAIN_KEY" "$d")"
  next_decision=$((next_decision + 1))
}
status_of() { call "$JOBS" 'getJob(uint256)((address,uint8,address,uint48,address,uint48,uint256,address,address,uint256,string,uint256,address))' "$1" |
  python3 -c 'import sys; print(sys.stdin.read().strip("()\n").split(", ")[1])'; }
client0=$(balance "$CLIENT"); provider0=$(balance "$PROVIDER")

A=$(open_job $BUDGET "job A: completion reversed on appeal")
fund_and_submit "$A" $BUDGET "job A"
d=$(decision "$A" false true 9000)
refused "a decision signed by another key" 'NotBrain()' $(as "$STRANGER_KEY") "$EVALUATOR" "decide($DECISION,bytes)" "$d" "$(signed "$OTHER_KEY" "$d")"
decide "$A" false true 9000 "job A: first decision, complete at 90%"
send "$(as "$CLIENT_KEY")" "appeal (job A, client posts the 1 USDC bond)" "$HOOK" 'appeal(uint256)' "$A"
eq "$(balance "$HOOK")" $BOND "hook holds the bond"
decide "$A" true false 9000 "job A: ruling, reject at 90%"
eq "$(status_of "$A")" 4 "job A status (Rejected)"
eq "$(balance "$CLIENT")" "$client0" "client after job A"
eq "$(balance "$PROVIDER")" "$provider0" "provider after job A"
eq "$(balance "$HOOK")" 0 "hook after job A"
ok "job A: client appealed a completion, the ruling rejected, the client got its 10 USDC and its bond back"

B=$(open_job $BUDGET "job B: completion confirmed on appeal")
fund_and_submit "$B" $BUDGET "job B"
decide "$B" false true 9000 "job B: first decision, complete at 90%"
send "$(as "$CLIENT_KEY")" "appeal (job B)" "$HOOK" 'appeal(uint256)' "$B"
decide "$B" true true 9000 "job B: ruling, complete at 90%"
eq "$(status_of "$B")" 3 "job B status (Completed)"
eq "$(balance "$PROVIDER")" $((provider0 + BUDGET + BOND)) "provider after job B"
eq "$(balance "$CLIENT")" $((client0 - BUDGET - BOND)) "client after job B"
ok "job B: the ruling confirmed the completion, the provider got 10 USDC and the client's bond"

C=$(open_job $BUDGET "job C: completion with no appeal")
fund_and_submit "$C" $BUDGET "job C"
decide "$C" false true 9000 "job C: first decision, complete at 90%"
refused "finalize inside the window" 'WindowOpen()' $(as "$STRANGER_KEY") "$EVALUATOR" 'finalize(address,uint256)' "$JOBS" "$C"
warp $((86400 + 1))
send "$(as "$STRANGER_KEY")" "finalize (job C)" "$EVALUATOR" 'finalize(address,uint256)' "$JOBS" "$C"
eq "$(status_of "$C")" 3 "job C status (Completed)"
eq "$(balance "$PROVIDER")" $((provider0 + 2 * BUDGET + BOND)) "provider after job C"
ok "job C: unappealed, finalized after the 24-hour window, the provider got 10 USDC"

D=$(open_job $((CAP + 1)) "job D: over the cap")
refused "funding 25.000001 USDC" 'OverCap()' $(as "$CLIENT_KEY") "$JOBS" 'fund(uint256,address,uint256,bytes)' "$D" $USDC $((CAP + 1)) "$PINNED"
send "$(as "$PROVIDER_KEY")" "setBudget (job D at the cap)" "$JOBS" 'setBudget(uint256,address,uint256,bytes)' "$D" $USDC $CAP 0x
send "$(as "$CLIENT_KEY")" "fund (job D at 25 USDC)" "$JOBS" 'fund(uint256,address,uint256,bytes)' "$D" $USDC $CAP "$PINNED"
eq "$(balance "$JOBS")" $CAP "job contract holds job D"
warp $((4 * 86400))
send "$(as "$STRANGER_KEY")" "claimRefund (job D, expired unsubmitted)" "$JOBS" 'claimRefund(uint256)' "$D"
eq "$(status_of "$D")" 5 "job D status (Expired)"
ok "job D: 25.000001 USDC refused, 25 USDC funded, refunded at expiry"

eq "$(balance "$JOBS")" 0 "job contract at the end"
eq "$(balance "$HOOK")" 0 "hook at the end"
eq "$(balance "$CLIENT")" $((client0 - 2 * BUDGET - BOND)) "client at the end"
eq "$(balance "$PROVIDER")" $((provider0 + 2 * BUDGET + BOND)) "provider at the end"
ok "every balance is where the decisions put it; the job contract and hook hold nothing"

price=$(cast gas-price --rpc-url "$BASE_RPC_URL")
echo
echo "gas used on the fork, priced at Base's gas price now ($price wei) plus the L1 data fee bound for its calldata:"
while IFS=$'\t' read -r label gas bytes; do
  l1=$(cast call $ORACLE 'getL1FeeUpperBound(uint256)(uint256)' $((bytes + 100)) --rpc-url "$BASE_RPC_URL" | num)
  printf '  %-58s %8s gas %6s bytes  %s ETH\n' "$label" "$gas" "$bytes" "$(cast from-wei $((gas * price + l1)))"
done <"$GAS_LOG"
echo
echo "rehearsal passed"
