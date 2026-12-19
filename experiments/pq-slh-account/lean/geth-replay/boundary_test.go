package main

import (
	"bytes"
	"embed"
	"encoding/json"
	"errors"
	"flag"
	"math/big"
	"os"
	"os/exec"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/tracing"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/params"
	"github.com/holiman/uint256"
)

//go:embed boundary_test.go trace_test.go compare_test.go TraceBudget.lean
var boundarySources embed.FS

var saveBoundary = flag.String("boundary-out", "", "write a fresh report instead of comparing the retained one")

type boundary struct {
	Relayer          common.Address `json:"relayer"`
	PassRoot         common.Hash    `json:"passStateRoot"`
	FailRoot         common.Hash    `json:"failStateRoot"`
	DuplicateRoot    common.Hash    `json:"duplicateStateRoot"`
	Method           string         `json:"method"`
	URIBytes         *int           `json:"uriBytes,omitempty"`
	Digest           common.Hash    `json:"digest"`
	Limit            uint64         `json:"limit"`
	Binding          string         `json:"binding"`
	Intrinsic        uint64         `json:"intrinsic"`
	BeforeRefund     uint64         `json:"beforeRefund"`
	GasUsed          uint64         `json:"gasUsed"`
	TraceSHA256      string         `json:"traceSha256"`
	PassHash         common.Hash    `json:"passHash"`
	FailHash         common.Hash    `json:"failHash"`
	FailGasUsed      uint64         `json:"failGasUsed"`
	Fault            fault          `json:"fault"`
	RetryRoot        common.Hash    `json:"retryStateRoot"`
	RetryHash        common.Hash    `json:"retryHash"`
	DuplicateHash    common.Hash    `json:"duplicateHash"`
	DuplicateGasUsed uint64         `json:"duplicateGasUsed"`
	DuplicateError   string         `json:"duplicateError"`
}

const gasCap = 12_000_000

func apply(t *testing.T, st *state.StateDB, f fixture, tx *types.Transaction, offset uint64, hooks *tracing.Hooks) *types.Receipt {
	t.Helper()
	b := f.Block
	h := &types.Header{
		Number: new(big.Int).SetUint64(uint64(b.Number) + offset), Time: uint64(b.Timestamp) + offset,
		GasLimit: uint64(b.GasLimit), Coinbase: b.Miner, MixDigest: b.MixHash,
		Difficulty: new(big.Int), BaseFee: new(big.Int).SetUint64(uint64(b.BaseFeePerGas)),
	}
	cfg := *params.AllDevChainProtocolChanges
	cfg.ChainID = big.NewInt(31337)
	cfg.PragueTime, cfg.OsakaTime = nil, nil
	ctx := core.NewEVMBlockContext(h, nil, &h.Coinbase)
	ctx.GetHash = func(uint64) common.Hash { t.Fatal("unexpected block history read"); return common.Hash{} }
	evm := vm.NewEVM(ctx, st, &cfg, vm.Config{Tracer: hooks})
	st.SetTxContext(tx.Hash(), 0)
	var used uint64
	r, err := core.ApplyTransaction(evm, new(core.GasPool).AddGas(h.GasLimit), st, h, tx, &used)
	if err != nil {
		t.Fatal(err)
	}
	if r.TxHash != tx.Hash() || r.GasUsed != used || used > tx.Gas() {
		t.Fatal("unexpected receipt")
	}
	return r
}

func rootOf(t *testing.T, st *state.StateDB) common.Hash {
	t.Helper()
	root := st.IntermediateRoot(true)
	if err := st.Error(); err != nil {
		t.Fatal(err)
	}
	return root
}

type fault struct {
	Depth  int     `json:"depth"`
	PC     uint64  `json:"pc"`
	Op     string  `json:"op"`
	Gas    uint64  `json:"gas"`
	Escrow *uint64 `json:"escrowBeforeRollback,omitempty"`
}

func charge(st *state.StateDB, sender common.Address, gasPrice *big.Int, used uint64) {
	fee := new(big.Int).Mul(gasPrice, new(big.Int).SetUint64(used))
	st.SubBalance(sender, uint256.MustFromBig(fee), tracing.BalanceDecreaseGasBuy)
	st.SetNonce(sender, st.GetNonce(sender)+1, tracing.NonceChangeEoACall)
}

func tokenBalance(st *state.StateDB, token, holder common.Address) common.Hash {
	// RehearsalToken inherits the ERC20 balances mapping at slot zero.
	return st.GetState(token, crypto.Keccak256Hash(common.LeftPadBytes(holder[:], 32), make([]byte, 32)))
}

func checkRetry(t *testing.T, st *state.StateDB, direct *snapshot, sender, board common.Address, tx *types.Transaction, failedGas uint64, c intent) common.Hash {
	t.Helper()
	expected := direct.db.Copy()
	charge(expected, sender, tx.GasPrice(), failedGas)
	if c.Method == "postTask" {
		// Task 1 lives at keccak256(abi.encode(1, 10)). Its sixth word holds postedAt.
		slot := postedAtSlot()
		postedAt := func(ts uint64) common.Hash {
			return common.BigToHash(new(big.Int).Lsh(new(big.Int).SetUint64(ts), 192))
		}
		if expected.GetState(board, slot) != postedAt(c.Outcome.Timestamp) {
			t.Fatal("unexpected TaskBoard timestamp slot")
		}
		expected.SetState(board, slot, postedAt(c.Outcome.Timestamp+1))
	}
	root := rootOf(t, st)
	if root != rootOf(t, expected) {
		t.Fatal("retry state differs beyond relayer charge and posting time")
	}
	return root
}

// The price is exactly the base fee, so there is no miner tip. On failure
// only the relayer nonce and its payment for gas can change the state root.
func rejected(t *testing.T, st *state.StateDB, f fixture, tx *types.Transaction, offset uint64, sender common.Address, reason string, ref report, post bool) (uint64, fault) {
	t.Helper()
	expected := st.Copy()
	var outOfGas bool
	var site fault
	board, token := ref.Runtimes["TaskBoard"].Address, ref.Runtimes["RehearsalToken"].Address
	if post && tokenBalance(st, token, board) != (common.Hash{}) {
		t.Fatal("nonempty escrow before task")
	}
	var top error
	var result []byte
	var calls int
	hooks := tracing.Hooks{OnExit: func(depth int, output []byte, used uint64, err error, reverted bool) {
		calls++
		if errors.Is(err, vm.ErrOutOfGas) {
			outOfGas = true
		}
		if depth == 0 {
			top = err
			result = bytes.Clone(output)
		}
	}}
	if reason == "" {
		hooks.OnOpcode = func(pc uint64, op byte, gas, cost uint64, scope tracing.OpContext, _ []byte, depth int, err error) {
			if err == nil || site.Op != "" {
				return
			}
			site = fault{Depth: depth - 1, PC: pc, Op: vm.OpCode(op).String(), Gas: gas}
			if !errors.Is(err, vm.ErrOutOfGas) {
				t.Fatalf("unexpected opcode fault: %v", err)
			}
			if !post {
				if depth != 2 || scope.Address() != ref.Runtimes["SlhDsaSha2192sCapped"].Address {
					t.Fatalf("expected verifier fault: %+v", site)
				}
				return
			}
			stack := scope.StackData()
			if depth != 1 || vm.OpCode(op) != vm.SSTORE || gas != params.SstoreSentryGasEIP2200 ||
				scope.Address() != *tx.To() || len(stack) < 2 || !stack[len(stack)-1].IsZero() || stack[len(stack)-2] != *uint256.NewInt(1) ||
				st.GetState(scope.Address(), common.Hash{}) != common.BigToHash(big.NewInt(2)) {
				t.Fatalf("expected guard reset at sentry: %+v", site)
			}
			balance := tokenBalance(st, token, board)
			if balance != common.BigToHash(big.NewInt(5_000_000)) {
				t.Fatalf("missing in-flight escrow: %s", balance)
			}
			amount := balance.Big().Uint64()
			site.Escrow = &amount
		}
	}
	r := apply(t, st, f, tx, offset, &hooks)
	if r.Status != types.ReceiptStatusFailed || len(r.Logs) != 0 || top == nil {
		t.Fatalf("expected rejection at %d, status %d, err %v", tx.Gas(), r.Status, top)
	}
	if reason == "" {
		if !outOfGas || site.Op == "" {
			t.Fatalf("no frame ran out of gas at %d: %v", tx.Gas(), top)
		}
	} else if outOfGas || calls != 1 || !errors.Is(top, vm.ErrExecutionReverted) || !bytes.Equal(result, crypto.Keccak256([]byte(reason))[:4]) {
		t.Fatalf("duplicate expected %s at the account, got %x (%v)", reason, result, top)
	}
	charge(expected, sender, tx.GasPrice(), r.GasUsed)
	if rootOf(t, st) != rootOf(t, expected) {
		t.Fatal("rejected action changed state beyond nonce and gas payment")
	}
	return r.GasUsed, site
}

func measure(t *testing.T, c intent, f fixture, before, after *snapshot, ref report) boundary {
	t.Helper()
	var source types.Transaction
	if err := source.UnmarshalBinary(f.Raw); err != nil {
		t.Fatal(err)
	}
	if source.Hash() != c.Runs[1].TransactionHash || source.Gas() != gasCap || source.Type() != types.LegacyTxType || source.ChainId().Cmp(big.NewInt(31337)) != 0 || source.GasPrice().Uint64() != uint64(f.Block.BaseFeePerGas) {
		t.Fatal("expected pinned local 12M transaction")
	}
	if err := checkAction(source.Data(), c); err != nil {
		t.Fatal(err)
	}
	key, err := crypto.ToECDSA(crypto.Keccak256([]byte("brainchain.pq-slh-account.bound.v2.relayer")))
	if err != nil {
		t.Fatal(err)
	}
	sender := crypto.PubkeyToAddress(key.PublicKey)
	sign := func(limit, offset uint64) *types.Transaction {
		tx := types.NewTx(&types.LegacyTx{Nonce: source.Nonce() + offset, To: source.To(), Value: source.Value(), GasPrice: source.GasPrice(), Data: source.Data(), Gas: limit})
		signed, err := types.SignTx(tx, types.NewEIP155Signer(source.ChainId()), key)
		if err != nil {
			t.Fatal(err)
		}
		return signed
	}
	if sign(gasCap, 0).Hash() != source.Hash() {
		t.Fatal("public relayer did not reproduce fixture")
	}
	success := func(st *state.StateDB, tx *types.Transaction, offset uint64) *gasTrace {
		tr := &gasTrace{path: make([]byte, 0, 8<<20)}
		r := apply(t, st, f, tx, offset, tr.hooks(t, tx.Gas()))
		if r.Status != 1 || r.GasUsed != c.Outcome.GasUsed || !bytes.Equal(tr.result, c.Outcome.ReturnData) || tr.frames != c.Outcome.FrameCount || tr.used < r.GasUsed {
			t.Fatal("successful receipt or trace differs")
		}
		if err := checkLogs(r.Logs, f.Logs, c.Outcome.LogsSHA256); err != nil {
			t.Fatal(err)
		}
		if offset == 0 && rootOf(t, st) != after.Root {
			t.Fatal("successful state root differs")
		}
		return tr
	}
	baseline := success(before.db.Copy(), &source, 0)
	limit := baseline.limit
	if limit == 0 || limit >= gasCap {
		t.Fatalf("unexpected boundary %d", limit)
	}
	pass, fail, retry, duplicate := sign(limit, 0), sign(limit-1, 0), sign(limit, 1), sign(gasCap, 2)
	match := func(tr *gasTrace) {
		if tr.limit != limit || tr.binding != baseline.binding || !bytes.Equal(tr.path, baseline.path) {
			t.Fatalf("execution path differs at limit %d", limit)
		}
	}
	match(success(before.db.Copy(), pass, 0))
	st := before.db.Copy()
	failGas, site := rejected(t, st, f, fail, 0, sender, "", ref, c.Method == "postTask")
	failRoot := rootOf(t, st)
	match(success(st, retry, 1))
	retryRoot := checkRetry(t, st, after, sender, ref.Runtimes["TaskBoard"].Address, retry, failGas, c)
	reason := "BadNonce()"
	switch c.Method {
	case "revoke":
		reason = "GrantRevoked()"
	case "revokeAll":
		reason = "StaleEpoch()"
	}
	duplicateGas, _ := rejected(t, st, f, duplicate, 2, sender, reason, ref, false)
	return boundary{
		Relayer: sender, PassRoot: after.Root, FailRoot: failRoot, DuplicateRoot: rootOf(t, st),
		Method: c.Method, URIBytes: c.URIBytes, Digest: c.Digest, Limit: limit, Binding: baseline.binding,
		Intrinsic: baseline.intrinsic, BeforeRefund: baseline.used, GasUsed: c.Outcome.GasUsed, TraceSHA256: digest(baseline.path),
		PassHash: pass.Hash(), FailHash: fail.Hash(), FailGasUsed: failGas, Fault: site,
		RetryRoot: retryRoot, RetryHash: retry.Hash(), DuplicateHash: duplicate.Hash(),
		DuplicateGasUsed: duplicateGas, DuplicateError: reason,
	}
}

func TestGasBoundaries(t *testing.T) {
	version, err := checkerVersion()
	if err != nil {
		t.Fatal(err)
	}
	raw, err := os.ReadFile("../../reports/gas-replay.json")
	if err != nil {
		t.Fatal(err)
	}
	if digest(raw) != "6db40550842bbdae9d006ba53a9d475005a9b633a5def81de6e9ac7678796687" {
		t.Fatal("unexpected Anvil gas report")
	}
	var ref report
	if err = json.Unmarshal(raw, &ref); err != nil {
		t.Fatal(err)
	}
	data, err := exec.Command("xz", "-dc", "../../reports/gas-replay-fixture.json.xz").Output()
	if err != nil {
		t.Fatal(err)
	}
	if digest(data) != ref.FixtureSHA256 {
		t.Fatal("fixture checksum mismatch")
	}
	var f struct {
		Allocs map[common.Hash]types.GenesisAlloc
		Runs   []fixture
	}
	if err = json.Unmarshal(data, &f); err != nil {
		t.Fatal(err)
	}
	states := map[common.Hash]*snapshot{}
	for root, alloc := range f.Allocs {
		states[root], err = loadSnapshot(root, alloc, ref)
		if err != nil {
			t.Fatal(err)
		}
	}
	var cases []boundary
	var peak, maxGap uint64
	reasons := map[string]int{}
	txs := map[common.Hash]bool{}
	for i, c := range ref.Cases {
		b := measure(t, c, f.Runs[i*3+1], states[c.PreStateRoot], states[c.Outcome.StateRoot], ref)
		for _, h := range []common.Hash{b.PassHash, b.FailHash, b.RetryHash, b.DuplicateHash} {
			if txs[h] {
				t.Fatalf("duplicate transaction hash %s", h)
			}
			txs[h] = true
		}
		cases = append(cases, b)
		peak = max(peak, b.Limit)
		maxGap = max(maxGap, b.Limit-b.GasUsed)
		reasons[b.Binding]++
	}
	pins := map[string]string{}
	for _, fs := range []embed.FS{sources, boundarySources} {
		files, err := fs.ReadDir(".")
		if err != nil {
			t.Fatal(err)
		}
		for _, file := range files {
			src, err := fs.ReadFile(file.Name())
			if err != nil {
				t.Fatal(err)
			}
			pins[file.Name()] = digest(src)
		}
	}
	encoded, err := json.MarshalIndent(map[string]any{
		"version": 1, "chainId": ref.ChainID, "hardfork": ref.Hardfork, "geth": version,
		"sourceSha256": pins, "fixtureSha256": ref.FixtureSHA256, "reportSha256": digest(raw),
		"scope": "Local Cancun. Fixed paths from the 12M runs. Each original intent is tested directly and on a separate failure, retry and duplicate branch.",
		"summary": map[string]any{
			"intents": len(cases), "boundaryTransactions": len(txs), "peakLimit": peak,
			"smallestMargin": gasCap - peak, "maxLimitMinusReceipt": maxGap, "binding": reasons,
		},
		"cases": cases,
	}, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	encoded = append(encoded, '\n')
	t.Logf("%d intents, peak %d, margin %d, max gap %d, binding %v", len(cases), peak, gasCap-peak, maxGap, reasons)
	if *saveBoundary != "" {
		out, err := os.OpenFile(*saveBoundary, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o644)
		if err != nil {
			t.Fatal(err)
		}
		_, err = out.Write(encoded)
		if closeErr := out.Close(); err != nil || closeErr != nil {
			t.Fatalf("save: %v, close: %v", err, closeErr)
		}
		return
	}
	want, err := os.ReadFile("../../reports/geth-boundary.json")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(encoded, want) {
		t.Fatalf("boundary report differs: got %s, expected %s", digest(encoded), digest(want))
	}
	compareAnvil(t, ref, f.Allocs, cases, digest(encoded))
}
