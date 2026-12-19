package main

import (
	"encoding/binary"
	"encoding/json"
	"maps"
	"math/big"
	"os"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/crypto"
)

// Match the raw Anvil trie and the Geth trie to the same allocation. Rebuilding
// it also checks the fee, nonce and time adjustments independently of execution.
func compareRoots(t *testing.T, alloc types.GenesisAlloc, raw, geth common.Hash, ref report) {
	t.Helper()
	got, err := loadSnapshot(raw, alloc, ref)
	if err != nil {
		t.Fatal(err)
	}
	if got.Root != geth {
		t.Fatalf("converted Anvil root %s differs from Geth %s", got.Root, geth)
	}
}

func compareAnvil(t *testing.T, ref report, states map[common.Hash]types.GenesisAlloc, rows []boundary, hash string) {
	t.Helper()
	var report struct {
		BoundariesSHA256, ScriptSHA256, FixtureSHA256 string
		Cases                                         []struct {
			Digest, PassHash, FailHash, RetryHash, DuplicateHash             common.Hash
			PassStateRoot, FailStateRoot, RetryStateRoot, DuplicateStateRoot common.Hash
			Limit, PassGasUsed, FailGasUsed, DuplicateGasUsed                uint64
			EmptyPrecompileAdded                                             bool
			Method, DuplicateError                                           string
			URIBytes                                                         *int
		}
	}
	raw, err := os.ReadFile("../../reports/anvil-boundary.json")
	if err != nil {
		t.Fatal(err)
	}
	if err = json.Unmarshal(raw, &report); err != nil {
		t.Fatal(err)
	}
	script, err := os.ReadFile("../anvil-boundary.mjs")
	if err != nil {
		t.Fatal(err)
	}
	if report.BoundariesSHA256 != hash || report.ScriptSHA256 != digest(script) || report.FixtureSHA256 != ref.FixtureSHA256 || len(report.Cases) != len(rows) {
		t.Fatal("Anvil report does not match the Geth report, script or fixture")
	}
	board := ref.Runtimes["TaskBoard"].Address
	for i, b := range rows {
		a := report.Cases[i]
		c := ref.Cases[i]
		if a.Method != b.Method || a.Digest != b.Digest || a.DuplicateError != b.DuplicateError ||
			(a.URIBytes == nil) != (b.URIBytes == nil) || (a.URIBytes != nil && *a.URIBytes != *b.URIBytes) ||
			a.PassHash != b.PassHash || a.FailHash != b.FailHash || a.RetryHash != b.RetryHash || a.DuplicateHash != b.DuplicateHash ||
			a.Limit != b.Limit || a.PassGasUsed != b.GasUsed || a.FailGasUsed != b.FailGasUsed || a.DuplicateGasUsed != b.DuplicateGasUsed {
			t.Fatalf("Anvil transaction mismatch at intent %d", i)
		}
		direct := states[c.Outcome.StateRoot]
		compareRoots(t, direct, a.PassStateRoot, b.PassRoot, ref)
		failed := maps.Clone(states[c.PreStateRoot])
		_, exists := failed[shaAddress]
		if a.EmptyPrecompileAdded == exists {
			t.Fatalf("unexpected SHA-256 first touch at %d", i)
		}
		if !exists {
			failed[shaAddress] = types.Account{Balance: new(big.Int)}
		}
		// The relayer pays the 1 gwei base fee and zero tip on both branches.
		pay := func(accounts types.GenesisAlloc, gas uint64) {
			sender := accounts[b.Relayer]
			sender.Balance = new(big.Int).Sub(sender.Balance, new(big.Int).SetUint64(gas*1_000_000_000))
			sender.Nonce++
			accounts[b.Relayer] = sender
		}
		pay(failed, b.FailGasUsed)
		compareRoots(t, failed, a.FailStateRoot, b.FailRoot, ref)
		retry := maps.Clone(direct)
		pay(retry, b.FailGasUsed)
		if b.Method == "postTask" {
			task := retry[board]
			task.Storage = maps.Clone(task.Storage)
			slot := postedAtSlot()
			value := task.Storage[slot]
			binary.BigEndian.PutUint64(value[:8], binary.BigEndian.Uint64(value[:8])+1)
			task.Storage[slot] = value
			retry[board] = task
		}
		compareRoots(t, retry, a.RetryStateRoot, b.RetryRoot, ref)
		pay(retry, b.DuplicateGasUsed)
		compareRoots(t, retry, a.DuplicateStateRoot, b.DuplicateRoot, ref)
	}
	t.Logf("matched %d Anvil and Geth transaction hashes and state allocations", len(rows)*4)
}

func postedAtSlot() common.Hash {
	base := crypto.Keccak256Hash(common.BigToHash(big.NewInt(1)).Bytes(), common.BigToHash(big.NewInt(10)).Bytes())
	return common.BigToHash(new(big.Int).Add(base.Big(), big.NewInt(5)))
}
