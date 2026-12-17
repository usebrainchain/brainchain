package main

import (
	"bytes"
	"errors"
	"fmt"
	"slices"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/tracing"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/rlp"
	"github.com/ethereum/go-ethereum/trie"
	"github.com/holiman/uint256"
)

var shaAddress = common.BytesToAddress([]byte{2})

type snapshot struct {
	db          *state.StateDB
	Root        common.Hash                      `json:"gethRoot"`
	EmptySHA256 bool                             `json:"emptySHA256Account"`
	ZeroSlots   map[common.Address][]common.Hash `json:"explicitZeroSlots"`
}

// Anvil 1.5.1 includes explicit storage zeroes and an empty SHA-256 account.
// Authenticate the unmodified dump against its header before comparing execution.
func trieRoot(entries map[common.Hash][]byte) (common.Hash, error) {
	keys := make([]common.Hash, 0, len(entries))
	for k := range entries {
		keys = append(keys, k)
	}
	slices.SortFunc(keys, common.Hash.Cmp)
	t := trie.NewStackTrie(nil)
	for _, key := range keys {
		if err := t.Update(key[:], entries[key]); err != nil {
			return common.Hash{}, err
		}
	}
	return t.Hash(), nil
}

func anvilRoot(alloc types.GenesisAlloc) (common.Hash, error) {
	accounts := make(map[common.Hash][]byte, len(alloc))
	for addr, a := range alloc {
		storage := make(map[common.Hash][]byte, len(a.Storage))
		for k, v := range a.Storage {
			val, err := rlp.EncodeToBytes(bytes.TrimLeft(v[:], "\x00"))
			if err != nil {
				return common.Hash{}, err
			}
			storage[crypto.Keccak256Hash(k[:])] = val
		}
		root, err := trieRoot(storage)
		if err != nil {
			return common.Hash{}, err
		}
		account := types.StateAccount{Nonce: a.Nonce, Balance: uint256.MustFromBig(a.Balance), Root: root, CodeHash: crypto.Keccak256(a.Code)}
		value, err := rlp.EncodeToBytes(&account)
		if err != nil {
			return common.Hash{}, err
		}
		accounts[crypto.Keccak256Hash(addr[:])] = value
	}
	return trieRoot(accounts)
}

func loadSnapshot(root common.Hash, alloc types.GenesisAlloc, ref report) (*snapshot, error) {
	for name, runtime := range ref.Runtimes {
		if digest(alloc[runtime.Address].Code) != runtime.SHA256 {
			return nil, fmt.Errorf("%s code differs from report", name)
		}
	}
	got, err := anvilRoot(alloc)
	if err != nil {
		return nil, err
	}
	if got != root {
		return nil, fmt.Errorf("Anvil allocation root %s, expected %s", got, root)
	}
	db := state.NewDatabaseForTesting()
	st, err := state.New(types.EmptyRootHash, db)
	if err != nil {
		return nil, err
	}
	s := &snapshot{ZeroSlots: make(map[common.Address][]common.Hash)}
	for addr, a := range alloc {
		if addr == shaAddress {
			if a.Nonce != 0 || a.Balance.Sign() != 0 || len(a.Code) != 0 || len(a.Storage) != 0 {
				return nil, errors.New("nonempty SHA-256 account")
			}
			s.EmptySHA256 = true
			continue
		}
		st.SetBalance(addr, uint256.MustFromBig(a.Balance), tracing.BalanceIncreaseGenesisBalance)
		st.SetNonce(addr, a.Nonce, tracing.NonceChangeGenesis)
		st.SetCode(addr, a.Code, tracing.CodeChangeGenesis)
		for key, val := range a.Storage {
			if val == (common.Hash{}) {
				s.ZeroSlots[addr] = append(s.ZeroSlots[addr], key)
				continue
			}
			st.SetState(addr, key, val)
		}
		slices.SortFunc(s.ZeroSlots[addr], common.Hash.Cmp)
	}
	s.Root, err = st.Commit(0, false, false)
	if err != nil {
		return nil, err
	}
	s.db, err = state.New(s.Root, db)
	return s, err
}
