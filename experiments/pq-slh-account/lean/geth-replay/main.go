// Re-execute the retained SLH gas sweep with Geth's Cancun transaction processor.
package main

import (
	"bytes"
	"crypto/sha256"
	"embed"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"math/big"
	"os"
	"runtime/debug"
	"slices"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/common/hexutil"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/tracing"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/params"
)

//go:embed main.go state.go go.mod go.sum
var sources embed.FS

type event struct {
	Address common.Address `json:"address"`
	Topics  []common.Hash  `json:"topics"`
	Data    hexutil.Bytes  `json:"data"`
}

type fixture struct {
	PreStateRoot, TransactionHash, StateRoot common.Hash
	Raw                                      hexutil.Bytes
	Block                                    struct {
		Number, Timestamp, BaseFeePerGas, GasLimit hexutil.Uint64
		Miner                                      common.Address
		MixHash                                    common.Hash
	}
	GasUsed uint64
	Logs    []event
}

type run struct {
	SignedGasLimit, Status, VerifierForwardedGas, VerifierGasUsed uint64
	TransactionHash                                               common.Hash
}

type intent struct {
	Method                             string
	URIBytes                           *int
	Digest, PreStateRoot, CalldataHash common.Hash
	ChainSteps                         int
	CalldataBytes                      int
	Runs                               []run
	Outcome                            struct {
		BlockNumber, Timestamp, GasUsed uint64
		FrameCount                      int
		LogsSHA256                      string
		StateRoot                       common.Hash
		ReturnData                      hexutil.Bytes
	}
}

type report struct {
	ChainID, Hardfork, FixtureSHA256 string
	Runtimes                         map[string]struct {
		Address common.Address
		SHA256  string
	}
	Cases []intent
}

func digest(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }

func checkLogs(got []*types.Log, want []event, hash string) error {
	if len(got) != len(want) {
		return errors.New("log count differs")
	}
	for i, log := range got {
		if log.Address != want[i].Address || !slices.Equal(log.Topics, want[i].Topics) || !bytes.Equal(log.Data, want[i].Data) {
			return fmt.Errorf("log %d differs", i)
		}
	}
	b, err := json.MarshalIndent(want, "", "  ")
	if err != nil {
		return err
	}
	if digest(append(b, '\n')) != hash {
		return errors.New("logs differ from retained report")
	}
	return nil
}

func checkAction(data []byte, c intent) error {
	const auth = "(bytes32,uint64,uint64,uint64,bytes,bytes)"
	signatures := map[string]string{
		"authorize": "authorize((bytes32,bytes32,uint128,uint128,uint64,uint64)," + auth + ")",
		"postTask":  "postTask(bytes32,(uint128,uint64,bytes32,string),uint256," + auth + ")",
		"withdraw":  "withdraw(address,uint256," + auth + ")",
		"revoke":    "revoke(bytes32," + auth + ")",
		"revokeAll": "revokeAll(" + auth + ")",
	}
	sig, ok := signatures[c.Method]
	if !ok || len(data) < 4 || len(data) != c.CalldataBytes || !bytes.Equal(data[:4], crypto.Keccak256([]byte(sig))[:4]) {
		return errors.New("action selector or size differs")
	}
	if c.Method != "postTask" {
		return nil
	}
	// Canonical postTask has a four-word head and a four-word Post head before its string.
	if c.URIBytes == nil || *c.URIBytes < 0 || *c.URIBytes > 64 || len(data) != 16836+32*((*c.URIBytes+31)/32) {
		return errors.New("unexpected post size")
	}
	word := func(i int) common.Hash { return common.BytesToHash(data[4+32*i : 4+32*(i+1)]) }
	offset := common.BigToHash(big.NewInt(128))
	if word(1) != offset || word(7) != offset || word(8) != common.BigToHash(big.NewInt(int64(*c.URIBytes))) {
		return errors.New("brief URI offset or length differs")
	}
	return nil
}

func execute(st *state.StateDB, f fixture, c intent, r run, ref report, expectedRoot common.Hash) error {
	var tx types.Transaction
	if err := tx.UnmarshalBinary(f.Raw); err != nil {
		return err
	}
	account := ref.Runtimes["SlhAgentAccount"].Address
	verifier := ref.Runtimes["SlhDsaSha2192sCapped"].Address
	if crypto.Keccak256Hash(f.Raw) != tx.Hash() || tx.Hash() != r.TransactionHash || tx.Hash() != f.TransactionHash || tx.Type() != types.LegacyTxType ||
		tx.ChainId().Cmp(big.NewInt(31337)) != 0 || tx.To() == nil || *tx.To() != account || tx.Gas() != r.SignedGasLimit ||
		crypto.Keccak256Hash(tx.Data()) != c.CalldataHash || tx.Value().Sign() != 0 || tx.GasPrice().Cmp(big.NewInt(1_000_000_000)) != 0 {
		return errors.New("unexpected signed transaction")
	}
	if err := checkAction(tx.Data(), c); err != nil {
		return err
	}
	out := c.Outcome
	b := f.Block
	if f.PreStateRoot != c.PreStateRoot || uint64(b.Number) != out.BlockNumber || uint64(b.Timestamp) != out.Timestamp ||
		b.GasLimit != 30_000_000 || b.BaseFeePerGas != 1_000_000_000 || b.Miner != (common.Address{}) {
		return errors.New("block context differs")
	}
	header := &types.Header{Number: new(big.Int).SetUint64(out.BlockNumber), Time: out.Timestamp,
		GasLimit: uint64(b.GasLimit), Coinbase: b.Miner, MixDigest: b.MixHash, Difficulty: new(big.Int), BaseFee: new(big.Int).SetUint64(uint64(b.BaseFeePerGas))}
	cfg := *params.AllDevChainProtocolChanges
	cfg.ChainID = big.NewInt(31337)
	cfg.PragueTime, cfg.OsakaTime = nil, nil
	ctx := core.NewEVMBlockContext(header, nil, &header.Coinbase)
	var usedHistory, failed, inVerifier, accepted bool
	var forwarded, verifierGas, usedGas uint64
	var calls, checks, hashes int
	var result []byte
	selector := crypto.Keccak256([]byte("verifyDigest(bytes,bytes,bytes32)"))[:4]
	ctx.GetHash = func(uint64) common.Hash { usedHistory = true; return common.Hash{} }

	hooks := &tracing.Hooks{
		OnEnter: func(depth int, typ byte, from, to common.Address, input []byte, gas uint64, _ *big.Int) {
			calls++
			if depth == 1 && to == verifier {
				checks++
				inVerifier = true
				forwarded = gas
				// The third ABI argument is the signed intent digest.
				if typ != byte(vm.STATICCALL) || from != account || len(input) < 100 ||
					!bytes.Equal(input[:4], selector) || !bytes.Equal(input[68:100], c.Digest[:]) {
					failed = true
				}
			}
			if inVerifier && depth == 2 {
				hashes++
				if typ != byte(vm.STATICCALL) || from != verifier || to != shaAddress {
					failed = true
				}
			}
		},
		OnExit: func(depth int, output []byte, gasUsed uint64, err error, reverted bool) {
			if err != nil || reverted {
				failed = true
			}
			if depth == 0 {
				result = bytes.Clone(output)
			}
			if depth == 1 && inVerifier {
				inVerifier = false
				verifierGas = gasUsed
				accepted = bytes.Equal(output, common.BigToHash(big.NewInt(1)).Bytes())
			}
		},
	}
	evm := vm.NewEVM(ctx, st, &cfg, vm.Config{Tracer: hooks})
	st.SetTxContext(tx.Hash(), 0)
	receipt, err := core.ApplyTransaction(evm, new(core.GasPool).AddGas(header.GasLimit), st, header, &tx, &usedGas)
	if err != nil {
		return err
	}
	if usedHistory || failed || receipt.Status != 1 || receipt.Status != r.Status || !bytes.Equal(result, out.ReturnData) {
		return errors.New("execution status, history or return value differs")
	}
	if receipt.GasUsed != out.GasUsed || receipt.GasUsed != f.GasUsed {
		return fmt.Errorf("gas used %d, expected %d", receipt.GasUsed, out.GasUsed)
	}
	if calls != out.FrameCount || checks != 1 || !accepted || hashes != c.ChainSteps+17 || forwarded != r.VerifierForwardedGas || verifierGas != r.VerifierGasUsed {
		return fmt.Errorf("trace differs: frames=%d verifier=%d accepted=%t hashes=%d forwarded=%d used=%d", calls, checks, accepted, hashes, forwarded, verifierGas)
	}
	if err := checkLogs(receipt.Logs, f.Logs, out.LogsSHA256); err != nil {
		return err
	}
	root := st.IntermediateRoot(true)
	if err := st.Error(); err != nil {
		return err
	}
	if f.StateRoot != out.StateRoot {
		return errors.New("unexpected Anvil post-state root")
	}
	if root != expectedRoot {
		return fmt.Errorf("post-state root %s, expected %s", root, expectedRoot)
	}
	return nil
}

func checkerVersion() (string, error) {
	info, ok := debug.ReadBuildInfo()
	if ok {
		for _, dep := range info.Deps {
			if dep.Path == "github.com/ethereum/go-ethereum" && dep.Version == "v1.16.7" && dep.Replace == nil && dep.Sum == "h1:qeM4TvbrWK0UC0tgkZ7NiRsmBGwsjqc64BHo20U59UQ=" {
				return dep.Version, nil
			}
		}
	}
	return "", errors.New("build requires the pinned Geth module and checksum")
}

func replay() error {
	fixtureFile := flag.String("fixture", "", "local Anvil fixture JSON")
	reportFile := flag.String("report", "../../reports/gas-replay.json", "retained Anvil gas report")
	flag.Parse()
	version, err := checkerVersion()
	if err != nil {
		return err
	}
	reportBytes, err := os.ReadFile(*reportFile)
	if err != nil {
		return err
	}
	var ref report
	if err := json.Unmarshal(reportBytes, &ref); err != nil {
		return err
	}
	data, err := os.ReadFile(*fixtureFile)
	if err != nil {
		return err
	}
	if digest(data) != ref.FixtureSHA256 {
		return errors.New("fixture differs from the gas report")
	}
	var f struct {
		Allocs map[common.Hash]types.GenesisAlloc
		Runs   []fixture
	}
	if err := json.Unmarshal(data, &f); err != nil {
		return err
	}
	if ref.ChainID != "31337" || ref.Hardfork != "cancun" || len(ref.Runtimes) != 4 ||
		len(ref.Cases) != 69 || len(f.Runs) != 207 || len(f.Allocs) != 70 {
		return errors.New("unexpected gas sweep")
	}
	states := map[common.Hash]*snapshot{}
	for root, alloc := range f.Allocs {
		states[root], err = loadSnapshot(root, alloc, ref)
		if err != nil {
			return err
		}
	}
	budgets := map[string]uint64{"authorize": 11_658_873, "postTask": 11_974_512, "withdraw": 11_564_270, "revoke": 11_568_060, "revokeAll": 11_562_957}
	txs := map[common.Hash]bool{}
	var postStart common.Hash
	intents := map[common.Hash]bool{}
	posts := map[int]bool{}
	owners := map[string]bool{}
	visited := map[common.Hash]bool{}
	var rawDifferences int
	var maxGas, maxVerifierGas uint64
	for i, c := range ref.Cases {
		if len(c.Runs) != 3 || intents[c.Digest] || budgets[c.Method] == 0 || c.ChainSteps < 0 || c.ChainSteps > 3300 {
			return fmt.Errorf("invalid intent %d", i)
		}
		intents[c.Digest] = true
		if c.Method == "postTask" {
			if c.URIBytes == nil || *c.URIBytes < 0 || *c.URIBytes > 64 || posts[*c.URIBytes] {
				return fmt.Errorf("invalid URI sweep at %d", i)
			}
			if len(posts) > 0 && postStart != c.PreStateRoot {
				return errors.New("post branches must share their initial state")
			}
			postStart = c.PreStateRoot
			posts[*c.URIBytes] = true
		} else {
			if owners[c.Method] {
				return fmt.Errorf("repeated owner action %s", c.Method)
			}
			owners[c.Method] = true
		}
		before, after := states[c.PreStateRoot], states[c.Outcome.StateRoot]
		if before == nil || after == nil {
			return fmt.Errorf("missing state for intent %d", i)
		}
		visited[c.PreStateRoot], visited[c.Outcome.StateRoot] = true, true
		for j, limit := range []uint64{15_000_000, 12_000_000, budgets[c.Method]} {
			r := c.Runs[j]
			if r.SignedGasLimit != limit || txs[r.TransactionHash] {
				return fmt.Errorf("unexpected transaction at %d/%d", i, j)
			}
			txs[r.TransactionHash] = true
			if err := execute(before.db.Copy(), f.Runs[i*3+j], c, r, ref, after.Root); err != nil {
				return fmt.Errorf("%s tx %s: %w", c.Method, r.TransactionHash, err)
			}
			if after.Root != c.Outcome.StateRoot {
				rawDifferences++
			}
			maxGas = max(maxGas, c.Outcome.GasUsed)
			maxVerifierGas = max(maxVerifierGas, r.VerifierGasUsed)
		}
	}
	if len(visited) != len(states) {
		return errors.New("unused fixture allocation")
	}
	pins := map[string]string{}
	for _, name := range []string{"main.go", "state.go", "go.mod", "go.sum"} {
		src, err := sources.ReadFile(name)
		if err != nil {
			return err
		}
		pins[name] = digest(src)
	}
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	return enc.Encode(map[string]any{
		"version": 1, "geth": version, "chainId": 31337, "hardfork": "cancun",
		"sourceSha256": pins, "reportSha256": digest(reportBytes), "fixtureSha256": ref.FixtureSHA256,
		"matched": []string{"signed transaction hash", "calldata hash", "action selector and URI length", "intent digest",
			"receipt status and gas used", "ordered log addresses, topics and data", "return data", "call count",
			"verifier result, forwarded gas and gas used", "verifier SHA-256 calls", "canonical post-state root"},
		"summary": map[string]any{
			"intents": len(intents), "executions": len(txs), "uriLengths": len(posts),
			"maxReceiptGas": maxGas, "maxVerifierGas": maxVerifierGas,
			"rawPostStateRootDifferences": rawDifferences, "canonicalPostStateRootMatches": len(txs),
		},
		"stateComparison": "Each key is a raw Anvil root independently reconstructed from its allocation. " +
			"The Geth input and expected output omit only the listed zero-valued slots and the empty SHA-256 account (0x02) when present. " +
			"Each Geth output root must match the corresponding expected root exactly.",
		"states": states,
	})
}

func main() {
	if err := replay(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
