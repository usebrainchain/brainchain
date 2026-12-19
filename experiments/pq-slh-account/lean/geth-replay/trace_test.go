package main

import (
	"crypto/sha256"
	"encoding/binary"
	"math/big"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/tracing"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params"
)

// For a zero-value call requesting all remaining gas, EIP-150 forwards g - floor(g/64).
func beforeForwarding(child uint64) uint64 {
	if child == 0 {
		return 0
	}
	return child + (child-1)/63
}

type gasFrame struct {
	entry, sentry, calls uint64
	gasOp                bool
	callGas, callCost    uint64
}

func (f gasFrame) floor(used uint64) (uint64, string) {
	if f.calls > used && f.calls >= f.sentry {
		return f.calls, "forwarding"
	}
	if f.sentry > used {
		return f.sentry, "SSTORE"
	}
	return used, "execution"
}

type gasTrace struct {
	stack                  []gasFrame
	path                   []byte
	intrinsic, used, limit uint64
	binding                string
	result                 []byte
	frames                 int
}

func (tr *gasTrace) hooks(t *testing.T, limit uint64) *tracing.Hooks {
	return &tracing.Hooks{
		OnEnter: func(depth int, typ byte, from, to common.Address, input []byte, gas uint64, value *big.Int) {
			if depth != len(tr.stack) || (value != nil && value.Sign() != 0) || (vm.OpCode(typ) != vm.CALL && vm.OpCode(typ) != vm.STATICCALL) {
				t.Fatalf("unexpected frame at depth %d", depth)
			}
			if depth == 0 {
				tr.intrinsic = limit - gas
			} else {
				parent := &tr.stack[depth-1]
				if gas > parent.callCost || parent.callCost > parent.callGas {
					t.Fatal("invalid forwarded gas")
				}
				// Geth reports the call overhead and the child's entire forwarded gas together.
				available := parent.callGas - (parent.callCost - gas)
				if gas != available-available/64 {
					t.Fatalf("forwarded %d of %d gas", gas, available)
				}
			}
			tr.stack = append(tr.stack, gasFrame{entry: gas})
			tr.frames++
			// 0xff and 0xfe cannot occur as the high byte of a PC in these pinned runtimes.
			tr.path = append(tr.path, 0xff, typ)
			tr.path = append(tr.path, to[:]...)
			sum := sha256.Sum256(input)
			tr.path = append(tr.path, sum[:]...)
		},
		OnOpcode: func(pc uint64, op byte, gas, cost uint64, scope tracing.OpContext, _ []byte, depth int, err error) {
			if err != nil || depth != len(tr.stack) || pc >= 0xfe00 {
				t.Fatalf("unexpected opcode at %d: %v", pc, err)
			}
			tr.path = binary.BigEndian.AppendUint16(tr.path, uint16(pc))
			f := &tr.stack[depth-1]
			code := vm.OpCode(op)
			if f.gasOp != (code == vm.CALL || code == vm.STATICCALL) {
				t.Fatalf("unsupported gas dependency at %d", pc)
			}
			f.gasOp = code == vm.GAS
			switch code {
			case vm.SSTORE:
				f.sentry = max(f.sentry, f.entry-gas+params.SstoreSentryGasEIP2200+1)
			case vm.CALL, vm.STATICCALL:
				stack := scope.StackData()
				if requested := stack[len(stack)-1]; !requested.IsUint64() || requested.Uint64() != gas {
					t.Fatalf("call gas differs at %d", pc)
				}
				f.callGas, f.callCost = gas, cost
			case vm.DIFFICULTY, vm.BALANCE, vm.SELFBALANCE, vm.CREATE, vm.CREATE2, vm.DELEGATECALL, vm.CALLCODE, vm.SELFDESTRUCT, vm.BLOCKHASH:
				t.Fatalf("unsupported opcode %s at %d", code, pc)
			}
		},
		OnExit: func(depth int, output []byte, used uint64, err error, reverted bool) {
			if err != nil || reverted || depth+1 != len(tr.stack) {
				t.Fatalf("frame %d failed with gas limit %d: %v", depth, limit, err)
			}
			f := tr.stack[depth]
			tr.stack = tr.stack[:depth]
			need, reason := f.floor(used)
			if f.gasOp || f.callCost != 0 || need > f.entry {
				t.Fatalf("inconsistent trace for frame %d", depth)
			}
			tr.path = append(tr.path, 0xfe)
			tr.path = binary.BigEndian.AppendUint64(tr.path, used)
			sum := sha256.Sum256(output)
			tr.path = append(tr.path, sum[:]...)
			if depth == 0 {
				tr.limit, tr.used = tr.intrinsic+need, tr.intrinsic+used
				tr.binding = reason
				tr.result = append([]byte(nil), output...)
				return
			}
			p := &tr.stack[depth-1]
			spent := p.entry - p.callGas + (p.callCost - f.entry)
			p.calls = max(p.calls, spent+beforeForwarding(need))
			p.callCost = 0
		},
	}
}

func TestForwarding(t *testing.T) {
	for child := uint64(0); child <= 12_000_000; child++ {
		g := beforeForwarding(child)
		if g-g/64 != child || (g > 0 && (g-1)-(g-1)/64 >= child) {
			t.Fatalf("incorrect inverse at %d", child)
		}
	}
}

func TestFrameFloor(t *testing.T) {
	for _, tc := range []struct {
		frame      gasFrame
		used, want uint64
		reason     string
	}{
		{gasFrame{}, 208, 208, "execution"},
		{gasFrame{sentry: 2301}, 100, 2301, "SSTORE"},
		{gasFrame{sentry: 2301}, 5000, 5000, "execution"},
		{gasFrame{calls: 2400, sentry: 2301}, 2200, 2400, "forwarding"},
		{gasFrame{calls: 2400, sentry: 2301}, 2500, 2500, "execution"},
	} {
		got, why := tc.frame.floor(tc.used)
		if got != tc.want || why != tc.reason {
			t.Errorf("got %d (%s), want %d (%s)", got, why, tc.want, tc.reason)
		}
	}
}
