import Blanc.Lift.BrainChain.SlhCap.Cap
import Blanc.Lift.BrainChain.SlhCount.Bound
import Blanc.Lift.BrainChain.SlhGas.Layers
import Blanc.Lift.BrainChain.SlhGas.Fors
import Blanc.Lift.BrainChain.SlhGas.Run
import Blanc.Lift.BrainChain.SlhAcct.Cost
import Blanc.Lift.BrainChain.SlhAcct.Call
import Blanc.Lift.BrainChain.SlhAcct.Verify
import Blanc.Lift.BrainChain.SlhAcct.PostTail
import Blanc.Lift.BrainChain.SlhAcct.PostFit
import Blanc.Lift.BrainChain.SlhAcct.RevokeAll
import Blanc.Lift.BrainChain.SlhAcct.Revoke
import Blanc.Lift.BrainChain.SlhAcct.Authorize
import Blanc.Lift.BrainChain.SlhAcct.Withdraw
import Blanc.Lift.BrainChain.SlhCallee.Acct
import Blanc.Lift.BrainChain.SlhCallee.Spent

/-!
The exact statements of the step-cap, call-count and gas theorems.  Each `example` restates a theorem's type in full
and is closed by the theorem itself, so a changed statement fails here.  `code` is the verifier's
runtime (`SlhCap/Code.lean`); `check.sh` ties it to the build's bytes.
-/

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhCap

-- SlhCap: the compared word, operand for operand as the compiled code computes it.
example : capWord = fun (L T : B256) =>
    45 + (T + ((L &&& 0xfff) - ((L &&& 15) + ((15 &&& (L >>> (4 : Nat))) + (15 &&& (L >>> (8 : Nat))))))) :=
  rfl

-- SlhCap: steps one layer adds, from the WOTS+ checksum in the low 12 bits.
example : layerSteps = fun (L : B256) =>
    L.toNat % 4096 + 45 - (L.toNat / 256 % 16 + L.toNat / 16 % 16 + L.toNat % 16) :=
  rfl

-- SlhCap: cap_refuses
example : ∀ {sevm : Sevm} {devm post : Devm} {L T R : B256} {rest : List B256},
    sevm.code = code → devm.stack = L :: T :: R :: rest → 3300 < (capWord L T).toNat →
    Exec 0x1d34 sevm devm (.ok post) →
    ∃ G, Linst.run sevm
      (St devm (0 :: 32 :: capWord L T :: L :: T :: R :: rest)
        (devm.memory.write 0 (0 : B256).toBytes) G) .return_ = .ok post :=
  @cap_refuses

-- SlhCap: cap_refuses_false
example : ∀ {sevm : Sevm} {devm post : Devm} {L T R : B256} {rest : List B256},
    sevm.code = code → devm.stack = L :: T :: R :: rest → 3300 < (capWord L T).toNat →
    Exec 0x1d34 sevm devm (.ok post) →
    post.output = (0 : B256).toBytes ∧ post.state = devm.state :=
  @cap_refuses_false

-- SlhCap: cap_continues
example : ∀ {sevm : Sevm} {devm post : Devm} {L T R : B256} {rest : List B256},
    sevm.code = code → devm.stack = L :: T :: R :: rest → (capWord L T).toNat ≤ 3300 →
    Exec 0x1d34 sevm devm (.ok post) →
    ∃ G, Nonempty (Exec R.toNat sevm (St devm (capWord L T :: rest) devm.memory G) (.ok post)) :=
  @cap_continues

-- SlhCap: capWord_toNat
example : ∀ (L T : B256), T.toNat ≤ 3300 → (capWord L T).toNat = T.toNat + layerSteps L :=
  capWord_toNat

-- SlhCap: layerSteps_eq
example : ∀ (L : B256),
    layerSteps L = 255 * (L.toNat / 256 % 16) + 15 * (L.toNat / 16 % 16) + 45 :=
  layerSteps_eq

-- SlhCap: layerSteps_mod
example : ∀ (L : B256), layerSteps L % 15 = 0 := layerSteps_mod

-- SlhCap: layerSteps_ge
example : ∀ (L : B256), 45 ≤ layerSteps L := layerSteps_ge

-- SlhCap: refused_total_ge
example : ∀ {t : Nat}, t % 15 = 0 → 3300 < t → 3315 ≤ t := @refused_total_ge

-- SlhCap: cap_layer_refuses
example : ∀ {sevm : Sevm} {devm post : Devm} {s0 s1 s2 : B256} {rest : List B256},
    sevm.code = code → devm.stack = s0 :: s1 :: s2 :: rest → 3300 < (capWord s0 s2).toNat →
    Exec 0x07b7 sevm devm (.ok post) →
    post.output = (0 : B256).toBytes ∧ post.state = devm.state :=
  @cap_layer_refuses

-- SlhCap: cap_layer_continues
example : ∀ {sevm : Sevm} {devm post : Devm} {s0 s1 s2 : B256} {rest : List B256},
    sevm.code = code → devm.stack = s0 :: s1 :: s2 :: rest → (capWord s0 s2).toNat ≤ 3300 →
    Exec 0x07b7 sevm devm (.ok post) →
    ∃ G, Nonempty (Exec 0x07c3 sevm (St devm (s0 :: s1 :: capWord s0 s2 :: rest) devm.memory G)
      (.ok post)) :=
  @cap_layer_continues

namespace Blanc.Lift.BrainChain.SlhCount
open Blanc.Lift.BrainChain.SlhLift

-- SlhCount: the start of chain `c`, as `_xmss` computes it from the `lengths` word.
example : startWord = fun (L : B256) (c : Nat) => Bytes.toB256 [15] &&& (L >>> (4 * (50 - c))) :=
  rfl

-- SlhCount: the steps a layer walks, read off the `lengths` word.
example : walkSteps = fun (L : B256) =>
    ((List.range 51).map fun c => 15 - L.toNat / 16 ^ (50 - c) % 16).sum :=
  rfl

-- SlhCount: frameSpawns_le_runN
example : ∀ {code : ByteArray} {c : Cert}, Cert.check code c = true →
    ∀ {sevm : Sevm} {pre post : Devm}, sevm.code = code → sevm.benvStat.rules.stateGas = none →
    ∀ (exc : Exec 0 sevm pre (.ok post)),
    ∃ n, exc.frameSpawns ≤ n ∧ RunN c.prog sevm pre (Cursor.start c).f (.halted post) n :=
  @frameSpawns_le_runN

-- SlhCount: chain_count
example : ∀ {sevm : Sevm}, sevm.benvStat.rules.stateGas = none →
    ∀ {d : Devm} {s v a sd r : B256} {S : List B256} {o : Outcome} {n : Nat},
    d.stack = s :: v :: a :: sd :: r :: S → s.toNat ≤ 15 →
    RunN prog sevm d t_228b_c93 o n → n = 15 - s.toNat :=
  @chain_count

-- SlhCount: xmss_count
example : ∀ {sevm : Sevm}, sevm.benvStat.rules.stateGas = none →
    ∀ {d : Devm} {off base L hsh sl so r : B256} {S : List B256} {o : Outcome} {n : Nat},
    d.stack = off :: base :: L :: hsh :: sl :: so :: r :: S →
    RunN prog sevm d t_1d6d_c91 o n → n = xmssRest L 0 51 :=
  @xmss_count

-- SlhCount: walkSteps_lengthsWord
example : ∀ (M : B256), walkSteps (lengthsWord M) = layerSteps (lengthsWord M) :=
  walkSteps_lengthsWord

-- SlhCount: xmss_walks_counted
example : ∀ (M : B256), xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M) :=
  xmss_walks_counted

-- SlhCount: forsTriple15
example : ∀ {sevm : Sevm}, sevm.benvStat.rules.stateGas = none →
    ∀ {d : Devm} {base tree md hsh sl so r : B256} {S : List B256} {o : Outcome} {n : Nat},
    d.stack = base :: tree :: md :: hsh :: sl :: so :: r :: S → tree.toNat = 15 →
    RunN prog sevm d t_1762_c54 o n → n ≤ 2 :=
  @forsTriple15

-- SlhCount: fors_count
example : ∀ {sevm : Sevm}, sevm.benvStat.rules.stateGas = none →
    ∀ {d : Devm} {a1 a2 a3 a4 a5 r : B256} {S : List B256} {o : Outcome} {n : Nat},
    d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: r :: S →
    RunN prog sevm d t_0552_c72 o n → n ≤ 17 :=
  @fors_count

-- SlhCount: layers_start
example : ∀ {sevm : Sevm} {d : Devm} {a1 a2 a3 a4 a5 a6 r : B256} {S : List B256} {o : Outcome}
    {n : Nat}, d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S →
    RunN prog sevm d t_0682_c73 o n →
    ∃ d', d'.stack = 0 :: 0 :: 0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S ∧
      RunN prog sevm d' t_0686_c92 o n :=
  @layers_start

-- SlhCount: layers_bound
example : ∀ {sevm : Sevm}, sevm.benvStat.rules.stateGas = none →
    ∀ {d : Devm} {a1 a2 a3 a4 a5 a6 r : B256} {S : List B256} {o : Outcome} {n : Nat},
    d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S →
    RunN prog sevm d t_0682_c73 o n →
    n ≤ 3300 ∧ ∀ D, o = .returned D →
      ∃ Ls : List B256, Ls.length = 7 ∧ n = (Ls.map layerSteps).sum :=
  @layers_bound

-- SlhCount: verifier_calls_le
example : ∀ {sevm : Sevm} {pre post : Devm}, sevm.code = SlhCap.code →
    sevm.benvStat.rules.stateGas = none → ∀ (exc : Exec 0 sevm pre (.ok post)),
    exc.frameSpawns ≤ 3317 :=
  @verifier_calls_le

end Blanc.Lift.BrainChain.SlhCount

namespace Blanc.Lift.BrainChain.SlhGas
open Blanc.Lift.BrainChain.SlhLift

-- SlhGas: the adjusted gas, gas left plus the price of the memory so far.
example : adj = fun d : Devm => d.gasLeft + calculateMemoryGasCost d.memory.size := rfl

-- SlhGas: the gas a stretch uses is the fall in `adj` plus the price of the final memory.
example : ∀ {pre post : Devm} {G : Nat}, adj pre ≤ adj post + G →
    pre.gasLeft - post.gasLeft ≤ G + calculateMemoryGasCost post.memory.size :=
  @gas_le_of_adj

-- SlhGas: every successful execution of certified bytes is a run with every control charge exact.
example : ∀ {code : ByteArray} {c : Cert}, Cert.check code c = true →
    ∀ {sevm : Sevm} {pre post : Devm}, sevm.code = code →
    sevm.benvStat.rules.stateGas = none → Exec 0 sevm pre (.ok post) →
    RunX c.prog sevm pre (Cursor.start c).f (.halted post) :=
  @runX_of_exec

-- SlhGas: a frame is ready for priced SHA-256 calls when address 2 is undelegated and warm.
example : Ready = fun d : Devm =>
    getDelegatedCodeAddress (d.getCode 2) = none ∧ (2 : Adr) ∈ d.accessedAddresses := rfl

-- SlhGas: the precompile's price for an input of `n` bytes.
example : shaCost = fun n : Nat => 60 + 12 * ceilDiv n 32 := rfl

-- SlhGas: a successful STATICCALL to SHA-256 costs the warm access plus the precompile's price.
example : ∀ {sevm : Sevm} {d d' : Devm} {S : List B256} {g ii is oi os w : B256}, Ready d →
    decide (sevm.benvStat.rules.isPrecomp 2) = true → CoveredFork sevm.benvStat.fork →
    d.stack = g :: 2 :: ii :: is :: oi :: os :: S → Ninst.Run sevm d (.exec .staticcall) d' →
    d'.stack = w :: S → w ≠ 0 → adj d = adj d' + (100 + shaCost is.toNat) ∧ Ready d' :=
  @cost_staticcall_sha

-- SlhGas: the adjusted gas of one `_chain` call.
example : chainGas = fun s : Nat => if s = 15 then 70 else 424 + 325 * (15 - s) := rfl

-- SlhGas: memory as a byte image of at most 32,768 bytes, and a 32-byte word of it.
example : MemOk = fun M img => Mem.Reads M img ∧ Mem.Wf M ∧ M.size ≤ 32768 := rfl
example : ImgWord = fun img o w => img.sliceD o 32 0 = w.toBytes := rfl

-- SlhGas: a frame: the bytes of `img` from `a` to `b` are those of `img0`; memory `M` keeps
-- `img0` below `lo`.
example : Keep = fun a b img0 img => ∀ i, a ≤ i → i < b → img.getD i 0 = img0.getD i 0 := rfl
example : Fr = fun lo img0 M => ∃ img, MemOk M img ∧ Keep 0 lo img0 img := rfl

-- SlhGas: `_chain` from start `s ≤ 15` costs exactly `chainGas s` and keeps every byte below
-- the free pointer `fp`.
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {s v a sd r fp : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = s :: v :: a :: sd :: r :: S →
    s.toNat ≤ 15 →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    fp.toNat + 128 ≤ 32768 →
    RunX SlhCount.prog sevm d t_228b_c93 o →
    a.toNat + 192 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧ Ready D ∧ Fr fp.toNat img D.memory ∧ adj d = adj D + chainGas s.toNat :=
  @chain_gas

-- SlhGas: one 128-byte SHA-512 block costs 32,344 in the block loop, which stores only at or
-- above `hi`.
example : ∀ {sevm : Sevm} {lo : ℕ} {img0 : Bytes} (k : ℕ) {d : Devm}
    {a1 a2 a3 a4 a5 a6 a7 a8 low hi x10 x11 msg r : B256} {S : List B256} {o : Outcome},
    low.toNat ≤ msg.toNat + 128 * k →
    msg.toNat + 128 * k < low.toNat + 128 →
    low.toNat + 128 ≤ 32768 →
    hi.toNat + 7936 ≤ 32768 →
    lo ≤ hi.toNat →
    d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: low :: hi :: x10 :: x11 :: msg :: r :: S →
    Ready d →
    Fr lo img0 d.memory →
    RunX SlhCount.prog sevm d t_0e8e_c30 o →
    ∃ D w1 w2,
    o = Outcome.returned D ∧
    D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧ adj d = adj D + (32344 * k + 166) :=
  @blocks_gas

-- SlhGas: the adjusted gas of `_hash` once the padded length `n` is known.
example : fillGas = fun n len mode => 3 + 57 * ((n + 31) / 32) + 31 +
    (73 * ((len + 31) / 32) + copyExitGas len + padGas mode + tailGas ((n + 127) / 128)) := rfl
example : copyExitGas = fun len => if len % 32 = 0 then 54 else 111 := rfl
example : padGas = fun mode => if mode = 0 then 20 else 100 := rfl
example : tailGas = fun k => 335 + 32344 * k := rfl

-- SlhGas: the adjusted gas of `_hash` for a `len`-byte message.
example : hashGas = fun len mode => if mode = 0 then 1252 + fillGas len len mode
    else 1269 + fillGas ((len + 144) / 128 * 128) len mode := rfl

-- SlhGas: `_hash` from its entry costs exactly `hashGas len mode` and leaves every word below
-- the free pointer `fp` as it was.
example : ∀ {sevm : Sevm} {d : Devm} {mode st msg r len fp : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = mode :: st :: msg :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    ImgWord img msg.toNat len →
    fp.toNat + len.toNat + 8448 ≤ 32768 →
    msg.toNat + 32 ≤ fp.toNat →
    len.toNat ≤ 16384 →
    RunX SlhCount.prog sevm d t_086b_c66 o →
    st.toNat + 64 ≤ 32768 →
    ∃ D w1 w2,
    o = Outcome.returned D ∧
    D.stack = w1 :: w2 :: S ∧
    Ready D ∧
    adj d = adj D + hashGas len.toNat mode ∧
    ∃ img',
    MemOk D.memory img' ∧
    ∀ (a : ℕ), a + 32 ≤ fp.toNat → List.sliceD img' a 32 0 = List.sliceD img a 32 0 :=
  @hash_gas

-- SlhGas: `finish` costs exactly 90 plus `hashGas len 1` and keeps every byte below `fp`.
example : ∀ {sevm : Sevm} {d : Devm} {msg st r len fp : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = msg :: st :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    ImgWord img msg.toNat len →
    fp.toNat + len.toNat + 8448 ≤ 32768 →
    msg.toNat + 32 ≤ fp.toNat →
    RunX SlhCount.prog sevm d t_2204_c39 o →
    st.toNat + 64 ≤ 32768 →
    ∃ D w1 w2,
    o = Outcome.returned D ∧
    D.stack = w1 :: w2 :: S ∧
    Ready D ∧
    Fr fp.toNat img D.memory ∧ adj d = adj D + (90 + hashGas len.toNat (Bytes.toB256 [1])) :=
  @finish_gas

-- SlhGas: `_h` costs exactly 549 plus `hashGas 70 1`, which is 35,189, and leaves every word
-- below the free pointer `fp` as it was.
example : ∀ {sevm : Sevm} {d : Devm} {x0 x1 x2 x3 r fp : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = x0 :: x1 :: x2 :: x3 :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    fp.toNat + 8704 ≤ 32768 →
    96 ≤ fp.toNat →
    RunX SlhCount.prog sevm d t_2398_c95 o →
    x2.toNat + 192 ≤ 32768 →
    x3.toNat + 64 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    adj d = adj D + (549 + hashGas 70 (Bytes.toB256 [1])) ∧
    ∃ img',
    MemOk D.memory img' ∧
    ∀ (a : ℕ), a + 32 ≤ fp.toNat → List.sliceD img' a 32 0 = List.sliceD img a 32 0 :=
  @h_gas
example : 549 + hashGas 70 (Bytes.toB256 [1]) = 35189 := h_gas_value

-- SlhGas: `_t` costs exactly 662 plus the zeroing and endpoint copies plus `hashGas (len + 22) 1`,
-- and leaves every byte below the free pointer `fp` as it was.
example : ∀ {sevm : Sevm} {d : Devm} {s0 s1 s2 r fp len : B256} {img0 : Bytes} {S : List B256} {o : Outcome},
    d.stack = s0 :: s1 :: s2 :: r :: S →
    Ready d →
    MemOk d.memory img0 →
    ImgWord img0 64 fp →
    ImgWord img0 s0.toNat len →
    96 ≤ s0.toNat →
    s0.toNat + 32 ≤ fp.toNat →
    fp.toNat + 2 * len.toNat + 8704 ≤ 32768 →
    RunX SlhCount.prog sevm d t_1c3d_c56 o →
    s1.toNat + 192 ≤ 32768 →
    s2.toNat + 64 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    Fr fp.toNat img0 D.memory ∧
    adj d =
    adj D +
    (662 + 3 * ceilDiv (len.toNat + 22) 32 + 3 * ceilDiv len.toNat 32 +
    hashGas (len.toNat + 22) (Bytes.toB256 [1])) :=
  @t_frame
example : 662 + 3 * ceilDiv (1224 + 22) 32 + 3 * ceilDiv 1224 32 +
    hashGas (1224 + 22) (Bytes.toB256 [1]) = 331312 := t_gas_value

-- SlhGas: `_xmss` from its entry costs exactly 687,009, plus `chainGas` of the 51 start digits
-- of the `lengths` word `L`, plus 11 for each set bit among the low nine bits of the tree index
-- word at `base + 0x60`.
example : SlhCount.startNibble = fun (L : B256) (c : Nat) => L.toNat / 16 ^ (50 - c) % 16 := rfl
example : ∀ i, authBits i 0 = 0 := fun _ => rfl
example : ∀ i k, authBits i (k + 1) = i % 2 + authBits (i / 2 % 2 ^ 31) k := fun _ _ => rfl
example : ∀ i k, authBits i k ≤ k := authBits_le
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {off base L hsh sl so r fp0 idx pst : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = off :: base :: L :: hsh :: sl :: so :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp0 →
    ImgWord img (base.toNat + 96) idx →
    96 ≤ base.toNat →
    base.toNat + 192 ≤ fp0.toNat →
    fp0.toNat + 12544 ≤ 32768 →
    RunX SlhCount.prog sevm d t_1d6d_c91 o →
    ImgWord img (hsh.toNat + 32) pst →
    pst.toNat + 64 ≤ 32768 →
    64 ≤ hsh.toNat →
    hsh.toNat ≤ base.toNat →
    hsh.toNat + 64 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    adj d =
    adj D +
    (687009 +
    (List.map (fun c => chainGas (SlhCount.startNibble L c))
    (List.range 51)).sum +
    11 * authBits idx.toNat 9) :=
  @xmss_gas

-- SlhGas: `_xmss` also leaves every byte below its address words at `base + 0x40`, and from
-- `base + 0xc0` up to `fp0`, as it was; it puts the free pointer back.
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {off base L hsh sl so r fp0 idx pst : B256} {img0 : Bytes} {S : List B256} {o : Outcome},
    d.stack = off :: base :: L :: hsh :: sl :: so :: r :: S →
    Ready d →
    MemOk d.memory img0 →
    ImgWord img0 64 fp0 →
    ImgWord img0 (base.toNat + 96) idx →
    96 ≤ base.toNat →
    base.toNat + 192 ≤ fp0.toNat →
    fp0.toNat + 12544 ≤ 32768 →
    RunX SlhCount.prog sevm d t_1d6d_c91 o →
    ImgWord img0 (hsh.toNat + 32) pst →
    pst.toNat + 64 ≤ 32768 →
    64 ≤ hsh.toNat →
    hsh.toNat ≤ base.toNat →
    hsh.toNat + 64 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    (∃ img',
    MemOk D.memory img' ∧
    Keep 0 (base.toNat + 64) img0 img' ∧
    Keep (base.toNat + 192) fp0.toNat img0 img') ∧
    adj d =
    adj D +
    (687009 +
    (List.map (fun c => chainGas (SlhCount.startNibble L c))
    (List.range 51)).sum +
    11 * authBits idx.toNat 9) :=
  @xmss_frame

-- SlhGas: `_sha512` (`H_msg`) costs exactly 158 plus `hashGas len 2` and leaves every byte below
-- the free pointer `fp` as it was: 67,516 over 143 bytes, 67,443 over 116.
example : ∀ {sevm : Sevm} {d : Devm} {msg r len fp : B256} {img0 : Bytes} {S : List B256} {o : Outcome},
    d.stack = msg :: r :: S →
    Ready d →
    MemOk d.memory img0 →
    ImgWord img0 64 fp →
    ImgWord img0 msg.toNat len →
    96 ≤ msg.toNat →
    msg.toNat + 32 ≤ fp.toNat →
    fp.toNat + len.toNat + 8576 ≤ 32768 →
    RunX SlhCount.prog sevm d t_0360_c50 o →
    ∃ D w1 w2,
    o = Outcome.returned D ∧
    D.stack = w1 :: w2 :: S ∧
    Ready D ∧
    Fr fp.toNat img0 D.memory ∧ adj d = adj D + (158 + hashGas len.toNat (Bytes.toB256 [2])) :=
  @sha512_frame
example : 158 + hashGas 143 (Bytes.toB256 [2]) = 67516 ∧
    158 + hashGas 116 (Bytes.toB256 [2]) = 67443 := sha512_gas_value

-- SlhGas: `RETURN` charges only its memory expansion, so `adj` is unchanged.
example : ∀ {sevm : Sevm} {d d' : Devm} {x y : B256} {S : List B256},
    Linst.Run sevm d .return_ (.ok d') → d.stack = x :: y :: S → adj d = adj d' :=
  @cost_return

-- SlhGas: `_admit` returns the new total for exactly 126, or ends the call at the cap for 119.
example : ∀ {sevm : Sevm} {d : Devm} {L T R : B256} {S : List B256} {o : Outcome} {img : Bytes},
    d.stack = L :: T :: R :: S →
    Ready d →
    MemOk d.memory img →
    RunX SlhCount.prog sevm d t_1d34_c90 o →
    (∃ D,
    o = Outcome.returned D ∧
    (capWord L T).toNat ≤ 3300 ∧
    D.stack = capWord L T :: S ∧ Ready D ∧ MemOk D.memory img ∧ adj d = adj D + 126) ∨
    ∃ D, o = Outcome.halted D ∧ 3300 < (capWord L T).toNat ∧ adj d = adj D + 119 ∧ D.memory.size ≤ 32768 :=
  @admit_gas

-- SlhGas: a layer's 51 chains cost at most 424 each plus 325 a step.
example : ∀ L : B256, ((List.range 51).map fun c => chainGas (SlhCount.startNibble L c)).sum ≤
    21624 + 325 * SlhCount.walkSteps L := chains_le

-- SlhGas: `_layers` from its entry, ending at the cap or returning, lowers `adj` by at most
-- 6,039,521: seven layers of 709,564 and 325 for each of the 3,300 steps the cap allows.
example : layerMax = 832 + 687009 + 51 * 424 + 11 * 9 := layerMax_eq
example : layersMax = 7 + 7 * layerMax + 325 * 3300 + 66 := layersMax_eq
example : layersMax = 6039521 := rfl
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {a1 a2 a3 a4 a5 a6 r fp pst : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    96 ≤ fp.toNat →
    fp.toNat + 14336 ≤ 32768 →
    RunX SlhCount.prog sevm d t_0682_c73 o →
    ImgWord img (a4.toNat + 32) pst →
    pst.toNat + 64 ≤ 32768 →
    64 ≤ a4.toNat →
    a4.toNat + 64 ≤ fp.toNat →
    a4.toNat + 64 ≤ 32768 →
    ∃ D,
    adj d ≤ adj D + layersMax ∧
    (o = Outcome.halted D ∧ D.memory.size ≤ 32768 ∨
    ∃ w fp',
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    fp'.toNat = fp.toNat + 1344 ∧
    ∃ img',
    MemOk D.memory img' ∧
    ImgWord img' 64 fp' ∧
    Keep 0 64 img img' ∧ Keep 96 fp.toNat img img') :=
  @layers_gas

-- SlhGas: `hashGas` at the lengths the verifier hashes.
example : ∀ {mode : B256}, mode ≠ 0 →
    hashGas 70 mode = 34640 ∧ hashGas 116 mode = 67285 ∧ hashGas 143 mode = 67358 ∧
      hashGas 430 mode = 133159 ∧ hashGas 1246 mode = 330416 :=
  @hashGas_padded
example : hashGas 128 0 = 34559 := hashGas_128

-- SlhGas: `compressTriple` (0x2811), one SHA-512 compression in three lanes, lowers `adj` by
-- exactly 49,225 and stores only at `base + 0xc00` and above.
example : ∀ {sevm : Sevm} {lo : ℕ} {img0 : Bytes} {d : Devm} {base r : B256} {S : List B256} {o : Outcome},
    base.toNat + 8192 ≤ 32768 →
    lo ≤ base.toNat →
    d.stack = base :: r :: S →
    Ready d →
    Fr lo img0 d.memory →
    RunX SlhCount.prog sevm d t_2811_c43 o →
    ∃ D w1 w2 w3,
    o = Outcome.returned D ∧
    D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧ adj d = adj D + 49225 :=
  @ctriple_gas

-- SlhGas: `finishTriple` (0x251f) lowers `adj` by exactly 52,932 and leaves every byte below the
-- free pointer as it was.
example : ∀ {sevm : Sevm} {img0 : Bytes} {d : Devm} {th se fi stp r fp : B256} {S : List B256} {o : Outcome},
    d.stack = th :: se :: fi :: stp :: r :: S →
    Ready d →
    MemOk d.memory img0 →
    ImgWord img0 64 fp →
    96 ≤ fp.toNat →
    fp.toNat + 8448 ≤ 32768 →
    RunX SlhCount.prog sevm d t_251f_c89 o →
    th.toNat + 128 ≤ 32768 →
    se.toNat + 128 ≤ 32768 →
    fi.toNat + 128 ≤ 32768 →
    stp.toNat + 64 ≤ 32768 →
    ∃ D w1 w2 w3,
    o = Outcome.returned D ∧
    D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧ Fr fp.toNat img0 D.memory ∧ adj d = adj D + 52932 :=
  @ftriple_gas

-- SlhGas: `_f` (0x1f2b), one FORS leaf: one SHA-256 call, exactly 946, every byte below the free
-- pointer kept.
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {v a sp r fp : B256} {img0 : Bytes} {S : List B256} {o : Outcome},
    d.stack = v :: a :: sp :: r :: S →
    Ready d →
    MemOk d.memory img0 →
    ImgWord img0 64 fp →
    96 ≤ fp.toNat →
    fp.toNat + 512 ≤ 32768 →
    RunX SlhCount.prog sevm d t_1f2b_c60 o →
    a.toNat + 192 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧ Ready D ∧ Fr fp.toNat img0 D.memory ∧ adj d = adj D + 946 :=
  @f_gas

-- SlhGas: `_forsTripleStep` (0x2039), one tree level in three SHA-512 lanes, at most 55,207.
example : ∀ {sevm : Sevm} {d : Devm} {h off g sp cl co r fp a1 a2 a3 : B256} {img0 : Bytes} {S : List B256}
    {o : Outcome},
    d.stack = h :: off :: g :: sp :: cl :: co :: r :: S →
    Ready d →
    MemOk d.memory img0 →
    ImgWord img0 64 fp →
    ImgWord img0 g.toNat a1 →
    ImgWord img0 (g.toNat + 32) a2 →
    ImgWord img0 (g.toNat + 64) a3 →
    96 ≤ g.toNat →
    g.toNat + 96 ≤ a1.toNat →
    g.toNat + 96 ≤ a2.toNat →
    g.toNat + 96 ≤ a3.toNat →
    a1.toNat + 192 ≤ fp.toNat →
    a2.toNat + 192 ≤ fp.toNat →
    a3.toNat + 192 ≤ fp.toNat →
    g.toNat + 320 ≤ fp.toNat →
    fp.toNat + 9216 ≤ 32768 →
    RunX SlhCount.prog sevm d t_2039_c37 o →
    sp.toNat + 64 ≤ 32768 →
    ∃ D,
    o = Outcome.returned D ∧
    D.stack = S ∧
    Ready D ∧ Fr (g.toNat + 96) img0 D.memory ∧ adj d ≤ adj D + 55207 :=
  @step_gas

-- SlhGas: `_forsTriple` (0x1762), three FORS trees from their leaves through 14 levels, at most
-- 783,049; it puts the free pointer back and keeps every byte below it.
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {base i mdv hsh sl so r fp pst : B256} {img0 : Bytes} {S : List B256} {o : Outcome},
    d.stack = base :: i :: mdv :: hsh :: sl :: so :: r :: S →
    Ready d →
    MemOk d.memory img0 →
    ImgWord img0 64 fp →
    96 ≤ fp.toNat →
    fp.toNat + 12288 ≤ 32768 →
    RunX SlhCount.prog sevm d t_1762_c54 o →
    ImgWord img0 (hsh.toNat + 32) pst →
    pst.toNat + 64 ≤ 32768 →
    64 ≤ hsh.toNat →
    hsh.toNat + 64 ≤ fp.toNat →
    base.toNat + 192 ≤ 32768 →
    hsh.toNat + 64 ≤ 32768 →
    ∃ D w1 w2 w3,
    o = Outcome.returned D ∧
    D.stack = w1 :: w2 :: w3 :: S ∧
    Ready D ∧ Fr fp.toNat img0 D.memory ∧ adj d ≤ adj D + 783049 :=
  @triple_gas

-- SlhGas: 0x0445 reading `len` bytes into a word, exactly `198 × len + 54`, memory unchanged.
example : ∀ {sevm : Sevm} {d : Devm} {len off md r : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = len :: off :: md :: r :: S →
    Ready d →
    MemOk d.memory img →
    RunX SlhCount.prog sevm d t_0445_c70 o →
    md.toNat + off.toNat + len.toNat + 64 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧ Ready D ∧ MemOk D.memory img ∧ adj d = adj D + (198 * len.toNat + 54) :=
  @int_gas

-- SlhGas: `_fors` (0x0552), at most forsMax = 4,843,378; it keeps every byte below its address
-- words at `base + 0x40`, and from `base + 0xc0` up to `fp`, and puts the free pointer back.
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {base md hsh sl so r fp pst : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = base :: md :: hsh :: sl :: so :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    96 ≤ base.toNat →
    base.toNat + 192 ≤ fp.toNat →
    fp.toNat + 16384 ≤ 32768 →
    RunX SlhCount.prog sevm d t_0552_c72 o →
    ImgWord img (hsh.toNat + 32) pst →
    pst.toNat + 64 ≤ 32768 →
    64 ≤ hsh.toNat →
    hsh.toNat + 64 ≤ base.toNat →
    hsh.toNat + 64 ≤ 32768 →
    md.toNat + 128 ≤ 32768 →
    ∃ D w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    (∃ img',
    MemOk D.memory img' ∧
    Keep 0 (base.toNat + 64) img img' ∧
    Keep (base.toNat + 192) fp.toNat img img') ∧
    adj d ≤ adj D + 4843378 :=
  @fors_gas


-- SlhGas: the seed block (0x048f), PK.seed compressed once, exactly 35,122; the free pointer
-- moves by 0x80.
example : ∀ {sevm : Sevm} {d : Devm} {seed r fp : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = seed :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    96 ≤ fp.toNat →
    fp.toNat + 9728 ≤ 32768 →
    RunX SlhCount.prog sevm d t_048f_c71 o →
    ∃ D w fp',
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    fp'.toNat = fp.toNat + 128 ∧
    (∃ img', MemOk D.memory img' ∧ ImgWord img' 64 fp') ∧
    w.toNat + 64 ≤ 32768 ∧ adj d = adj D + 35122 :=
  @seed_gas

-- SlhGas: `_run` (0x00ff), at most runMax = 11,057,147, whether it returns or `_layers` ends the
-- call at the step cap.
example : runMax = 11057147 := rfl
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {a0 a1 a2 a3 a4 r fp : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = a0 :: a1 :: a2 :: a3 :: a4 :: r :: S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    128 ≤ fp.toNat →
    fp.toNat + 18432 ≤ 32768 →
    a1.toNat = 16224 →
    a3.toNat = 48 →
    RunX SlhCount.prog sevm d t_00ff_c23 o →
    ∃ D,
    adj d ≤ adj D + runMax ∧
    (o = Outcome.halted D ∧ D.memory.size ≤ 32768 ∨
    ∃ w,
    o = Outcome.returned D ∧
    D.stack = w :: S ∧
    Ready D ∧
    ∃ img' fp',
    MemOk D.memory img' ∧
    ImgWord img' 64 fp' ∧ fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 4096) :=
  @run_gas

-- SlhGas: `verifyDigest` (0x004e), decoder, length checks, `_run` and the answer: at most
-- 717 + runMax, and every run ends the call.
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {fp : B256} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = S →
    Ready d →
    MemOk d.memory img →
    ImgWord img 64 fp →
    128 ≤ fp.toNat →
    fp.toNat + 18432 ≤ 32768 →
    RunX SlhCount.prog sevm d t_004e_c102 o →
    ∃ D, o = Outcome.halted D ∧ adj d ≤ adj D + (717 + runMax) ∧ D.memory.size ≤ 32768 :=
  @verify_gas

-- SlhGas: the whole contract from entry 0: every run that does not revert ends the call within
-- callMax = 11,057,951 of `adj`, with at most 32,768 bytes of memory, so it spends at most callMax
-- plus the price of its final memory.
example : callMax = 11057951 := rfl
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = S →
    Ready d →
    MemOk d.memory img →
    RunX SlhCount.prog sevm d t_0000_c0 o →
    ∃ D, o = Outcome.halted D ∧ adj d ≤ adj D + callMax ∧ D.memory.size ≤ 32768 :=
  @dispatch_gas
example : ∀ {sevm : Sevm}, decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork → ∀ {d : Devm} {img : Bytes} {S : List B256} {o : Outcome},
    d.stack = S → Ready d → MemOk d.memory img → RunX SlhCount.prog sevm d t_0000_c0 o →
    ∃ D, o = .halted D ∧ d.gasLeft - D.gasLeft ≤ callMax + phi D :=
  @dispatch_gasLeft

-- SlhGas: memory. Every run of the contract from entry 0 that does not revert, from a ready frame
-- with empty memory, ends with at most memMax = 32,768 bytes of memory.
example : memMax = 32768 := rfl
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {S : List B256} {o : Outcome},
    d.stack = S →
    Ready d →
    d.memory = Mem.empty →
    RunX SlhCount.prog sevm d t_0000_c0 o → ∃ D, o = Outcome.halted D ∧ D.memory.size ≤ memMax :=
  @dispatch_mem

-- SlhGas: gas, closed. Such a run spends at most gasMax = 11,063,071: callMax plus 5,120, the
-- price of 32,768 bytes of memory.
example : calculateMemoryGasCost memMax = 5120 := phi_memMax
example : gasMax = 11063071 := rfl
example : gasMax = callMax + calculateMemoryGasCost memMax := gasMax_eq
example : ∀ {sevm : Sevm},
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    ∀ {d : Devm} {S : List B256} {o : Outcome},
    d.stack = S →
    Ready d →
    d.memory = Mem.empty →
    RunX SlhCount.prog sevm d t_0000_c0 o →
    ∃ D, o = Outcome.halted D ∧ d.gasLeft - D.gasLeft ≤ gasMax ∧ D.memory.size ≤ memMax :=
  @dispatch_gasMax

-- SlhGas: the frame a message starts is ready when the message lists address 2 as accessed and
-- the state holds no delegation at address 2; it starts with empty memory.
example : ∀ {msg : Msg},
    getDelegatedCodeAddress (msg.benv.state.get 2).code = none → 2 ∈ msg.accessedAddresses → Ready (initDevm msg) :=
  @ready_initDevm
example : ∀ msg : Msg, (initDevm msg).memory = Mem.empty := initDevm_memory

-- SlhGas: one call of the verifier from its bytes: every successful execution of the 19,911-byte
-- runtime from pc 0, in the frame a message starts, with address 2 warm and undelegated, spends at
-- most gasMax = 11,063,071 of the message's gas and ends with at most memMax bytes of memory.
example : ∀ {sevm : Sevm} {msg : Msg} {post : Devm},
    sevm.code = SlhCap.code →
    sevm.benvStat.rules.stateGas = none →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    getDelegatedCodeAddress (msg.benv.state.get 2).code = none →
    (2 : Adr) ∈ msg.accessedAddresses →
    Exec 0 sevm (initDevm msg) (.ok post) →
    msg.gas - post.gasLeft ≤ gasMax ∧ post.memory.size ≤ memMax :=
  @verifier_gas

end Blanc.Lift.BrainChain.SlhGas

namespace Blanc.Lift.BrainChain.SlhAcct

open Blanc.Lift.BrainChain.SlhGas

-- SlhAcct: the account's bridge: every successful execution of the account's 8,974-byte runtime
-- (SlhAcct/Code.lean) from pc 0, on a fork without state gas, is a RunX of its certificate's
-- entry 0.
example : ∀ {sevm : Sevm} {pre post : Devm},
    sevm.code = SlhAcct.code →
    sevm.benvStat.rules.stateGas = none →
    Exec 0 sevm pre (.ok post) →
    RunX SlhAcctLift.cert.prog sevm pre SlhAcctLift.t_0000_c0 (.halted post) :=
  @acct_runX

-- SlhAcct: the verifier's frame from the caller's side: a value-free message whose code is the
-- verifier's bytes, at an address that is not a precompile, with address 2 warm and undelegated,
-- on a covered fork, that ends clean, spent at most gasMax of its gas.
example : ∀ {msg : Msg} {V : Adr} {xl : Xlot} {child : Devm},
    msg.code = SlhCap.code →
    msg.codeAddress = some V →
    decide (msg.benv.stat.rules.isPrecomp V) = false →
    msg.value = 0 →
    decide (msg.benv.stat.rules.isPrecomp 2) = true →
    CoveredFork msg.benv.stat.fork →
    getDelegatedCodeAddress (msg.benv.state.get 2).code = none →
    (2 : Adr) ∈ msg.accessedAddresses →
    xl.Filled →
    ProcessMessage msg xl (.ok child) →
    child.error.isSome = false →
    msg.gas ≤ child.gasLeft + gasMax :=
  @processMessage_verifier_gas

-- SlhAcct: the account's STATICCALL to the verifier, from a frame where address 2 is warm and
-- undelegated, to an address whose code is the verifier's bytes, that pushed a nonzero flag, lowers
-- adj by at most the access charge of that address plus gasMax.
example : ∀ {sevm : Sevm} {d d' : Devm} {S : List B256} {g V ii is oi os w : B256} {A : Adr},
    V.toAdr = A →
    Ready d →
    d.getCode A = SlhCap.code →
    decide (sevm.benvStat.rules.isPrecomp A) = false →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    CoveredFork sevm.benvStat.fork →
    d.stack = g :: V :: ii :: is :: oi :: os :: S →
    Ninst.Run sevm d (.exec .staticcall) d' →
    d'.stack = w :: S →
    w ≠ 0 →
    adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + gasMax) :=
  @cost_staticcall_verifier
example : ∀ {sevm : Sevm}, CoveredFork sevm.benvStat.fork → ∀ (A : Adr) (s : AdrSet),
    sevm.benvStat.rules.gas.accessCost A s ≤ 2600 :=
  @accessCost_le

-- SlhAcct: every frame a transaction enters, on a covered fork, starts with address 2 warm.
example : ∀ {benv : Benv} {bout : BlockOutput} {tx : Tx} {index : Nat} {state : State}
    {bout' : BlockOutput} (trace : ExecutionTrace.TransactionTrace benv bout tx index state bout'),
    CoveredFork benv.stat.fork →
    decide (benv.stat.rules.isPrecomp 2) = true →
    ∀ root ∈ trace.rawFrames, (2 : Adr) ∈ root.devm.accessedAddresses :=
  @tx_frames_warm2

-- SlhAcct: the charges of the account's storage, hash, log and account-read instructions, as
-- falls in adj on a covered fork.
example : ∀ {sevm : Sevm} {d' b : Devm} {key : B256} {S : List B256} {M : Mem} {G : Nat},
    CoveredFork sevm.benvStat.fork →
    Ninst.Run sevm (St b (key :: S) M G) (.reg .sload) d' →
    adj (St b (key :: S) M G) = adj d' + sloadCost sevm b key :=
  @cost_sload_St
example : ∀ {sevm : Sevm} {d' b : Devm} {key v : B256} {S : List B256} {M : Mem} {G : Nat},
    CoveredFork sevm.benvStat.fork →
    Ninst.Run sevm (St b (key :: v :: S) M G) (.reg .sstore) d' →
    adj (St b (key :: v :: S) M G) = adj d' + sstoreCost sevm b key v :=
  @cost_sstore_St
example : ∀ (sevm : Sevm) (b : Devm) (key v : B256), sstoreCost sevm b key v ≤ 22100 := sstoreCost_le'
example : ∀ {sevm : Sevm} {d d' : Devm} {x y : B256} {S : List B256},
    Ninst.Run sevm d (.reg .keccak256) d' →
    d.stack = x :: y :: S →
    adj d = adj d' + (30 + 6 * ceilDiv y.toNat 32) ∧
      d'.memory.size = memExtSize d.memory.size x.toNat y.toNat :=
  @cost_keccak
example : ∀ {sevm : Sevm} {d d' : Devm} {n : Fin 5} {x y : B256} {S : List B256},
    Ninst.Run sevm d (.reg (.log n)) d' →
    d.stack = x :: y :: S →
    adj d = adj d' + (375 + 8 * y.toNat + 375 * n.val) ∧
      d'.memory.size = memExtSize d.memory.size x.toNat y.toNat :=
  @cost_log
example : ∀ {sevm : Sevm} {d' b : Devm} {V : B256} {A : Adr} {S : List B256} {M : Mem} {G : Nat},
    V.toAdr = A →
    CoveredFork sevm.benvStat.fork →
    Ninst.Run sevm (St b (V :: S) M G) (.reg .extcodehash) d' →
    adj (St b (V :: S) M G) = adj d' + sevm.benvStat.rules.gas.accessCost A b.accessedAddresses :=
  @cost_extcodehash_St
example : ∀ {sevm : Sevm} {d' b : Devm} {V : B256} {A : Adr} {S : List B256} {M : Mem} {G : Nat},
    V.toAdr = A →
    CoveredFork sevm.benvStat.fork →
    Ninst.Run sevm (St b (V :: S) M G) (.reg .extcodesize) d' →
    adj (St b (V :: S) M G) = adj d' + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses +
      sevm.benvStat.rules.gas.codeReadSurcharge) :=
  @cost_extcodesize_St
example : ∀ {sevm : Sevm}, CoveredFork sevm.benvStat.fork →
    sevm.benvStat.rules.gas.codeReadSurcharge = 0 :=
  @codeReadSurcharge_zero


-- SlhAcct: what the token and the TaskBoard may spend enters as a stated hypothesis, pinned to
-- what the callee is. CallTo K A C st Dp msg: the message goes to A, runs A's code C with A as its
-- code address, carries no value, has the static flag st, starts in a world whose code at each
-- address in K is as K says, on a covered fork, with input satisfying Dp. Over exactly those
-- messages, CalleeGasK says each that completes, cleanly or not, leaves at least its gas less
-- B n, and CalleeOutK that it returns at most n bytes.
example : ∀ (K : List (Adr × ByteArray)) (s : State), CodesAt K s = ∀ p ∈ K, s.getCode p.1 = p.2 :=
  fun _ _ => rfl
example : ∀ (K : List (Adr × ByteArray)), NonEmptyK K = ∀ p ∈ K, p.2.toList ≠ [] := fun _ => rfl
example : ∀ (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool) (Dp : Bytes → Prop)
    (msg : Msg), CallTo K A C st Dp msg ↔
      (msg.currentTarget = A ∧ msg.code = C ∧ msg.codeAddress = some A ∧ msg.isStatic = st ∧
        msg.value = 0 ∧ CoveredFork msg.benv.stat.fork ∧ CodesAt K msg.benv.state ∧ Dp msg.data) :=
  fun _ _ _ _ _ _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
example : ∀ (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool) (Dp : Bytes → Prop)
    (B : Nat → Nat), CalleeGasK K A C st Dp B =
      ∀ (msg : Msg) (xl : Xlot) (child : Devm), CallTo K A C st Dp msg → xl.Filled →
        ProcessMessage msg xl (.ok child) → msg.gas ≤ child.gasLeft + B msg.data.length :=
  fun _ _ _ _ _ _ => rfl
example : ∀ (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool) (Dp : Bytes → Prop)
    (n : Nat), CalleeOutK K A C st Dp n =
      ∀ (msg : Msg) (xl : Xlot) (child : Devm), CallTo K A C st Dp msg → xl.Filled →
        ProcessMessage msg xl (.ok child) → child.output.length ≤ n :=
  fun _ _ _ _ _ _ => rfl
example : ∀ (sel data : Bytes), SelIs sel data = (data.take 4 = sel) := fun _ _ => rfl
example : ∀ (M : Mem) (ii is oi os : B256) (N : Mem), CallMem M ii is oi os N =
    (N = M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] ∨
      ∃ out : Bytes, N = (M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).write oi.toNat out ∧
        out.length ≤ os.toNat) :=
  fun _ _ _ _ _ _ => rfl

-- SlhAcct: the account's value-free CALL, from a frame that is not static, and its STATICCALL, to
-- a callee at A whose code C (no delegation) the world holds, under CalleeGasK and CalleeOutK for
-- an input satisfying Dp, on a covered fork, lower adj by at most A's access charge and B of the
-- input size; each pushes one word, ends with memory as CallMem says and leaves at most n bytes of
-- return data. Failed calls and calls refused at the depth limit are included.
example : ∀ {sevm : Sevm} {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat},
    T.toAdr = A →
    CoveredFork sevm.benvStat.fork →
    CalleeGasK K A C false Dp B → CalleeOutK K A C false Dp n →
    CodesAt K b.state → b.getCode A = C → getDelegatedCodeAddress C = none →
    sevm.isStatic = false → Dp (M.read ii.toNat is.toNat).1 →
    Ninst.Run sevm (St b (g :: T :: 0 :: ii :: is :: oi :: os :: S) M G) (.exec .call) d →
    adj (St b (g :: T :: 0 :: ii :: is :: oi :: os :: S) M G) ≤
      adj d + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses + B is.toNat) ∧
    (∃ w, d.stack = w :: S) ∧ CallMem M ii is oi os d.memory ∧ d.returnData.length ≤ n :=
  @cost_callK
example : ∀ {sevm : Sevm} {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat},
    T.toAdr = A →
    CoveredFork sevm.benvStat.fork →
    CalleeGasK K A C true Dp B → CalleeOutK K A C true Dp n →
    CodesAt K b.state → b.getCode A = C → getDelegatedCodeAddress C = none →
    Dp (M.read ii.toNat is.toNat).1 →
    Ninst.Run sevm (St b (g :: T :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d →
    adj (St b (g :: T :: ii :: is :: oi :: os :: S) M G) ≤
      adj d + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses + B is.toNat) ∧
    (∃ w, d.stack = w :: S) ∧ CallMem M ii is oi os d.memory ∧ d.returnData.length ≤ n :=
  @cost_staticcallK

-- SlhAcct: a step of the account's own code keeps the code at every address that has code (it
-- may create code only where there was none), so code pinned at nonempty addresses survives every
-- step, calls included.
example : ∀ {sevm : Sevm} {pre post : Devm} {n : Ninst}, Ninst.Run sevm pre n post →
    CodeKeep pre post := @codeKeep_run
example : ∀ (a b : Devm), CodeKeep a b =
    ∀ x, (a.getCode x).toList ≠ [] → b.getCode x = a.getCode x := fun _ _ => rfl


-- SlhAcct: the account's _verify (0x1f3a), entered with the digest, the auth's calldata offset and
-- a return address, from a frame where address 2 is warm and undelegated and the verifier's code
-- is SlhCap.code, with a 48-byte key and a 16,224-byte signature in the auth and room for the
-- 16,484 bytes it writes above the free pointer: a run that returns pops its three words, lowers
-- adj by at most verifyW = 5,303 plus gasMax and keeps its memory inside the window.
example : ∀ {sevm : Sevm} {d : Devm} {x y r fp : B256} {S : List B256} {o : Outcome}
    {img : Bytes} {W : Nat},
    CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = x :: y :: r :: S →
    Ready d →
    d.getCode verifierAdr = SlhCap.code →
    AMem W d.memory img →
    ImgWord img 0x40 fp →
    fp.toNat + verifyMem ≤ 32 * W →
    32 * W < 2 ^ 64 →
    (authLen sevm y (Bytes.toB256 [128])).toNat = 48 →
    (authLen sevm y (Bytes.toB256 [160])).toNat = 16224 →
    RunX accountProg sevm d SlhAcctLift.t_1f3a_c41 o →
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + (verifyW + gasMax) ∧
      ∃ img', AMem W D.memory img' :=
  @verify_gas
example : verifierAdr = (Bytes.toB256 [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x5a, 0x05, 0xe9, 0xa6, 0x19, 0x7c, 0xeb, 0x42, 0x60, 0x37, 0x6e, 0x89, 0x48,
  0x5d, 0x80, 0xed, 0xac, 0x29, 0xcd, 0xe6]).toAdr := rfl
example : ∀ (sevm : Sevm) (y k : B256),
    authLen sevm y k = Sevm.dataWord sevm (y + Sevm.dataWord sevm (y + k)) := fun _ _ _ => rfl
example : verifyMem = 16484 := rfl
example : verifyW = 5303 := rfl
example : ∀ (W : Nat) (M : Mem) (img : Bytes),
    AMem W M img = (Mem.Reads M img ∧ Mem.Wf M ∧ M.size ≤ 32 * W) := fun _ _ _ => rfl

-- SlhAcct: postTask (selector 0xd5eaea87) from the dispatcher to RETURN, on a covered fork, from an
-- empty frame where address 2 is warm and undelegated and the verifier's code is SlhCap.code, for
-- calldata whose brief URI has L < 2^32 bytes, with the token and the TaskBoard as Callees says
-- (their code Ct and Cb in the world, no delegation, and a gas budget and a 1,024-byte output
-- bound for each message the post sends them, by selector; for the TaskBoard's post also the URI's
-- offset word 0x80, BoardPostData, which the account's encoder writes): a run that halts lowers adj by at most
-- postW L + verifyW + gasMax + postB Bbal Bappr Bb L and ends with at most postMem L bytes.
example : ∀ (K : List (Adr × ByteArray)) (Ct Cb : ByteArray) (Bbal Bappr Bb : Nat → Nat),
    Callees K Ct Cb Bbal Bappr Bb ↔
      (NonEmptyK K ∧ (tokenAdr, Ct) ∈ K ∧ (boardAdr, Cb) ∈ K ∧
        getDelegatedCodeAddress Ct = none ∧ getDelegatedCodeAddress Cb = none ∧
        CalleeGasK K tokenAdr Ct true (SelIs balanceOfSel) Bbal ∧
        CalleeOutK K tokenAdr Ct true (SelIs balanceOfSel) 1024 ∧
        CalleeGasK K tokenAdr Ct false (SelIs approveSel) Bappr ∧
        CalleeOutK K tokenAdr Ct false (SelIs approveSel) 1024 ∧
        CalleeGasK K boardAdr Cb false BoardPostData Bb ∧
        CalleeOutK K boardAdr Cb false BoardPostData 1024) :=
  fun _ _ _ _ _ _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩
example : balanceOfSel = [0x70, 0xa0, 0x82, 0x31] := rfl
example : approveSel = [0x09, 0x5e, 0xa7, 0xb3] := rfl
example : boardPostSel = [0xff, 0x6a, 0x51, 0xce] := rfl
example : ∀ data, BoardPostData data ↔
    (SelIs boardPostSel data ∧ data.sliceD 0x64 32 0 = (Bytes.toB256 [128]).toBytes) :=
  fun _ => Iff.rfl
example : ∀ {sevm : Sevm} {d : Devm} {o : Outcome} {L : Nat} {K : List (Adr × ByteArray)}
    {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat},
    CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = postSel →
    (uriLen sevm).toNat = L → L < 2 ^ 32 →
    Callees K Ct Cb Bbal Bappr Bb → CodesAt K d.state →
    RunX accountProg sevm d SlhAcctLift.t_0000_c0 o →
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (postW L + verifyW + gasMax + postB Bbal Bappr Bb L) ∧
      D.memory.size ≤ postMem L :=
  @postTask_gas
example : ∀ L, postW L = 192045 + 9 * ((L + 31) / 32) := fun _ => rfl
example : ∀ (Bbal Bappr Bb : Nat → Nat) (L : Nat),
    postB Bbal Bappr Bb L = 6 * Bappr 68 + 2 * Bbal 36 + Bb (0xa4 + (L + 31) / 32 * 32) :=
  fun _ _ _ _ => rfl
example : ∀ L, postMem L = 0x46a0 + (L + 31) / 32 * 32 := fun _ => rfl
example : postSel = Bytes.toB256 [0xd5, 0xea, 0xea, 0x87] := rfl
example : ∀ sevm, uriLen sevm = Sevm.dataWord sevm (Bytes.toB256 [4] +
    Sevm.dataWord sevm (Bytes.toB256 [36]) +
    Sevm.dataWord sevm (Sevm.dataWord sevm (Bytes.toB256 [36]) + Bytes.toB256 [100])) := fun _ => rfl
example : tokenAdr = (Bytes.toB256 [0x49, 0xf7, 0x8d, 0xea, 0x32, 0x31, 0x28, 0x11, 0x39, 0xf2,
  0xfb, 0xd1, 0x31, 0x6f, 0x97, 0xc1, 0x7c, 0xd0, 0x99, 0x6f]).toAdr := by decide +kernel
example : boardAdr = (Bytes.toB256 [0x21, 0xfa, 0x8f, 0xf6, 0xba, 0x0e, 0x32, 0x8b, 0x62, 0x82,
  0x4a, 0x41, 0x56, 0x46, 0xf8, 0x21, 0x01, 0x18, 0x8d, 0x90]).toAdr := by decide +kernel

-- SlhAcct: the run that keeps the execution. Every successful execution of certified bytes from pc 0
-- is a run of the certificate's entry 0 whose every instruction starts from the state of a
-- sub-derivation of that execution, at a pc that holds the instruction.
example : ∀ (top : Exec.Deriv) (post : Devm) (sevm : Sevm) (d : Devm) (n : Ninst),
    OnPath top post sevm d n ↔ ∃ pc, ∃ e : Exec pc sevm d (.ok post),
      Exec.Deriv.le ⟨pc, sevm, d, .ok post, e⟩ top ∧ Ninst.At sevm.code pc n :=
  fun _ _ _ _ _ => Iff.rfl
example : ∀ {code : ByteArray} {c : Cert}, Cert.check code c = true →
    ∀ {sevm : Sevm} {pre post : Devm}, sevm.code = code → sevm.benvStat.rules.stateGas = none →
    ∀ (exc : Exec 0 sevm pre (.ok post)),
    RunXQ (OnPath ⟨0, sevm, pre, .ok post, exc⟩ post sevm) c.prog sevm pre (Cursor.start c).f
      (.halted post) :=
  fun hc _ _ _ hcode hsg exc => runXQ_of_exec hc hcode hsg exc

-- SlhAcct: postTask_prefix. A successful post passes the verifier's STATICCALL at a state of the
-- execution itself, having lowered adj by at most postPreW L = 47,414 + 9 per brief-URI word.
example : ∀ L, postPreW L = 47414 + 9 * ((L + 31) / 32) := postPreW_eq
example : ∀ {sevm : Sevm} {d post : Devm} (exc : Exec 0 sevm d (.ok post)) (L : Nat),
    PostAtVerifier exc L ↔
      ∃ (pc : Nat) (V : Devm) (e : Exec pc sevm V (.ok post)) (gV A ii is oi os : B256)
        (S : List B256),
        Exec.Deriv.le ⟨pc, sevm, V, .ok post, e⟩ ⟨0, sevm, d, .ok post, exc⟩ ∧
        Ninst.At sevm.code pc (.exec .staticcall) ∧
        V.stack = gV :: A :: ii :: is :: oi :: os :: S ∧ A.toAdr = verifierAdr ∧
        verifierAdr ∈ V.accessedAddresses ∧ VReady verifierAdr V ∧
        ii.toNat + is.toNat ≤ 32 * (565 + (L + 31) / 32) ∧
        oi.toNat + os.toNat ≤ 32 * (565 + (L + 31) / 32) ∧
        V.memory.size ≤ 32 * (565 + (L + 31) / 32) ∧ adj d ≤ adj V + postPreW L :=
  fun _ _ => Iff.rfl
example : ∀ {sevm : Sevm} {d post : Devm} {L : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = postSel → (uriLen sevm).toNat = L → L < 2 ^ 32 →
    ∀ (exc : Exec 0 sevm d (.ok post)), PostAtVerifier exc L :=
  @postTask_prefix

-- SlhAcct: the post's 12M inequality. The two terms' parts, the stated hypotheses and the theorem.
example : ∀ L Bbal Bappr Bb, postC L Bbal Bappr Bb =
    postW L + verifyW + gasMax + postB Bbal Bappr Bb L + calculateMemoryGasCost (postMem L) :=
  fun _ _ _ _ => rfl
example : ∀ L (Bbal Bappr Bb : Nat → Nat), postR L Bbal Bappr Bb =
    max ((Bb (0xa4 + (L + 31) / 32 * 32) + 62) / 63) (max ((Bappr 68 + 62) / 63) ((Bbal 36 + 62) / 63)) :=
  fun _ _ _ _ => rfl
example : ∀ L, postP L = postPreW L + 100 + calculateMemoryGasCost (32 * (565 + (L + 31) / 32)) :=
  fun _ => rfl
example : ∀ (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool) (Dp : Bytes → Prop)
    (B : Nat → Nat), CalleeDownK K A C st Dp B ↔
      ∀ (msg : Msg) (xl : Xlot) (child : Devm) (g : Nat), CallTo K A C st Dp msg → xl.Filled →
        ProcessMessage msg xl (.ok child) → B msg.data.length ≤ msg.gas → B msg.data.length ≤ g →
        ∃ (xl' : Xlot) (child' : Devm), xl'.Filled ∧
          ProcessMessage { msg with gas := g } xl' (.ok child') ∧
          child'.withGasLeft 0 = child.withGasLeft 0 ∧ child'.gasLeft + msg.gas = child.gasLeft + g :=
  fun _ _ _ _ _ _ => Iff.rfl
example : ∀ (K : List (Adr × ByteArray)) (Ct Cb : ByteArray) (Bbal Bappr Bb : Nat → Nat),
    CalleesDown K Ct Cb Bbal Bappr Bb ↔
      (CalleeDownK K tokenAdr Ct true (SelIs balanceOfSel) Bbal ∧
        CalleeDownK K tokenAdr Ct false (SelIs approveSel) Bappr ∧
        CalleeDownK K boardAdr Cb false BoardPostData Bb) :=
  fun _ _ _ _ _ _ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
example : PostGasDown ↔
    ∀ {sevm : Sevm} {d post : Devm} {L : Nat} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray}
      {Bbal Bappr Bb : Nat → Nat} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
      sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
      decide (sevm.benvStat.rules.isPrecomp 2) = true →
      decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
      d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
      Sevm.dataWord sevm 0 >>> 224 = postSel → (uriLen sevm).toNat = L → L < 2 ^ 32 →
      Callees K Ct Cb Bbal Bappr Bb → CalleesDown K Ct Cb Bbal Bappr Bb → CodesAt K d.state →
      d.gasLeft ≤ post.gasLeft + postC L Bbal Bappr Bb →
      PostAtVerifier exc L →
      postC L Bbal Bappr Bb + postR L Bbal Bappr Bb ≤ g →
      postP L + (64 * gasMax + 62) / 63 ≤ g →
      ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
        post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g :=
  Iff.rfl
example : ∀ w, w < 69 →
    21000 + 16 * (16836 + 32 * w) + (192045 + 9 * w) + verifyW + gasMax +
        (6 * 24325 + 2 * 2537 + (209404 + 263 * (w - 2))) + calculateMemoryGasCost (0x46a0 + w * 32) +
        (209404 + 263 * (w - 2) + 62) / 63 ≤ 12000000 := fit_first
example : ∀ w, w < 69 →
    21000 + 16 * (16836 + 32 * w) + (47414 + 9 * w + 100 + calculateMemoryGasCost (32 * (565 + w))) +
        (64 * gasMax + 62) / 63 ≤ 12000000 := fit_second
example :
    21000 + 16 * 16900 + (192045 + 9 * 2) + verifyW + gasMax + (6 * 24325 + 2 * 2537 + 209404) +
        calculateMemoryGasCost (0x46a0 + 2 * 32) + (209404 + 62) / 63 = 11917917 ∧
      21000 + 16 * 16900 + (47414 + 9 * 2 + 100 + calculateMemoryGasCost (32 * (565 + 2))) +
        (64 * gasMax + 62) / 63 = 11579936 := fit_53
example : PostGasDown → ∀ {sevm : Sevm} {d post : Devm} {L : Nat}
    {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = postSel → (uriLen sevm).toNat = L → L ≤ 2176 →
    Callees K Ct Cb Bbal Bappr Bb → CalleesDown K Ct Cb Bbal Bappr Bb → CodesAt K d.state →
    Bbal 36 ≤ 2537 → Bappr 68 ≤ 24325 →
    Bb (0xa4 + (L + 31) / 32 * 32) ≤ 209404 + 263 * ((L + 31) / 32 - 2) →
    sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32) → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) :=
  @postTask_fits

-- SlhAcct: the post's 12M inequality with a TaskBoard budget for every state. The boundary
-- budget and the theorem.
example : (∀ w, w < 3 →
    21000 + 16 * (16836 + 32 * w) + (192045 + 9 * w) + verifyW + gasMax +
        (6 * 24325 + 2 * 2537 + 290204) + calculateMemoryGasCost (0x46a0 + w * 32) +
        (290204 + 62) / 63 ≤ 12000000) ∧
    12000000 < 21000 + 16 * (16836 + 32 * 2) + (192045 + 9 * 2) + verifyW + gasMax +
        (6 * 24325 + 2 * 2537 + 290205) + calculateMemoryGasCost (0x46a0 + 2 * 32) +
        (290205 + 62) / 63 := fit_first_board
example : PostGasDown → ∀ {sevm : Sevm} {d post : Devm} {L : Nat}
    {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = postSel → (uriLen sevm).toNat = L → L ≤ 64 →
    Callees K Ct Cb Bbal Bappr Bb → CalleesDown K Ct Cb Bbal Bappr Bb → CodesAt K d.state →
    Bbal 36 ≤ 2537 → Bappr 68 ≤ 24325 →
    Bb (0xa4 + (L + 31) / 32 * 32) ≤ 290204 →
    sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32) → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) :=
  @postTask_fits_board


-- SlhAcct: revokeAll_gas. A successful revokeAll lowers adj by at most its own work (raW = 78,793),
-- _verify's charges and gasMax, and ends with at most raMem = 18,272 bytes of memory.
example : revokeAllSel = Bytes.toB256 [0xc5, 0x28, 0xb3, 0xc2] := rfl
example : raW = 78793 := raW_eq
example : raMem = 32 * 571 := rfl
example : ∀ {sevm : Sevm} {d : Devm} {o : Outcome},
    CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeAllSel →
    RunX accountProg sevm d SlhAcctLift.t_0000_c0 o →
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (raW + verifyW + gasMax) ∧ D.memory.size ≤ raMem :=
  @revokeAll_gas

-- SlhAcct: revokeAll_prefix. A successful revokeAll passes the verifier's STATICCALL at a state of
-- the execution itself, having lowered adj by at most raPreW = 35,552.
example : raPreW = 35552 := raPreW_eq
example : ∀ {sevm : Sevm} {d post : Devm} (exc : Exec 0 sevm d (.ok post)) (M P : Nat),
    AtVerifier exc M P ↔
      ∃ (pc : Nat) (V : Devm) (e : Exec pc sevm V (.ok post)) (gV A ii is oi os : B256)
        (S : List B256),
        Exec.Deriv.le ⟨pc, sevm, V, .ok post, e⟩ ⟨0, sevm, d, .ok post, exc⟩ ∧
        Ninst.At sevm.code pc (.exec .staticcall) ∧
        V.stack = gV :: A :: ii :: is :: oi :: os :: S ∧ A.toAdr = verifierAdr ∧
        verifierAdr ∈ V.accessedAddresses ∧ VReady verifierAdr V ∧
        ii.toNat + is.toNat ≤ M ∧ oi.toNat + os.toNat ≤ M ∧ V.memory.size ≤ M ∧
        adj d ≤ adj V + P :=
  fun _ _ _ => Iff.rfl
example : ∀ {sevm : Sevm} {d post : Devm},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeAllSel →
    ∀ (exc : Exec 0 sevm d (.ok post)), AtVerifier exc raMem raPreW :=
  @revokeAll_prefix

-- SlhAcct: revokeAll's 12M inequality. The two terms' parts, the stated hypothesis and the theorem.
example : raC = raW + verifyW + gasMax + calculateMemoryGasCost raMem := rfl
example : raP = raPreW + 100 + calculateMemoryGasCost raMem := rfl
example : RevokeAllGasDown ↔
    ∀ {sevm : Sevm} {d post : Devm} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
      sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
      decide (sevm.benvStat.rules.isPrecomp 2) = true →
      decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
      d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
      Sevm.dataWord sevm 0 >>> 224 = revokeAllSel →
      d.gasLeft ≤ post.gasLeft + raC →
      AtVerifier exc raMem raPreW →
      raC ≤ g →
      raP + (64 * gasMax + 62) / 63 ≤ g →
      ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
        post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g :=
  Iff.rfl
example :
    21000 + 16 * 16580 + raC = 11435796 ∧
      21000 + 16 * 16580 + raP + (64 * gasMax + 62) / 63 = 11562957 := ra_fit
example : RevokeAllGasDown → ∀ {sevm : Sevm} {d post : Devm} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeAllSel →
    sevm.data.length ≤ 16580 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) :=
  @revokeAll_fits


-- SlhAcct: revoke_gas. A successful revoke lowers adj by at most its own work (rvW = 107,449),
-- _verify's charges and gasMax, and ends with at most rvMem = 18,336 bytes of memory.
example : revokeSel = Bytes.toB256 [0xdd, 0x26, 0x27, 0x93] := rfl
example : rvW = 107449 := rvW_eq
example : rvMem = 32 * 573 := rfl
example : ∀ {sevm : Sevm} {d : Devm} {o : Outcome},
    CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeSel →
    RunX accountProg sevm d SlhAcctLift.t_0000_c0 o →
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (rvW + verifyW + gasMax) ∧ D.memory.size ≤ rvMem :=
  @revoke_gas

-- SlhAcct: revoke_prefix. A successful revoke passes the verifier's STATICCALL at a state of the
-- execution itself, having lowered adj by at most rvPreW = 40,132.
example : rvPreW = 40132 := rvPreW_eq
example : ∀ {sevm : Sevm} {d post : Devm},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeSel →
    ∀ (exc : Exec 0 sevm d (.ok post)), AtVerifier exc rvMem rvPreW :=
  @revoke_prefix

-- SlhAcct: revoke's 12M inequality. The two terms' parts, the stated hypothesis and the theorem.
example : rvC = rvW + verifyW + gasMax + calculateMemoryGasCost rvMem := rfl
example : rvP = rvPreW + 100 + calculateMemoryGasCost rvMem := rfl
example : RevokeGasDown ↔
    ∀ {sevm : Sevm} {d post : Devm} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
      sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
      decide (sevm.benvStat.rules.isPrecomp 2) = true →
      decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
      d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
      Sevm.dataWord sevm 0 >>> 224 = revokeSel →
      d.gasLeft ≤ post.gasLeft + rvC →
      AtVerifier exc rvMem rvPreW →
      rvC ≤ g →
      rvP + (64 * gasMax + 62) / 63 ≤ g →
      ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
        post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g :=
  Iff.rfl
example :
    21000 + 16 * 16612 + rvC = 11464975 ∧
      21000 + 16 * 16612 + rvP + (64 * gasMax + 62) / 63 = 11568060 := rv_fit
example : RevokeGasDown → ∀ {sevm : Sevm} {d post : Devm} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeSel →
    sevm.data.length ≤ 16612 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) :=
  @revoke_fits

-- SlhAcct: authorize_gas. A successful authorize lowers adj by at most its own work
-- (auW = 298,750), _verify's charges and gasMax, and ends with at most auMem = 18,560 bytes.
example : authorizeSel = Bytes.toB256 [0x2b, 0x85, 0x59, 0xa1] := rfl
example : auW = 298750 := auW_eq
example : auMem = 32 * 580 := rfl
example : ∀ {sevm : Sevm} {d : Devm} {o : Outcome},
    CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = authorizeSel →
    RunX accountProg sevm d SlhAcctLift.t_0000_c0 o →
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (auW + verifyW + gasMax) ∧ D.memory.size ≤ auMem :=
  @authorize_gas

-- SlhAcct: authorize_prefix. A successful authorize passes the verifier's STATICCALL at a state
-- of the execution itself, having lowered adj by at most auPreW = 38,905.
example : auPreW = 38905 := auPreW_eq
example : ∀ {sevm : Sevm} {d post : Devm},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = authorizeSel →
    ∀ (exc : Exec 0 sevm d (.ok post)), AtVerifier exc auMem auPreW :=
  @authorize_prefix

-- SlhAcct: authorize's 12M inequality. The two terms' parts, the stated hypothesis and the
-- theorem.
example : auC = auW + verifyW + gasMax + calculateMemoryGasCost auMem := rfl
example : auP = auPreW + 100 + calculateMemoryGasCost auMem := rfl
example : AuthorizeGasDown ↔
    ∀ {sevm : Sevm} {d post : Devm} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
      sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
      decide (sevm.benvStat.rules.isPrecomp 2) = true →
      decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
      d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
      Sevm.dataWord sevm 0 >>> 224 = authorizeSel →
      d.gasLeft ≤ post.gasLeft + auC →
      AtVerifier exc auMem auPreW →
      auC ≤ g →
      auP + (64 * gasMax + 62) / 63 ≤ g →
      ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
        post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g :=
  Iff.rfl
example :
    21000 + 16 * 16772 + auC = 11658873 ∧
      21000 + 16 * 16772 + auP + (64 * gasMax + 62) / 63 = 11569430 := au_fit
example : AuthorizeGasDown → ∀ {sevm : Sevm} {d post : Devm} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = authorizeSel →
    sevm.data.length ≤ 16772 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) :=
  @authorize_fits

-- SlhAcct: withdraw_gas. A successful withdraw, with the token as WCallees says, lowers adj by at
-- most its own work (wdW = 88,823), _verify's charges, gasMax and the token's budgets, and ends
-- with at most wdMem = 18,400 bytes of memory.
example : withdrawSel = Bytes.toB256 [0x81, 0xfd, 0x5e, 0x51] := rfl
example : transferSel = [0xa9, 0x05, 0x9c, 0xbb] := rfl
example : wdW = 88823 := wdW_eq
example : wdMem = 32 * 575 := rfl
example : ∀ Bbal Btr : Nat → Nat, wdB Bbal Btr = Btr 68 + 2 * Bbal 36 := fun _ _ => rfl
example : ∀ (K : List (Adr × ByteArray)) (Ct : ByteArray) (Bbal Btr : Nat → Nat),
    WCallees K Ct Bbal Btr ↔
      (NonEmptyK K ∧ (tokenAdr, Ct) ∈ K ∧ getDelegatedCodeAddress Ct = none ∧
        CalleeGasK K tokenAdr Ct true (SelIs balanceOfSel) Bbal ∧
        CalleeOutK K tokenAdr Ct true (SelIs balanceOfSel) 1024 ∧
        CalleeGasK K tokenAdr Ct false (SelIs transferSel) Btr ∧
        CalleeOutK K tokenAdr Ct false (SelIs transferSel) 1024) :=
  fun _ _ _ _ => ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
example : ∀ {sevm : Sevm} {d : Devm} {o : Outcome} {K : List (Adr × ByteArray)} {Ct : ByteArray}
    {Bbal Btr : Nat → Nat},
    CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = withdrawSel →
    WCallees K Ct Bbal Btr → CodesAt K d.state →
    RunX accountProg sevm d SlhAcctLift.t_0000_c0 o →
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (wdW + verifyW + gasMax + wdB Bbal Btr) ∧
      D.memory.size ≤ wdMem :=
  @withdraw_gas

-- SlhAcct: withdraw_prefix. A successful withdraw passes the verifier's STATICCALL at a state of
-- the execution itself, having lowered adj by at most wdPreW = 35,820. No token hypothesis.
example : wdPreW = 35820 := wdPreW_eq
example : ∀ {sevm : Sevm} {d post : Devm},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = withdrawSel →
    ∀ (exc : Exec 0 sevm d (.ok post)), AtVerifier exc wdMem wdPreW :=
  @withdraw_prefix

-- SlhAcct: withdraw's 12M inequality. The two terms' parts, the stated hypotheses and the
-- theorem.
example : ∀ Bbal Btr : Nat → Nat,
    wdC Bbal Btr = wdW + verifyW + gasMax + wdB Bbal Btr + calculateMemoryGasCost wdMem :=
  fun _ _ => rfl
example : ∀ Bbal Btr : Nat → Nat,
    wdR Bbal Btr = max ((Btr 68 + 62) / 63) ((Bbal 36 + 62) / 63) := fun _ _ => rfl
example : wdP = wdPreW + 100 + calculateMemoryGasCost wdMem := rfl
example : ∀ (K : List (Adr × ByteArray)) (Ct : ByteArray) (Bbal Btr : Nat → Nat),
    WCalleesDown K Ct Bbal Btr ↔
      (CalleeDownK K tokenAdr Ct true (SelIs balanceOfSel) Bbal ∧
        CalleeDownK K tokenAdr Ct false (SelIs transferSel) Btr) :=
  fun _ _ _ _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
example : WithdrawGasDown ↔
    ∀ {sevm : Sevm} {d post : Devm} {K : List (Adr × ByteArray)} {Ct : ByteArray}
      {Bbal Btr : Nat → Nat} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
      sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
      decide (sevm.benvStat.rules.isPrecomp 2) = true →
      decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
      d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
      Sevm.dataWord sevm 0 >>> 224 = withdrawSel →
      WCallees K Ct Bbal Btr → WCalleesDown K Ct Bbal Btr → CodesAt K d.state →
      d.gasLeft ≤ post.gasLeft + wdC Bbal Btr →
      AtVerifier exc wdMem wdPreW →
      wdC Bbal Btr + wdR Bbal Btr ≤ g →
      wdP + (64 * gasMax + 62) / 63 ≤ g →
      ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
        post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g :=
  Iff.rfl
example :
    21000 + 16 * 16644 + (wdW + verifyW + gasMax + (100000 + 2 * 2537) +
        calculateMemoryGasCost wdMem) + (100000 + 62) / 63 = 11553533 ∧
      21000 + 16 * 16644 + wdP + (64 * gasMax + 62) / 63 = 11564270 := wd_fit
example : WithdrawGasDown → ∀ {sevm : Sevm} {d post : Devm} {K : List (Adr × ByteArray)}
    {Ct : ByteArray} {Bbal Btr : Nat → Nat} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = withdrawSel →
    WCallees K Ct Bbal Btr → WCalleesDown K Ct Bbal Btr → CodesAt K d.state →
    Bbal 36 ≤ 2537 → Btr 68 ≤ 100000 →
    sevm.data.length ≤ 16644 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) :=
  @withdraw_fits

end Blanc.Lift.BrainChain.SlhAcct

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

-- SlhCallee: the token's budgets from its pinned runtime, over every storage state. Every
-- balanceOf message (static or not) to the token's code leaves at least its gas less 2,546 and
-- returns at most 32 bytes; approve 24,334 and 100; transfer 29,640 and 100; transferFrom 35,037
-- and 100 (the TaskBoard's call).
example : ∀ (K : List (Adr × ByteArray)) (st : Bool),
    CalleeGasK K tokenAdr SlhTokLift.code st (SelIs balanceOfSel) (fun _ => 2546) := tok_balGas
example : ∀ (K : List (Adr × ByteArray)) (st : Bool),
    CalleeOutK K tokenAdr SlhTokLift.code st (SelIs balanceOfSel) 32 := tok_balOut
example : ∀ K : List (Adr × ByteArray),
    CalleeGasK K tokenAdr SlhTokLift.code false (SelIs approveSel) (fun _ => 24334) := tok_apprGas
example : ∀ K : List (Adr × ByteArray),
    CalleeOutK K tokenAdr SlhTokLift.code false (SelIs approveSel) 100 := tok_apprOut
example : ∀ K : List (Adr × ByteArray),
    CalleeGasK K tokenAdr SlhTokLift.code false (SelIs transferSel) (fun _ => 29640) := tok_trGas
example : ∀ K : List (Adr × ByteArray),
    CalleeOutK K tokenAdr SlhTokLift.code false (SelIs transferSel) 100 := tok_trOut

-- SlhCallee: the TaskBoard's post from its pinned runtime, over every storage state. For n bytes
-- of data the budget is brdBudget n = 264,402 + 259 a word of the URI's bound (n less the 0xa4-byte
-- head) + the memory the walk allows (at least 40 words); 265,043 at the 228 bytes a URI of up to
-- 64 bytes gives. Every post message the account can send (selector, URI offset 0x80) to the
-- board's code, with the token's and the board's runtimes at their addresses, leaves at least its
-- gas less that budget and returns at most 100 bytes.
example : ∀ n, brdBudget n = 264402 + 259 * ((brdLm n + 31) / 32) + memW (brdW n) := fun _ => rfl
example : ∀ n, brdLm n = n - 0xa4 := fun _ => rfl
example : ∀ n, brdW n = max 40 ((0x420 + brdLm n + 31) / 32) := fun _ => rfl
example : ∀ W, memW W = calculateMemoryGasCost (32 * W) := fun _ => rfl
example : brdBudget 228 = 265043 := brdBudget_228
example : brdK = [(tokenAdr, SlhTokLift.code), (boardAdr, SlhBrdLift.code)] := rfl
example : SlhBrdLift.code = SlhBrd.code := rfl
example : SlhTokLift.code = SlhTok.code := rfl
example : ∀ (K : List (Adr × ByteArray)), (tokenAdr, SlhTokLift.code) ∈ K →
    (boardAdr, SlhBrdLift.code) ∈ K →
    CalleeGasK K boardAdr SlhBrdLift.code false BoardPostData brdBudget := brd_postGas
example : ∀ (K : List (Adr × ByteArray)), (tokenAdr, SlhTokLift.code) ∈ K →
    (boardAdr, SlhBrdLift.code) ∈ K →
    CalleeOutK K boardAdr SlhBrdLift.code false BoardPostData 100 := brd_postOut

-- SlhCallee: Callees, proved. With both runtimes in the world, Callees holds at balanceOf 2,546,
-- approve 24,334 and the board's brdBudget: no budget hypothesis is left.
example : ∀ {K : List (Adr × ByteArray)}, NonEmptyK K → (tokenAdr, SlhTokLift.code) ∈ K →
    (boardAdr, SlhBrdLift.code) ∈ K →
    Callees K SlhTokLift.code SlhBrdLift.code (fun _ => 2546) (fun _ => 24334) brdBudget :=
  @callees_proved
example : ∀ {K : List (Adr × ByteArray)}, NonEmptyK K → (tokenAdr, SlhTokLift.code) ∈ K →
    WCallees K SlhTokLift.code (fun _ => 2546) (fun _ => 29640) := @wcallees_tok

-- SlhCallee: the post's first term on the proved budgets, for URIs of up to two words, at the
-- 3,300-step cap: at least 25,000 under 12M (11,974,512 at two words, 25,488 under).
example : ∀ w, w < 3 →
    21000 + 16 * (16836 + 32 * w) + (192045 + 9 * w) + verifyW + gasMax +
        (6 * 24334 + 2 * 2546 + brdBudget (0xa4 + w * 32)) +
        calculateMemoryGasCost (0x46a0 + w * 32) + (brdBudget (0xa4 + w * 32) + 62) / 63 + 25000 ≤
      12000000 := fit_first_proved
example :
    21000 + 16 * (16836 + 32 * 2) + (192045 + 9 * 2) + verifyW + gasMax +
        (6 * 24334 + 2 * 2546 + brdBudget (0xa4 + 2 * 32)) +
        calculateMemoryGasCost (0x46a0 + 2 * 32) + (brdBudget (0xa4 + 2 * 32) + 62) / 63 =
      11974512 := fit_first_proved_2

-- SlhCallee: the post fits 12M on every callee's proved budget, given PostGasDown and CalleesDown,
-- for brief URIs of at most 64 bytes, with the token's and the TaskBoard's pinned runtimes at
-- tokenAdr and boardAdr.
example : PostGasDown → ∀ {sevm : Sevm} {d post : Devm} {L : Nat} {K : List (Adr × ByteArray)}
    {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = postSel → (uriLen sevm).toNat = L → L ≤ 64 →
    NonEmptyK K → (tokenAdr, SlhTokLift.code) ∈ K → (boardAdr, SlhBrdLift.code) ∈ K →
    CalleesDown K SlhTokLift.code SlhBrdLift.code (fun _ => 2546) (fun _ => 24334) brdBudget →
    CodesAt K d.state →
    sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32) → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) :=
  @postTask_fits_proved

-- SlhCallee: authorize gas consumed including intrinsic gas.
example : ∀ {sevm : Sevm} {d post : Devm} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = authorizeSel →
    sevm.data.length ≤ 16772 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    d.gasLeft + I ≤ post.gasLeft + 11658873 :=
  @authorize_spent

-- SlhCallee: revoke gas consumed including intrinsic gas.
example : ∀ {sevm : Sevm} {d post : Devm} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeSel →
    sevm.data.length ≤ 16612 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    d.gasLeft + I ≤ post.gasLeft + 11464975 :=
  @revoke_spent

-- SlhCallee: revokeAll gas consumed including intrinsic gas.
example : ∀ {sevm : Sevm} {d post : Devm} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeAllSel →
    sevm.data.length ≤ 16580 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    d.gasLeft + I ≤ post.gasLeft + 11435796 :=
  @revokeAll_spent

-- SlhCallee: withdraw gas consumed including intrinsic gas.
example : ∀ {sevm : Sevm} {d post : Devm} {K : List (Adr × ByteArray)} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = withdrawSel →
    NonEmptyK K → (tokenAdr, SlhTokLift.code) ∈ K →
    CodesAt K d.state →
    sevm.data.length ≤ 16644 → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    d.gasLeft + I ≤ post.gasLeft + 11481603 :=
  @withdraw_spent

-- SlhCallee: postTask gas consumed including intrinsic gas.
example : ∀ {sevm : Sevm} {d post : Devm} {L : Nat} {K : List (Adr × ByteArray)} {I : Nat},
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty →
    d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = postSel →
    (uriLen sevm).toNat = L → L ≤ 64 →
    NonEmptyK K → (tokenAdr, SlhTokLift.code) ∈ K →
    (boardAdr, SlhBrdLift.code) ∈ K →
    CodesAt K d.state →
    sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32) → I ≤ 21000 + 16 * sevm.data.length →
    Exec 0 sevm d (.ok post) →
    d.gasLeft + I ≤ post.gasLeft + 11970304 :=
  @postTask_spent

end Blanc.Lift.BrainChain.SlhCallee
