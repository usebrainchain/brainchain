import Blanc.Lift.BrainChain.SlhCallee.BrdMid

/-!
# The head of the board's `post`

The dispatch on the selector, the head's decoding with the URI at offset 0x80, the guard against
re-entry, and the deadline and reward checks, handing over to `brd_s3`. `brd_post` is the frame from
its first byte.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct
  Blanc.Lift.BrainChain.SlhBrdLift

variable {sevm : Sevm} {d : Devm} {o : OutE} {I : Devm → Prop} {img : Bytes}

set_option hygiene false in
/-- Hands the walk at 0x031c to `brd_s3`. -/
macro "cs3" : tactic => `(tactic| (
  try dsimp only at run
  try cforgetZ (Bytes.toB256 [128] + Bytes.toB256 [1, 32])
  exact brd_s3 hfork hcode hst htgt hW hLb.2 (by omega) (by omega) hbit hs (inv_sub hI (by csubt))
    hm hfp hz6 ho hg run))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The board from the URI's decoding to its return**: the guard, the deadline and reward
checks, then `brd_s3`; at most `K0 + 263,240 + 259` per word of the URI's bound `Lm`, plus memory. -/
theorem brd_s2 {a B W K0 Lm : Nat} {amt dl sp r36 : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hst : sevm.isStatic = false)
    (htgt : sevm.currentTarget = boardAdr)
    (hW : 40 ≤ W) (hWL : 0x420 + Lm ≤ 32 * W)
    (hB : K0 + 263240 + 259 * ((Lm + 31) / 32) + memW W ≤ B)
    (h80 : Sevm.dataWord sevm (Bytes.toB256 [100]) = Bytes.toB256 [128])
    (hn : sevm.data.length ≤ 0xa4 + Lm) (hbit : ∀ j, 128 ≤ j → bit amt j = false)
    (hs : d.stack = [Bytes.toB256 [46, 230], Bytes.toB256 [4] + Sevm.dataWord sevm (Bytes.toB256 [100]),
      Nat.toB256 (List.length sevm.data), Bytes.toB256 [2, 57], amt, dl, sp, r36, Bytes.toB256 []])
    (hm : AMem W d.memory (Bytes.writeAt [] (Bytes.toB256 [64]).toNat (Bytes.toB256 [128]).toBytes))
    (hI : AccS sevm brdK [] d) (ho : d.output = []) (hg : a ≤ adj d + K0)
    (run : RunE brdProg sevm d (SFunc.callNext 122 t_0239_c0) o) : Goal a B 100 (fun _ => False) o := by
  have hIs := invC_accS (sevm := sevm) (Kc := brdK) []
  have hfp : ImgWord (Bytes.writeAt [] (Bytes.toB256 [64]).toNat (Bytes.toB256 [128]).toBytes) 64
      (Bytes.toB256 [128]) := by unfold ImgWord; decide +kernel
  have hz6 : ImgWord (Bytes.writeAt [] (Bytes.toB256 [64]).toNat (Bytes.toB256 [128]).toBytes) 96 0 := by
    unfold ImgWord; decide +kernel
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  have h' := ec_call hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
    (fun hs hI hm ho run => brd_str (n := 100) hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm ho run)
  clear run hs hI hm ho
  rcases h' with hx | ⟨ex, rfl, hf⟩ | ⟨d₁, d, hc1, ⟨hs, hc, hI, hm, ho, hL1, hL2⟩, run⟩
  · cstop
  · exact goal_fine hg ⟨_, rfl, hf⟩ (by omega)
  replace hg := acc_call hg hc1 hc
  clear hc1 hc
  rw [h80] at hs hL1 hL2
  have hLb := str_len hL1 hL2 hn
  generalize Sevm.dataWord sevm (Bytes.toB256 [4] + Bytes.toB256 [128]) = L at hs hLb
  clear hL1 hL2
  -- the guard
  cwalk
  have h' := ec_call hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
    (fun hs hI hm ho run => brd_guard hfork hcode hst (jt (by decide +kernel)) (by croom) hs hIs hI
      (fun _ k h => accS_sload k h) (fun _ k v h => accS_sstore k v h) hm (by omega) ho run)
  clear run hs hI hm ho
  rcases h' with hx | ⟨ex, rfl, hf⟩ | ⟨d₁, d, hc1, ⟨hs, hc, hJ, hA, hm, ho⟩, run⟩
  · cstop
  · exact goal_fine hg ⟨_, rfl, hf⟩ (by omega)
  replace hg := acc_callP hg hc1 hc
  clear hc1 hc
  try simp only [Nat.reduceAdd] at hg
  generalize hp : Psi sevm d = p at hg
  have hI : (AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p :=
    ⟨⟨⟨hJ.1, fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; exact hA⟩, valS_nil d⟩, hp.le⟩
  clear hp hA hJ
  have hP := potFn_psi (sevm := sevm)
  cpack
  cwalk
  csload
  clear hwm
  cwalk
  cbranch
  · cwalk
    ccallp brd_f137 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
    cforgetZ (Bytes.toB256 [128] + Bytes.toB256 [1, 32])
    cwalk
    csload
    clear hwm
    cwalkm
    csload
    clear hwm
    cwalkm
    cforgetZ (Bytes.toB256 [128] + Bytes.toB256 [1, 32])
    cbranch
    · cwalkBm
      ccallp brd_f108 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
      cwalkBm
      cbranch
      · cwalkBm
        cs3
      · cwalkBm
        cread
        cwalkBm
        ccallp brd_f108 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
        cwalkBm
        cjump
        cwalkBm
        cs3
    · cwalkm
      cout
  · cwalkm
    cout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The board's frame on a `post` message**: from the empty frame to its end, at most 264,402 +
259 per word of the URI's bound `Lm`, plus memory, whatever the storage holds. -/
theorem brd_post {a B W Lm : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hst : sevm.isStatic = false)
    (htgt : sevm.currentTarget = boardAdr)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postW)
    (h80 : Sevm.dataWord sevm (Bytes.toB256 [100]) = Bytes.toB256 [128])
    (hn : sevm.data.length ≤ 0xa4 + Lm)
    (hW : 40 ≤ W) (hWL : 0x420 + Lm ≤ 32 * W)
    (hB : 264402 + 259 * ((Lm + 31) / 32) + memW W ≤ B)
    (hm : AMem W d.memory []) (hs : d.stack = []) (hI : AccS sevm brdK [] d) (ho : d.output = [])
    (hg : a ≤ adj d + 0)
    (run : RunE brdProg sevm d t_0000_c0 o) : Goal a B 100 (fun _ => False) o := by
  have hIs := invC_accS (sevm := sevm) (Kc := brdK) []
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cstore
  cwalk
  cbranch
  · cwalk
    exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by omega) (by simp [litToNat])
  cwalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = postW := hsel
  rw [e] at hs
  clear e
  cwalk
  cbranch <;> (try exact absurd hw (by decide +kernel))
  clear hw
  iterate 39 (cwalk; (cbranchTo <;> (try exact absurd hw (by decide +kernel))); clear hw)
  cwalk
  cbranch
  · exact absurd hw (by decide +kernel)
  clear hw
  cwalk
  cbranchTo
  swap
  · cwalk; cout
  cwalk
  cbranchTo
  swap
  · cwalk; cout
  cwalk
  cbranchTo
  swap
  · cwalk; cout
  cwalk
  cbranchTo
  swap
  · cwalk; cout
  cwalk
  cbranchTo
  swap
  · cwalk; cout
  cwalk
  exact brd_s2 hfork hcode hst htgt hW hWL (by omega) h80 hn
    (fun j hj => by simp (disch := omega) only [bit_and, litToNat, bit_mask, Bool.and_eq_false_iff]; right; simp; omega)
    hs hm hI ho hg run

end Blanc.Lift.BrainChain.SlhCallee
