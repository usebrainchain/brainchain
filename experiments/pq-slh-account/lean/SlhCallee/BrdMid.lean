import Blanc.Lift.BrainChain.SlhCallee.BrdTail

/-!
# The middle of the board's `post`

From the guard's release of the entry check to the first `balanceOf` (`brd_s5`): the task's record
written field by field, then the poster's and the board's counters. Each slot's first write in a block is charged 20,000 against the potential
of `Ledger`; later writes to a slot the walk has already loaded cost 100.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct
  Blanc.Lift.BrainChain.SlhBrdLift

variable {sevm : Sevm} {d : Devm} {o : OutE} {I : Devm → Prop} {img : Bytes}

set_option hygiene false in
/-- Hands the walk at 0x052d to `brd_s5`: the free pointer at 0x1e0, the warm keys down to the
guard's. -/
macro "cs5" : tactic => `(tactic| (
  try dsimp only at run
  rw [show Bytes.toB256 [128] + Bytes.toB256 [1, 32] + Bytes.toB256 [64] = Bytes.toB256 [1, 224] by
    decide +kernel] at hfp
  try cforgetZ (Bytes.toB256 [1, 224])
  exact brd_s5 hfork hcode hst htgt hW hL hWL (by omega) hs
    ⟨⟨⟨hI.1.1.1, fun k hk => hI.1.1.2 k (by simp at hk ⊢; simp [hk])⟩, valS_nil d⟩, hI.2⟩
    hm hfp hz6 ho hg run))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The board from 0x0431 to its return**: at most `K0 + 98,304 + 259` per word of the URI,
plus memory. -/
theorem brd_s4 {a B W p K0 : Nat} {T fee amt dl sp x L c1 : B256}
    (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hst : sevm.isStatic = false)
    (htgt : sevm.currentTarget = boardAdr)
    (hW : 40 ≤ W) (hL : L.toNat ≤ 2 ^ 64) (hWL : 0x420 + L.toNat ≤ 32 * W)
    (hB : K0 + 98304 + 259 * ((L.toNat + 31) / 32) + memW W ≤ B)
    (hs : d.stack = [Bytes.toB256 [128], fee, Bytes.toB256 [128] + Bytes.toB256 [32],
      Bytes.toB256 [255, 255], Bytes.toB256 [4, 111], Bytes.toB256 [128] + Bytes.toB256 [64],
      Bytes.toB256 [255, 255], T + Bytes.toB256 [7], Bytes.toB256 [4, 139],
      Bytes.toB256 [128] + Bytes.toB256 [160],
      Bytes.toB256 [1] <<< (Bytes.toB256 [64]).toNat - Bytes.toB256 [1], Bytes.toB256 [8],
      Bytes.toB256 [1] <<< (Bytes.toB256 [64]).toNat - Bytes.toB256 [1],
      Bytes.toB256 [128] + Bytes.toB256 [192],
      Bytes.toB256 [1] <<< (Bytes.toB256 [64]).toNat - Bytes.toB256 [1], Bytes.toB256 [4, 196],
      Bytes.toB256 [128] + Bytes.toB256 [224],
      Bytes.toB256 [1] <<< (Bytes.toB256 [64]).toNat - Bytes.toB256 [1], T,
      Bytes.toB256 [4, 236], sp, x, amt, dl, L, c1, Bytes.toB256 []])
    (hI : (AccS sevm brdK [T + Bytes.toB256 [7], 0] d ∧ ValS sevm [] d) ∧
      Pot sevm (T + Bytes.toB256 [7]) ((0 : B256) ||| Bytes.toB256 [1] <<< 160 - Bytes.toB256 [1]) d ≤ p)
    (hm : AMem W d.memory img) (hfp : ImgWord img 64 (Bytes.toB256 [128] + Bytes.toB256 [1, 32]))
    (hz6 : ImgWord img 96 0) (ho : d.output = []) (hg : a + p ≤ adj d + K0)
    (run : RunE brdProg sevm d t_0431_c2 o) : Goal a B 100 (fun _ => False) o := by
  have hbit : True := trivial
  have hP := potFn_pot (sevm := sevm) (T + Bytes.toB256 [7])
    ((0 : B256) ||| Bytes.toB256 [1] <<< 160 - Bytes.toB256 [1])
  cpack
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalkBm
  csloadw
  caddk
  cwalkBm
  cfw ((Bytes.toB256 [1] <<< 48 - Bytes.toB256 [1]) <<< 160)
  ccallw (brd_f138 hfork hcode hst (jt (by decide +kernel)) (by croom) (by cbits; cboolh) (by awtac))
  cwalkBm
  cclose
  csload
  caddk
  cwalkBm
  cfw1 (Bytes.toB256 [1] <<< 64 - Bytes.toB256 [1])
  cwalkBm
  csloadw
  caddk
  cwalkBm
  cfw (Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] <<< 64)
  ccallw (brd_f139 hfork hcode hst (jt (by decide +kernel)) (by croom) (by cbits; cboolh) (by awtac))
  cclose
  cwalkBm
  cbranch
  · cwalkBm
    csload
    caddk
    cwalkBm
    cforgetZ (Bytes.toB256 [128] + Bytes.toB256 [1, 32] + Bytes.toB256 [64])
    cbranch
    · cs5
    · cwalkBm
      ckec
      cwalkBm
      csload
      caddk
      cwalkBm
      cfw1 (Bytes.toB256 [1] <<< 64 - Bytes.toB256 [1])
      cwalkBm
      ckec
      cwalkBm
      csloadw
      caddk
      cwalkBm
      cfw (Bytes.toB256 [255, 255] <<< 64)
      cclose
      cwalkBm
      cjump
      cs5
  · exact absurd hw (by decide +kernel)

set_option hygiene false in
/-- Hands the walk at 0x0431 to `brd_s4`. -/
macro "cs4" : tactic => `(tactic| (
  try dsimp only at run
  try cforgetZ (Bytes.toB256 [128] + Bytes.toB256 [1, 32])
  exact brd_s4 hfork hcode hst htgt hW hL hWL (by omega) hs (inv_sub hI (by csubt)) hm hfp hz6 ho
    hg run))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The board from 0x031c to its return**: the record's fields, at most `K0 + 233,957 + 259`
per word of the URI, plus memory. -/
theorem brd_s3 {a B W p K0 : Nat} {cond amt dl sp r36 x L : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hst : sevm.isStatic = false)
    (htgt : sevm.currentTarget = boardAdr)
    (hW : 40 ≤ W) (hL : L.toNat ≤ 2 ^ 64) (hWL : 0x420 + L.toNat ≤ 32 * W)
    (hB : K0 + 233957 + 259 * ((L.toNat + 31) / 32) + memW W ≤ B)
    (hbit : ∀ j, 128 ≤ j → bit amt j = false)
    (hs : d.stack = [Bytes.toB256 [7, 85], cond, Bytes.toB256 [128] + Bytes.toB256 [192],
      Bytes.toB256 [128] + Bytes.toB256 [32], Bytes.toB256 [128] + Bytes.toB256 [64],
      Bytes.toB256 [128] + Bytes.toB256 [224], r36, Bytes.toB256 [128] + Bytes.toB256 [160], sp,
      x, amt, dl, L, Bytes.toB256 [128], Bytes.toB256 []])
    (hI : (AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p)
    (hm : AMem W d.memory img) (hfp : ImgWord img 64 (Bytes.toB256 [128] + Bytes.toB256 [1, 32]))
    (hz6 : ImgWord img 96 0) (ho : d.output = []) (hg : a + p ≤ adj d + K0)
    (run : RunE brdProg sevm d (t_031c_c1.branch t_0755_c1) o) : Goal a B 100 (fun _ => False) o := by
  have hP := potFn_psi (sevm := sevm)
  cpack
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cbranch
  · cwalkBm
    csload
    caddk
    cwalkBm
    cbranch
    · cwalkBm
      cpw
      cwalkBm
      ckec
      cwalkBm
      csload
      caddk
      cwalkBm
      cpw
      cwalkBm
      csload
      caddk
      cwalkBm
      cfw1 (Bytes.toB256 [1] <<< 192 - Bytes.toB256 [1])
      cwalkBm
      cother
      cwalkBm
      csloadw
      caddk
      cwalkBm
      cfw (Bytes.toB256 [255] <<< 192)
      cclose
      cwalkBm
      csload
      caddk
      cwalkBm
      cpw
      cwalkBm
      csload
      caddk
      cwalkBm
      csload
      caddk
      cwalkBm
      cfw1 (Bytes.toB256 [1] <<< 160 - Bytes.toB256 [1])
      cwalkBm
      csloadw
      caddk
      cwalkBm
      cbranch
      · iterate 2 cstep
        cs4
      · iterate 7 cstep
        cjump
        cs4
    · cwalkBm
      cout
  · cwalkBm
    cout

end Blanc.Lift.BrainChain.SlhCallee
