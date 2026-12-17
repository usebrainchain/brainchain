import Blanc.Lift.BrainChain.SlhGas.Mem
import Blanc.Lift.BrainChain.SlhCount.Chain

/-!
# `_chain`: the gas of a WOTS chain

`_chain(seed, adrs, value, start)` hashes once for each step from `start` up to 15.  Every step
costs exactly 325 adjusted gas (`adj`, gas left plus the price of the memory so far): 208 for the
`STATICCALL` to SHA-256 on its 110-byte input (100 warm access, `60 + 12 × 4` precompile) and
117 for the instructions around it.  Leaving the loop costs 85.  It lays its 110-byte input
at the free pointer and takes the hash back just above it, so the memory below the free pointer
is the caller's, unchanged.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm} {lo : Nat} {img0 : Bytes}

set_option maxHeartbeats 2000000

theorem shaCost_110 : shaCost (Bytes.toB256 [110]).toNat = 108 := by
  rw [show (Bytes.toB256 [110]).toNat = 110 by decide]
  rfl

/-- The loop at 0x2341: `step` on top, `15 - step` hashes to go, each 325 adjusted gas.  Its
stores (the step byte at `x1 + 0x55`, the hash at `x1 + 0x56`) lie at or above `x1`. -/
theorem chain_loop_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) : ∀ (k : Nat) {d : Devm}
    {step x1 x2 x3 x4 x5 x6 x7 x8 : B256} {S : List B256} {o : Outcome},
    15 - step.toNat = k → step.toNat ≤ 15 → x1.toNat + 0x80 ≤ memCap → lo ≤ x1.toNat →
    d.stack = step :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: S → Ready d →
    Fr lo img0 d.memory → RunX prog sevm d t_2341_c101 o →
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + (85 + 325 * k) := by
  intro k
  induction k with
  | zero =>
    intro d step x1 x2 x3 x4 x5 x6 x7 x8 S o hk hle hx hlo hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have := lt_of_iszero_lt hw
      rw [lit15] at this
      omega
    · fwalk
      fret
      exact ⟨D, _, rfl, hD, hr, ⟨img, hm, hkp⟩, by omega⟩
  | succ k ih =>
    intro d step x1 x2 x3 x4 x5 x6 x7 x8 S o hk hle hx hlo hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [lit15] at hlt
      fwalk
      have h' := fs_sha (by decide) hpre hfork run hs hr hm hkp (by addr_tac)
      clear run hs hr hm hkp
      obtain ⟨d, w, hs, hok, hr, run⟩ := h'
      by_cases hw0 : w = 0
      · subst hw0
        clear hg
        have hg : adj d = adj d + 0 := rfl
        xwalk
        xbranch
        · xdead
        · exact absurd rfl hw
      · obtain ⟨hc, img, hm, hkp⟩ := hok hw0
        clear hok
        xfin
        fwalk
        fbranch
        · exact absurd hw hw0
        · fwalk
          fbranch
          · xdead
          · fwalk
            fjump
            rw [shaCost_110] at hg
            have h1 : (Bytes.toB256 [1] + step).toNat = step.toNat + 1 := by
              rw [toNat_add_small] <;> rw [lit1] <;> omega
            obtain ⟨D, w', ho, hD, hrD, hFD, hgD⟩ :=
              ih (by omega) (by omega) hx hlo hs hr ⟨img, hm, hkp⟩ run
            refine ⟨D, w', ho, hD, hrD, hFD, ?_⟩
            rw [hg, hgD, Nat.mul_succ]
            omega
    · have := ge_of_iszero_lt hw
      rw [lit15] at this
      omega

/-- The adjusted gas of one `_chain` call from `start`: 70 when there is nothing to hash, else
424 plus 325 per hash. -/
def chainGas (start : Nat) : Nat := if start = 15 then 70 else 424 + 325 * (15 - start)

/-- **`_chain` costs exactly `chainGas start`.**  From the entry at 0x228b with `start ≤ 15` on
top of its frame, in a ready frame with the free pointer `fp` at 0x40, every run returns one
word, still ready, having lowered `adj` by exactly `chainGas start`; it writes only at `fp` and
above, so every byte below `fp` is as it was. -/
theorem chain_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm}
    {s v a sd r fp : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = s :: v :: a :: sd :: r :: S) (hle : s.toNat ≤ 15) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (hfp : fp.toNat + 0x80 ≤ memCap)
    (run : RunX prog sevm d t_228b_c93 o) (ha : a.toNat + 0xc0 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ Fr fp.toNat img D.memory ∧
      adj d = adj D + chainGas s.toNat := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 fp.toNat img img := Keep.refl _ _ _
  have hlo : fp.toNat ≤ fp.toNat := Nat.le_refl _
  fwalk
  fbranch
  · have h0 := congrArg B256.toNat hw
    have hmk := mask32_toNat s
    rw [sub_toNat_of_le (by rw [hmk, lit15]; omega), hmk, lit15] at h0
    fwalk
    fjump
    fwalk
    fret
    simp only [B256.toNat_zero] at h0
    have h15 : s.toNat = 15 := by omega
    refine ⟨D, _, rfl, hD, hr, ⟨_, hm, hkp⟩, ?_⟩
    simp only [chainGas, h15, ↓reduceIte]
    omega
  · fwalk
    fjump
    fwalk
    rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
    fwalk_to t_2341_c98
    rw [show t_2341_c98 = t_2341_c101 from rfl] at run
    obtain ⟨D, w', rfl, hD, hrD, hFD, hgD⟩ :=
      chain_loop_gas hpre hfork _ rfl hle hfp hlo hs hr ⟨_, hm, hkp⟩ run
    refine ⟨D, w', rfl, hD, hrD, hFD, ?_⟩
    have hne : s.toNat ≠ 15 := by
      intro h15
      apply hw
      have hmk := mask32_toNat s
      have e : (Bytes.toB256 [15] - (Bytes.toB256 [255, 255, 255, 255] &&& s)).toNat = 0 := by
        rw [sub_toNat_of_le (by rw [hmk, lit15]; omega), hmk, lit15]
        omega
      exact B256.toNat_inj _ _ (e.trans B256.toNat_zero.symm)
    simp only [chainGas, hne, ↓reduceIte]
    omega

end Blanc.Lift.BrainChain.SlhGas
