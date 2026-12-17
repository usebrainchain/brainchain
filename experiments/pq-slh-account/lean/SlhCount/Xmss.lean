import Blanc.Lift.BrainChain.SlhCount.Helpers

/-!
# `_xmss`: the WOTS+ chains of one layer

`_xmss(signature, hashes, lengths, base, offset)` walks chain `c` (for `c < 51`) from start
`startWord L c`, the base-16 digit `50 - c` of the `lengths` word `L`, to 15, and then hashes
the chain ends and the authentication path with SHA-512 code, which makes no call.  Every run
of the compiled function takes exactly `xmssRest L 0 51` `STATICCALL` steps.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift

variable {sevm : Sevm}

/-- The start of chain `c`, as the loop computes it from the `lengths` word `L`. -/
def startWord (L : B256) (c : Nat) : B256 := Bytes.toB256 [15] &&& (L >>> (4 * (50 - c)))

/-- Calls the chain loop makes from chain `c`, for `k` more chains. -/
def xmssRest (L : B256) : Nat → Nat → Nat
  | _, 0 => 0
  | c, k + 1 => (15 - (startWord L c).toNat) + xmssRest L (c + 1) k

theorem call_chain (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm} {f : SFunc}
    {o : Outcome} {n : Nat} {t s v a sd r : B256} {S : List B256}
    (run : RunN prog sevm d (.callNext 93 f) o n) (hs : d.stack = t :: s :: v :: a :: sd :: r :: S)
    (hle : s.toNat ≤ 15) :
    ∃ d' w n', d'.stack = w :: S ∧ RunN prog sevm d' f o n' ∧ n = (15 - s.toNat) + n' := by
  obtain ⟨d₁, hs₁, ⟨D, Y, n₁, n₂, callee, hD, hY, rest, rfl⟩ | ⟨D, callee, -⟩⟩ :=
    rn_callE hsg run hs rfl rfl (by decide) (by decide) rfl
  · have h1 := chain_count hsg hs₁ hle callee
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hY
    refine ⟨D, w, n₂, ?_, rest, by omega⟩
    rw [hD]; rfl
  · exact (SFunc.RunP.not_halted_entry noHalt_ok (show 93 ∈ noHalt by decide) rfl callee.toRun
      rfl).elim

theorem mask32_right (x : B256) :
    (x &&& Bytes.toB256 [255, 255, 255, 255]).toNat = x.toNat % 2 ^ 32 := by
  rw [B256.toNat_and, show (Bytes.toB256 [255, 255, 255, 255]).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The shift the loop computes for chain `c`: `uint32(4 * uint32(50 - c))`. -/
theorem shift_toNat {chain : B256} (hc : chain.toNat ≤ 50) :
    (Bytes.toB256 [255, 255, 255, 255] &&&
      ((Bytes.toB256 [255, 255, 255, 255] &&&
          ((Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [50]) -
            (Bytes.toB256 [255, 255, 255, 255] &&& chain))) *
        (Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [4]) &&&
        Bytes.toB256 [255, 255, 255, 255])).toNat = 4 * (50 - chain.toNat) := by
  have h50 : (Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [50]).toNat = 50 := by decide
  have h4 : (Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [4]).toNat = 4 := by decide
  have hcm : (Bytes.toB256 [255, 255, 255, 255] &&& chain).toNat = chain.toNat := by
    rw [mask32_toNat]; omega
  have hsub : ((Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [50]) -
      (Bytes.toB256 [255, 255, 255, 255] &&& chain)).toNat = 50 - chain.toNat := by
    rw [sub_toNat_of_le (by rw [h50, hcm]; omega), h50, hcm]
  rw [mask32_toNat, mask32_right, B256.toNat_mul, mask32_toNat, hsub, h4]
  simp only [Nat.lo]
  omega

theorem startWord_le (L : B256) (c : Nat) : (startWord L c).toNat ≤ 15 := by
  unfold startWord
  rw [B256.toNat_and, show (Bytes.toB256 [15]).toNat = 15 by decide]
  exact Nat.and_le_left

theorem xmss_exit_bound : callBound (tableBound table) t_1e30_c99 = some 0 := by decide +kernel

theorem xmss_loop (hsg : sevm.benvStat.rules.stateGas = none) (L : B256) : ∀ (k : Nat) {d : Devm}
    {chain x1 x2 x3 x4 x5 x7 x8 x9 x10 : B256} {S : List B256} {o : Outcome} {n : Nat},
    chain.toNat + k = 51 →
    d.stack = chain :: x1 :: x2 :: x3 :: x4 :: x5 :: L :: x7 :: x8 :: x9 :: x10 :: S →
    RunN prog sevm d t_1d96_c99 o n → n = xmssRest L chain.toNat k := by
  intro k
  induction k with
  | zero =>
    intro d chain x1 x2 x3 x4 x5 x7 x8 x9 x10 S o n hk hs run
    rwalk
    rbranch
    · have := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [51]).toNat = 51 by decide] at this
      omega
    · have := run.le_callBound table_ok xmss_exit_bound
      simp only [xmssRest]
      omega
  | succ k ih =>
    intro d chain x1 x2 x3 x4 x5 x7 x8 x9 x10 S o n hk hs run
    rwalk
    rbranch
    · have hlt := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [51]).toNat = 51 by decide] at hlt
      have hc : chain.toNat ≤ 50 := by omega
      rwalk
      rcall0
      rwalk
      rcall0
      rwalk
      rsub32
      rwalk
      rmul32
      rwalk
      rw [shift_toNat hc] at hs
      have h' := call_chain hsg run hs (startWord_le L chain.toNat)
      clear run hs; (try clear d)
      obtain ⟨d, w, n', hs, run, rfl⟩ := h'
      rwalk
      rcall0
      rwalk
      rjump
      rwalk
      rjump
      have h1 : (Bytes.toB256 [1] + chain).toNat = chain.toNat + 1 := by
        rw [toNat_add_small] <;> rw [lit1] <;> omega
      have := ih (by omega) hs run
      rw [h1] at this
      rw [this]
      rfl
    · have := ge_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [51]).toNat = 51 by decide] at this
      omega

/-- **`_xmss` hashes `xmssRest L 0 51` times.**  From the entry at 0x1d6d with the `lengths`
word `L` third in its frame, every run takes exactly `xmssRest L 0 51` `STATICCALL` steps. -/
theorem xmss_count (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm}
    {off base L hsh sl so r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = off :: base :: L :: hsh :: sl :: so :: r :: S)
    (run : RunN prog sevm d t_1d6d_c91 o n) : n = xmssRest L 0 51 := by
  rwalk_to t_1d96_c91
  rw [show t_1d96_c91 = t_1d96_c99 from rfl] at run
  have := xmss_loop hsg L 51 (by rw [show (Bytes.toB256 []).toNat = 0 by decide]) hs run
  rw [show (Bytes.toB256 []).toNat = 0 by decide] at this
  exact this

end Blanc.Lift.BrainChain.SlhCount
