import Blanc.Lift.BrainChain.SlhCount.Facts

/-!
# `_chain`: one SHA-256 call per step

`_chain(seed, adrs, value, start)` hashes once for each step from `start` up to 15: from a start
word `s ≤ 15`, every run of the compiled function takes exactly `15 - s` `STATICCALL` steps.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift

variable {sevm : Sevm}

theorem lit15 : (Bytes.toB256 [15]).toNat = 15 := by decide
theorem lit1 : (Bytes.toB256 [1]).toNat = 1 := by decide

/-- The loop at 0x2341: `step` on top, `15 - step` calls to go. -/
theorem chain_loop (hsg : sevm.benvStat.rules.stateGas = none) : ∀ (k : Nat) {d : Devm}
    {step x1 x2 x3 x4 x5 x6 x7 x8 : B256} {S : List B256} {o : Outcome} {n : Nat},
    15 - step.toNat = k → step.toNat ≤ 15 →
    d.stack = step :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: S →
    RunN prog sevm d t_2341_c101 o n → n = k := by
  intro k
  induction k with
  | zero =>
    intro d step x1 x2 x3 x4 x5 x6 x7 x8 S o n hk hle hs run
    rwalk
    rbranch
    · have := lt_of_iszero_lt hw
      rw [lit15] at this
      omega
    · rwalk
      rret
      rfl
  | succ k ih =>
    intro d step x1 x2 x3 x4 x5 x6 x7 x8 S o n hk hle hs run
    rwalk
    rbranch
    · have hlt := lt_of_iszero_lt hw
      rw [lit15] at hlt
      rwalk
      rexec
      rwalk
      rbranch
      · rdead
      · rwalk
        rbranch
        · rdead
        · rwalk
          rjump
          have h1 : (Bytes.toB256 [1] + step).toNat = step.toNat + 1 := by
            rw [toNat_add_small] <;> rw [lit1] <;> omega
          have := ih (by omega) (by omega) hs run
          omega
    · have := ge_of_iszero_lt hw
      rw [lit15] at this
      omega

theorem mask32_toNat (x : B256) :
    (Bytes.toB256 [255, 255, 255, 255] &&& x).toNat = x.toNat % 2 ^ 32 := by
  rw [B256.toNat_and, show (Bytes.toB256 [255, 255, 255, 255]).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

theorem sub_toNat_of_le {x y : B256} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  B256.toNat_sub_eq_of_le x y (B256.le_of_toNat_le_toNat h)

/-- **`_chain` hashes `15 - start` times.**  From the entry at 0x228b with `start ≤ 15` on top
of its frame, every run takes exactly `15 - start` `STATICCALL` steps. -/
theorem chain_count (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm}
    {s v a sd r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = s :: v :: a :: sd :: r :: S) (hle : s.toNat ≤ 15)
    (run : RunN prog sevm d t_228b_c93 o n) : n = 15 - s.toNat := by
  rwalk
  rbranch
  · have h0 := congrArg B256.toNat hw
    have hm := mask32_toNat s
    rw [sub_toNat_of_le (by rw [hm, lit15]; omega), hm, lit15] at h0
    rwalk
    rjump
    rwalk
    rret
    simp only [B256.toNat_zero] at h0
    omega
  · rwalk
    rjump
    rwalk_to t_2341_c98
    rw [show t_2341_c98 = t_2341_c101 from rfl] at run
    exact chain_loop hsg _ rfl hle hs run

end Blanc.Lift.BrainChain.SlhCount
