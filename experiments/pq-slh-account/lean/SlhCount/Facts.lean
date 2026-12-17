import Blanc.Lift.BrainChain.SlhCount.Tactic

/-!
# Word facts the walks use

Reading branch conditions as facts about natural numbers, and the literal words the code pushes.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc

theorem eqCheck_eq_zero {x y : B256} (h : B256.eqCheck x y = 0) : x ≠ y := by
  intro e; subst e; simp [B256.eqCheck] at h; exact absurd h (by decide)

theorem eqCheck_ne_zero {x y : B256} (h : B256.eqCheck x y ≠ 0) : x = y := by
  by_contra e; exact h (by simp [B256.eqCheck, e])

/-- `ISZERO (LT x y)` is zero: `x < y`. -/
theorem lt_of_iszero_lt {x y : B256} (h : B256.eqCheck (B256.ltCheck x y) 0 = 0) :
    x.toNat < y.toNat := by
  have h1 := eqCheck_eq_zero h
  unfold B256.ltCheck at h1
  split at h1
  · exact B256.lt_iff_toNat_lt_toNat.mp ‹_›
  · exact absurd rfl h1

/-- `ISZERO (LT x y)` is not zero: `y ≤ x`. -/
theorem ge_of_iszero_lt {x y : B256} (h : B256.eqCheck (B256.ltCheck x y) 0 ≠ 0) :
    y.toNat ≤ x.toNat := by
  have h1 := eqCheck_ne_zero h
  unfold B256.ltCheck at h1
  split at h1
  · exact absurd h1 (by decide)
  · exact Nat.not_lt.mp fun hlt => ‹¬ x < y› (B256.lt_iff_toNat_lt_toNat.mpr hlt)

theorem toNat_add_small {x y : B256} (h : x.toNat + y.toNat < 2 ^ 256) :
    (x + y).toNat = x.toNat + y.toNat :=
  B256.toNat_add_eq_of_nof x y h

end Blanc.Lift.BrainChain.SlhCount
