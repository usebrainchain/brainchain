import Blanc.CommonProofs.MemImage

/-!
# The word the step cap compares, as a natural number

`_admit` in `SlhDsaSha2192sCapped` adds one hypertree layer's WOTS+ walk to the running total.
Its input word `L` carries the layer's WOTS+ checksum in its low 12 bits; the checksum's three
base-16 digits are the start positions of the three checksum chains.  The compiled code computes

  `capWord L T = 45 + (T + ((L &&& 0xfff) - ((L &&& 15) + ((15 &&& (L >>> 4)) + (15 &&& (L >>> 8))))))`

on 256-bit words, operand for operand (`Cap.lean` proves that from the bytes).  This file shows
that, for a running total `T ≤ 3300`, the word is `T + layerSteps L` with no wrap-around, and that
`layerSteps L` is always a multiple of 15.
-/

namespace Blanc.Lift.BrainChain.SlhCap

open Jaune Blanc

/-- Steps one layer adds: the checksum `c` plus 45 (three chains of 15) minus `c`'s three
base-16 digits, which is `c + Σ (15 - checksum digit)`. -/
def layerSteps (L : B256) : Nat :=
  L.toNat % 4096 + 45 - (L.toNat / 256 % 16 + L.toNat / 16 % 16 + L.toNat % 16)

/-- The word `_admit` compares with 3,300, in the compiled code's operand order. -/
def capWord (L T : B256) : B256 :=
  45 + (T + ((L &&& 0xfff) - ((L &&& 15) + ((15 &&& (L >>> (4 : Nat))) + (15 &&& (L >>> (8 : Nat)))))))

/-- The checksum's base-16 digits. -/
theorem digits (x : Nat) :
    x % 4096 = 256 * (x / 256 % 16) + 16 * (x / 16 % 16) + x % 16 := by
  have h1 : x % 4096 = x % 256 + 256 * (x / 256 % 16) := by
    rw [show (4096 : Nat) = 256 * 16 from rfl, Nat.mod_mul]
  have h2 : x % 256 = x % 16 + 16 * (x / 16 % 16) := by
    rw [show (256 : Nat) = 16 * 16 from rfl, Nat.mod_mul]
  omega

/-- Closed form: `c = 256 a + 16 b + e` adds `255 a + 15 b + 45` steps. -/
theorem layerSteps_eq (L : B256) :
    layerSteps L = 255 * (L.toNat / 256 % 16) + 15 * (L.toNat / 16 % 16) + 45 := by
  unfold layerSteps
  have h := digits L.toNat
  generalize L.toNat / 256 % 16 = a at *
  generalize L.toNat / 16 % 16 = b at *
  generalize L.toNat % 16 = e at *
  generalize L.toNat % 4096 = c at *
  omega

theorem low_shr4 (L : B256) : (L >>> (4 : Nat)).toNat % 16 = L.toNat / 16 % 16 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := L
  have e : B256.shiftRight ((a, b), (c, d)) 4 =
      ((a >>> 4, (a <<< 60) ||| (b >>> 4)),
        ((b <<< 60) ||| (c >>> 4), (0 : UInt64) ||| ((c <<< 60) ||| (d >>> 4)))) := rfl
  show (B256.shiftRight ((a, b), (c, d)) 4).toNat % 16 = B256.toNat ((a, b), (c, d)) / 16 % 16
  rw [e]
  simp only [B256.toNat, B128.toNat, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftRight, UInt64.toNat_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    ← Nat.shiftRight_eq_div_pow]
  by_cases hi : i < 4
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, Nat.zero_testBit]
    rcases i with _ | _ | _ | _ | i
    · simp
    · simp
    · simp
    · simp
    · exact absurd hi (by omega)
  · simp [hi]

theorem low_shr8 (L : B256) : (L >>> (8 : Nat)).toNat % 16 = L.toNat / 256 % 16 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := L
  have e : B256.shiftRight ((a, b), (c, d)) 8 =
      ((a >>> 8, (a <<< 56) ||| (b >>> 8)),
        ((b <<< 56) ||| (c >>> 8), (0 : UInt64) ||| ((c <<< 56) ||| (d >>> 8)))) := rfl
  show (B256.shiftRight ((a, b), (c, d)) 8).toNat % 16 = B256.toNat ((a, b), (c, d)) / 256 % 16
  rw [e]
  simp only [B256.toNat, B128.toNat, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftRight, UInt64.toNat_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (16 : Nat) = 2 ^ 4 from rfl, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow]
  by_cases hi : i < 4
  · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, Nat.zero_testBit]
    rcases i with _ | _ | _ | _ | i
    · simp
    · simp
    · simp
    · simp
    · exact absurd hi (by omega)
  · simp [hi]

theorem and15_left (x : B256) : ((15 : B256) &&& x).toNat = x.toNat % 16 := by
  rw [B256.toNat_and, show (15 : B256).toNat = 2 ^ 4 - 1 from rfl, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod]

theorem and15_right (x : B256) : (x &&& (15 : B256)).toNat = x.toNat % 16 := by
  rw [B256.toNat_and, show (15 : B256).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem andfff (x : B256) : (x &&& (0xfff : B256)).toNat = x.toNat % 4096 := by
  rw [B256.toNat_and, show (0xfff : B256).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- For a running total of at most 3,300 the compared word is the total plus the layer's steps,
with no wrap-around. -/
theorem capWord_toNat (L T : B256) (hT : T.toNat ≤ 3300) :
    (capWord L T).toNat = T.toNat + layerSteps L := by
  have hA : ((15 : B256) &&& (L >>> (8 : Nat))).toNat = L.toNat / 256 % 16 := by
    rw [and15_left, low_shr8]
  have hB : ((15 : B256) &&& (L >>> (4 : Nat))).toNat = L.toNat / 16 % 16 := by
    rw [and15_left, low_shr4]
  have hC := and15_right L
  have hc := andfff L
  have h2 : (2 : Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have hBA : (((15 : B256) &&& (L >>> (4 : Nat))) + ((15 : B256) &&& (L >>> (8 : Nat)))).toNat =
      L.toNat / 16 % 16 + L.toNat / 256 % 16 := by
    rw [B256.toNat_add_eq_of_nof, hA, hB]
    unfold B256.Nof
    omega
  have hD : ((L &&& (15 : B256)) + (((15 : B256) &&& (L >>> (4 : Nat))) +
      ((15 : B256) &&& (L >>> (8 : Nat))))).toNat =
      L.toNat % 16 + (L.toNat / 16 % 16 + L.toNat / 256 % 16) := by
    rw [B256.toNat_add_eq_of_nof, hBA, hC]
    unfold B256.Nof
    omega
  have hle : L.toNat % 16 + (L.toNat / 16 % 16 + L.toNat / 256 % 16) ≤ L.toNat % 4096 := by
    have h := digits L.toNat
    omega
  have hE : ((L &&& (0xfff : B256)) - ((L &&& (15 : B256)) + (((15 : B256) &&& (L >>> (4 : Nat))) +
      ((15 : B256) &&& (L >>> (8 : Nat)))))).toNat =
      L.toNat % 4096 - (L.toNat % 16 + (L.toNat / 16 % 16 + L.toNat / 256 % 16)) := by
    rw [B256.toNat_sub_eq_of_le, hD, hc]
    apply B256.le_of_toNat_le_toNat
    rw [hD, hc]
    exact hle
  have hd := digits L.toNat
  unfold capWord layerSteps
  rw [B256.toNat_add_eq_of_nof, B256.toNat_add_eq_of_nof, hE, show (45 : B256).toNat = 45 from rfl]
  · omega
  · unfold B256.Nof
    rw [hE]
    omega
  · unfold B256.Nof
    rw [B256.toNat_add_eq_of_nof, hE, show (45 : B256).toNat = 45 from rfl]
    · omega
    · unfold B256.Nof
      rw [hE]
      omega

/-- Every layer adds a multiple of 15 steps: `c - (digits of c)` is `255 a + 15 b`. -/
theorem layerSteps_mod (L : B256) : layerSteps L % 15 = 0 := by
  rw [layerSteps_eq]
  omega

/-- The checksum digits never exceed the checksum, so a layer adds at least 45 steps. -/
theorem layerSteps_ge (L : B256) : 45 ≤ layerSteps L := by
  rw [layerSteps_eq]
  omega

/-- A refused total is at least 3,315: totals move in multiples of 15. -/
theorem refused_total_ge {t : Nat} (ht : t % 15 = 0) (hover : 3300 < t) : 3315 ≤ t := by
  omega

end Blanc.Lift.BrainChain.SlhCap
