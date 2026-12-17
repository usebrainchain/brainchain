import Blanc.Lift.BrainChain.SlhCount.Fors
import Blanc.Lift.BrainChain.SlhCap.Arith

/-!
# `_layers`: the seven hypertree layers under the cap

`_layers` starts the running total at 0 and, for each of the seven layers, computes the layer's
`lengths` word `L = lengthsW root`, lets `_admit` add `layerSteps L` to the total (ending the
call with `false` once the total passes 3,300), and walks the layer's chains in `_xmss`.

`layers_count`: every run takes at most 3,300 `STATICCALL` steps; a run that returns has walked
exactly seven layers, each `layerSteps L` steps, given that a layer walks the steps the cap counts
(`hwalk`, the `_lengths` identity proved in `Lengths.lean`).
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCap

variable {sevm : Sevm}

/-- `_lengths` of the root word `M`, operand for operand as the compiled layer loop computes it. -/
def lengthsW (M : B256) : B256 :=
  let D := M >>> (Bytes.toB256 [64]).toNat
  let m1 := Bytes.toB256 [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 15, 15, 15]
  let m2 := Bytes.toB256 [255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255,
    0, 255, 0, 255, 0, 255]
  let m3 := Bytes.toB256 [255, 255, 0, 0, 255, 255, 0, 0, 255, 255, 0, 0, 255, 255, 0, 0, 255, 255, 0,
    0, 255, 255]
  let m4 := Bytes.toB256 [255, 255, 255, 255, 0, 0, 0, 0, 255, 255, 255, 255, 0, 0, 0, 0, 255, 255,
    255, 255]
  let m5 := Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255]
  let s1 := (D &&& m1) + (D >>> (Bytes.toB256 [4]).toNat &&& m1)
  let s2 := (s1 &&& m2) + (s1 >>> (Bytes.toB256 [8]).toNat &&& m2)
  let s3 := (s2 &&& m3) + (s2 >>> (Bytes.toB256 [16]).toNat &&& m3)
  let s4 := (s3 &&& m4) + (s3 >>> (Bytes.toB256 [32]).toNat &&& m4)
  let total := (s4 &&& m5) + (s4 >>> (Bytes.toB256 [64]).toNat &&& m5) +
    s4 >>> (Bytes.toB256 [128]).toNat
  D <<< (Bytes.toB256 [12]).toNat ||| Bytes.toB256 [2, 208] - total

theorem gt_of_iszero_gt {x y : B256} (h : B256.eqCheck (B256.gtCheck x y) 0 = 0) :
    y.toNat < x.toNat := by
  have h1 := eqCheck_eq_zero h
  unfold B256.gtCheck at h1
  split at h1
  · exact B256.lt_iff_toNat_lt_toNat.mp ‹_›
  · exact absurd rfl h1

theorem le_of_iszero_gt {x y : B256} (h : B256.eqCheck (B256.gtCheck x y) 0 ≠ 0) :
    x.toNat ≤ y.toNat := by
  have h1 := eqCheck_ne_zero h
  unfold B256.gtCheck at h1
  split at h1
  · exact absurd h1 (by decide)
  · exact Nat.not_lt.mp fun hlt => ‹¬ x > y› (B256.lt_iff_toNat_lt_toNat.mpr hlt)

theorem rn_halt {d : Devm} {l : Linst} {o : Outcome} {n : Nat}
    (run : RunN prog sevm d (.last l) o n) : n = 0 ∧ ∃ D, o = .halted D := by
  cases run with
  | last _ => exact ⟨rfl, _, rfl⟩

/-- `_admit(total, lengths)` at 0x1d34: it returns the new total `capWord L T` when that is at
most 3,300 and otherwise halts the frame; it makes no call. -/
theorem admit_spec {d : Devm} {L T R : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = L :: T :: R :: S) (run : RunN prog sevm d t_1d34_c90 o n) :
    n = 0 ∧ (((capWord L T).toNat ≤ 3300 ∧ ∃ D, o = .returned D ∧ D.stack = capWord L T :: S) ∨
      (3300 < (capWord L T).toNat ∧ ∃ D, o = .halted D)) := by
  rwalk
  rbranchTo
  · have := gt_of_iszero_gt hw
    rwalk
    obtain ⟨rfl, D, rfl⟩ := rn_halt run
    exact ⟨rfl, .inr ⟨this, D, rfl⟩⟩
  · have := le_of_iszero_gt hw
    rwalk
    obtain ⟨rfl, D, rfl, hD⟩ := rn_ret run hs
    exact ⟨rfl, .inl ⟨this, D, rfl, hD⟩⟩

theorem call_admit {d : Devm} {f : SFunc} {o : Outcome} {n : Nat} {t L T R : B256}
    {S : List B256} (run : RunN prog sevm d (.callNext 90 f) o n)
    (hs : d.stack = t :: L :: T :: R :: S) :
    (3300 < (capWord L T).toNat ∧ n = 0 ∧ ∃ D, o = .halted D) ∨
      ((capWord L T).toNat ≤ 3300 ∧ ∃ d', d'.stack = capWord L T :: S ∧ RunN prog sevm d' f o n) := by
  obtain ⟨d₁, hs₁, ⟨D, n₁, n₂, callee, rest, rfl⟩ | ⟨D, callee, rfl⟩⟩ := rn_call rfl run hs
  · obtain ⟨rfl, ⟨hle, D', hD, hst⟩ | ⟨-, D', hD⟩⟩ := admit_spec hs₁ callee
    · cases hD
      exact .inr ⟨hle, D, hst, by simpa using rest⟩
    · cases hD
  · obtain ⟨rfl, ⟨-, D', hD, -⟩ | ⟨hgt, -⟩⟩ := admit_spec hs₁ callee
    · cases hD
    · exact .inl ⟨hgt, rfl, D, rfl⟩

theorem call_xmss (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm} {f : SFunc}
    {o : Outcome} {n : Nat} {t off base L hsh sl so r : B256} {S : List B256}
    (run : RunN prog sevm d (.callNext 91 f) o n)
    (hs : d.stack = t :: off :: base :: L :: hsh :: sl :: so :: r :: S) :
    ∃ d' w n', d'.stack = w :: S ∧ RunN prog sevm d' f o n' ∧ n = xmssRest L 0 51 + n' := by
  obtain ⟨d₁, hs₁, ⟨D, Y, n₁, n₂, callee, hD, hY, rest, rfl⟩ | ⟨D, callee, -⟩⟩ :=
    rn_callE hsg run hs rfl rfl (by decide) (by decide) rfl
  · have h1 := xmss_count hsg hs₁ callee
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hY
    exact ⟨D, w, n₂, by rw [hD]; rfl, rest, by omega⟩
  · exact (SFunc.RunP.not_halted_entry noHalt_ok (show 91 ∈ noHalt by decide) rfl callee.toRun
      rfl).elim

/-- The loop at 0x686: `k` layers to go, running total `T ≤ 3300`.  Every run adds at most
`3300 - T` calls; a returning run walks `k` layers, each `layerSteps L` calls. -/
theorem layers_loop (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) : ∀ (k : Nat) {d : Devm}
    {layer T x lf tr root hsh sl so r : B256} {S : List B256} {o : Outcome} {n : Nat},
    layer.toNat + k = 7 → T.toNat ≤ 3300 →
    d.stack = layer :: T :: x :: lf :: tr :: root :: hsh :: sl :: so :: r :: S →
    RunN prog sevm d t_0686_c92 o n →
    T.toNat + n ≤ 3300 ∧ ∀ D, o = .returned D →
      ∃ Ls : List B256, Ls.length = k ∧ n = (Ls.map layerSteps).sum := by
  intro k
  induction k with
  | zero =>
    intro d layer T x lf tr root hsh sl so r S o n hk hT hs run
    rwalk
    rbranch
    · have := lt_of_iszero_lt hw
      rw [show (Bytes.toB256 [255] &&& layer).toNat = layer.toNat by
        rw [B256.toNat_and, show (Bytes.toB256 [255]).toNat = 2 ^ 8 - 1 by decide, Nat.and_comm,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)],
        show (Bytes.toB256 [7]).toNat = 7 by decide] at this
      omega
    · rwalk
      obtain ⟨rfl, D, rfl, -⟩ := rn_ret run hs
      exact ⟨by omega, fun _ _ => ⟨[], rfl, rfl⟩⟩
  | succ k ih =>
    intro d layer T x lf tr root hsh sl so r S o n hk hT hs run
    rwalk
    rbranch
    · rwalk
      rjump
      replace hs : d.stack = lengthsW root :: Bytes.toB256 [] :: layer :: T :: x :: lf :: tr :: root ::
          hsh :: sl :: so :: r :: S := hs
      rwalk
      rcases call_admit run hs with ⟨-, rfl, D, rfl⟩ | ⟨hle, h'⟩
      · exact ⟨by omega, fun _ h => by cases h⟩
      clear run hs; (try clear d)
      obtain ⟨d, hs, run⟩ := h'
      rwalk
      rcall0
      rwalk
      rcall0
      rwalk
      have h' := call_xmss hsg run hs
      clear run hs; (try clear d)
      obtain ⟨d, w, n', hs, run, rfl⟩ := h'
      rwalk
      rjump
      have hcw := capWord_toNat (lengthsW root) T hT
      have hlay : layer.toNat ≤ 6 := by omega
      have h1 : (Bytes.toB256 [1] + layer).toNat = layer.toNat + 1 := by
        rw [toNat_add_small] <;> rw [lit1] <;> omega
      obtain ⟨hrest, hret⟩ := ih (by rw [h1]; omega) (by omega) hs run
      rw [hwalk root]
      refine ⟨by omega, fun D hD => ?_⟩
      obtain ⟨Ls, hlen, hsum⟩ := hret D hD
      exact ⟨lengthsW root :: Ls, by simp [hlen], by simp [hsum]⟩
    · have := ge_of_iszero_lt hw
      rw [show (Bytes.toB256 [255] &&& layer).toNat = layer.toNat by
        rw [B256.toNat_and, show (Bytes.toB256 [255]).toNat = 2 ^ 8 - 1 by decide, Nat.and_comm,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)],
        show (Bytes.toB256 [7]).toNat = 7 by decide] at this
      omega

/-- **The running total starts at 0.**  A run of `_layers` from its entry at 0x682 is a run of
the loop at 0x686 with the layer counter and the running total both 0. -/
theorem layers_start {d : Devm} {a1 a2 a3 a4 a5 a6 r : B256} {S : List B256} {o : Outcome}
    {n : Nat} (hs : d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S)
    (run : RunN prog sevm d t_0682_c73 o n) :
    ∃ d', d'.stack = 0 :: 0 :: 0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S ∧
      RunN prog sevm d' t_0686_c92 o n := by
  rwalk_to t_0686_c73
  exact ⟨d, hs, run⟩

/-- **`_layers` stays under the cap.**  Every run from the entry at 0x682 takes at most 3,300
`STATICCALL` steps; a run that returns has walked all seven layers, each `layerSteps L` steps for
its `lengths` word `L`. -/
theorem layers_count (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) {d : Devm}
    {a1 a2 a3 a4 a5 a6 r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S)
    (run : RunN prog sevm d t_0682_c73 o n) :
    n ≤ 3300 ∧ ∀ D, o = .returned D →
      ∃ Ls : List B256, Ls.length = 7 ∧ n = (Ls.map layerSteps).sum := by
  obtain ⟨d', hs', run'⟩ := layers_start hs run
  have h := layers_loop hsg hwalk 7 (by decide) (by decide) hs' run'
  simpa [B256.toNat_zero] using h

end Blanc.Lift.BrainChain.SlhCount
