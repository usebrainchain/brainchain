import Blanc.Lift.BrainChain.SlhCount.Top
import Blanc.Lift.BrainChain.SlhCount.Lengths

/-!
# At most 3,317 SHA-256 calls

Every successful execution of the verifier's runtime spawns at most 3,317 child frames: the 17
`_f` calls of the FORS tree and at most 3,300 WOTS+ chain steps, each one `STATICCALL` to the
SHA-256 precompile.  Nothing else in the code is a call-family instruction (`table` and the
walks of the files before this one), so this bounds the calls to the SHA-256 precompile.

The bound rests on the walk the code takes through `_fors` and `_layers`, on the cap in `_admit`,
and on `walkSteps_lengthsWord`: the steps a layer walks are the steps `_admit` counts.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCap

theorem lengthsW_eq (M : B256) : lengthsW M = lengthsWord M := rfl

theorem startWord_toNat (L : B256) (c : Nat) : (startWord L c).toNat = startNibble L c := by
  unfold startWord startNibble
  rw [B256.toNat_and, show (Bytes.toB256 [15]).toNat = 2 ^ 4 - 1 by decide, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, toNat_shiftRight, Nat.pow_mul]

theorem xmssRest_eq (L : B256) : ∀ (k c : Nat),
    xmssRest L c k = ((List.range k).map fun i => 15 - startNibble L (c + i)).sum
  | 0, c => rfl
  | k + 1, c => by
    rw [xmssRest, xmssRest_eq L k (c + 1), List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, startWord_toNat, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 2
    omega

/-- **The steps a layer walks are the steps the cap counts.**  For every root word `M`, `_xmss`
on the `lengths` word of `M` makes exactly `layerSteps` calls, the count `_admit` adds. -/
theorem xmss_walks_counted (M : B256) :
    xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M) := by
  rw [xmssRest_eq, lengthsW_eq, ← walkSteps_lengthsWord]
  unfold walkSteps
  simp only [Nat.zero_add]

/-- **`_layers` stays under the cap**, with all seven layers walked on a returning run. -/
theorem layers_bound {sevm : Sevm} (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm}
    {a1 a2 a3 a4 a5 a6 r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S)
    (run : RunN prog sevm d t_0682_c73 o n) :
    n ≤ 3300 ∧ ∀ D, o = .returned D →
      ∃ Ls : List B256, Ls.length = 7 ∧ n = (Ls.map layerSteps).sum :=
  layers_count hsg xmss_walks_counted hs run

/-- **At most 3,317 calls.**  Every successful execution of the verifier's 19,911-byte runtime,
on a fork without state gas, spawns at most 3,317 child frames. -/
theorem verifier_calls_le {sevm : Sevm} {pre post : Devm} (hcode : sevm.code = SlhCap.code)
    (hsg : sevm.benvStat.rules.stateGas = none) (exc : Exec 0 sevm pre (.ok post)) :
    exc.frameSpawns ≤ 3317 := by
  obtain ⟨n, hle, run⟩ := frameSpawns_le_runN cert_check hcode hsg exc
  exact hle.trans (dispatch_count hsg xmss_walks_counted rfl run)

end Blanc.Lift.BrainChain.SlhCount
