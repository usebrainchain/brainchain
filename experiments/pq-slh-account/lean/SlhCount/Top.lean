import Blanc.Lift.BrainChain.SlhCount.Layers

/-!
# The verifier's entry points

`_run` (0xff) hashes the message with SHA-512 code, then calls `_fors` (at most 17 calls) and
`_layers` (at most 3,300).  `verifyDigest` (0xab) calls `_run` once on its accepted path, and
the dispatcher at pc 0 reaches `verifyDigest` or a constant getter, which makes no call.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCap

variable {sevm : Sevm}

theorem call_fors (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm} {f : SFunc}
    {o : Outcome} {n : Nat} {t a1 a2 a3 a4 a5 r : B256} {S : List B256}
    (run : RunN prog sevm d (.callNext 72 f) o n)
    (hs : d.stack = t :: a1 :: a2 :: a3 :: a4 :: a5 :: r :: S) :
    ∃ d' w n', d'.stack = w :: S ∧ RunN prog sevm d' f o n' ∧ n' ≤ n ∧ n ≤ 17 + n' := by
  obtain ⟨d₁, hs₁, ⟨D, Y, n₁, n₂, callee, hD, hY, rest, rfl⟩ | ⟨D, callee, -⟩⟩ :=
    rn_callE hsg run hs rfl rfl (by decide) (by decide) rfl
  · have h1 := fors_count hsg hs₁ callee
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hY
    exact ⟨D, w, n₂, by rw [hD]; rfl, rest, by omega, by omega⟩
  · exact (SFunc.RunP.not_halted_entry noHalt_ok (show 72 ∈ noHalt by decide) rfl callee.toRun
      rfl).elim

theorem call_layers (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) {d : Devm} {f : SFunc}
    {o : Outcome} {n : Nat} {t a1 a2 a3 a4 a5 a6 r : B256} {S : List B256}
    (run : RunN prog sevm d (.callNext 73 f) o n)
    (hs : d.stack = t :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S) :
    (∃ d' w n', d'.stack = w :: S ∧ RunN prog sevm d' f o n' ∧ n' ≤ n ∧ n ≤ 3300 + n') ∨
      (n ≤ 3300 ∧ ∃ D, o = .halted D) := by
  obtain ⟨d₁, hs₁, ⟨D, Y, n₁, n₂, callee, hD, hY, rest, rfl⟩ | ⟨D, callee, rfl⟩⟩ :=
    rn_callE hsg run hs rfl rfl (by decide) (by decide) rfl
  · have h1 := (layers_count hsg hwalk hs₁ callee).1
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hY
    exact .inl ⟨D, w, n₂, by rw [hD]; rfl, rest, by omega, by omega⟩
  · exact .inr ⟨(layers_count hsg hwalk hs₁ callee).1, D, rfl⟩

theorem run_tail_bound : callBound (tableBound table) t_0344_c52 = some 0 := by decide +kernel

theorem run_count (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) {d : Devm}
    {a1 a2 a3 a4 a5 r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: r :: S)
    (run : RunN prog sevm d t_00ff_c23 o n) : n ≤ 3317 := by
  rauto
  have h' := call_fors hsg run hs
  clear run hs; (try clear d)
  obtain ⟨d, w, n', hs, run, hn1, hn2⟩ := h'
  rauto
  rcases call_layers hsg hwalk run hs with ⟨d', w', n'', hs', run', hn3, hn4⟩ | ⟨hn3, -⟩
  · have := run'.le_callBound table_ok run_tail_bound
    omega
  · omega

theorem call_run (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) {d : Devm} {f : SFunc}
    {o : Outcome} {n : Nat} {t a1 a2 a3 a4 a5 r : B256} {S : List B256}
    (run : RunN prog sevm d (.callNext 23 f) o n)
    (hs : d.stack = t :: a1 :: a2 :: a3 :: a4 :: a5 :: r :: S) :
    (∃ d' w n', d'.stack = w :: S ∧ RunN prog sevm d' f o n' ∧ n' ≤ n ∧ n ≤ 3317 + n') ∨
      (n ≤ 3317 ∧ ∃ D, o = .halted D) := by
  obtain ⟨d₁, hs₁, ⟨D, Y, n₁, n₂, callee, hD, hY, rest, rfl⟩ | ⟨D, callee, rfl⟩⟩ :=
    rn_callE hsg run hs rfl rfl (by decide) (by decide) rfl
  · have h1 := run_count hsg hwalk hs₁ callee
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hY
    exact .inl ⟨D, w, n₂, by rw [hD]; rfl, rest, by omega, by omega⟩
  · exact .inr ⟨run_count hsg hwalk hs₁ callee, D, rfl⟩

theorem verify_tail_bound : callBound (tableBound table) t_00d7_c2 = some 0 := by
  decide +kernel

theorem verify_count (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) {d : Devm}
    {a1 a2 a3 a4 a5 r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: r :: S)
    (run : RunN prog sevm d t_00ab_c19 o n) : n ≤ 3317 := by
  rauto
  rbranchTo
  all_goals (rauto; rbranch)
  all_goals rauto
  all_goals first
    | (obtain ⟨rfl, -⟩ := rn_ret run hs; omega)
    | (rcases call_run hsg hwalk run hs with ⟨d', w', n', hs', run', hn1, hn2⟩ | ⟨hn1, -⟩
       · have := run'.le_callBound table_ok verify_tail_bound
         omega
       · omega)

theorem call_verify (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) {d : Devm} {f : SFunc}
    {o : Outcome} {n : Nat} {t a1 a2 a3 a4 a5 r : B256} {S : List B256}
    (run : RunN prog sevm d (.callNext 19 f) o n)
    (hs : d.stack = t :: a1 :: a2 :: a3 :: a4 :: a5 :: r :: S) :
    (∃ d' w n', d'.stack = w :: S ∧ RunN prog sevm d' f o n' ∧ n' ≤ n ∧ n ≤ 3317 + n') ∨
      (n ≤ 3317 ∧ ∃ D, o = .halted D) := by
  obtain ⟨d₁, hs₁, ⟨D, Y, n₁, n₂, callee, hD, hY, rest, rfl⟩ | ⟨D, callee, rfl⟩⟩ :=
    rn_callE hsg run hs rfl rfl (by decide) (by decide) rfl
  · have h1 := verify_count hsg hwalk hs₁ callee
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hY
    exact .inl ⟨D, w, n₂, by rw [hD]; rfl, rest, by omega, by omega⟩
  · exact .inr ⟨verify_count hsg hwalk hs₁ callee, D, rfl⟩

theorem dispatch_tail_bound : callBound (tableBound table) t_0061_c102 = some 0 := by
  decide +kernel

theorem dispatch_count (hsg : sevm.benvStat.rules.stateGas = none)
    (hwalk : ∀ M, xmssRest (lengthsW M) 0 51 = layerSteps (lengthsW M)) {d : Devm}
    {S : List B256} {o : Outcome} {n : Nat} (hs : d.stack = S)
    (run : RunN prog sevm d t_0000_c0 o n) : n ≤ 3317 := by
  rauto
  rbranch
  · rdead
  rauto
  rbranch
  · rauto
    rbranchTo
    · rauto
      rbranchTo
      · rauto
        rbranchTo
        · rauto
          rbranchTo
          · rdead
          · have := RunN.le_table table_ok (k := 105) (b := 0) rfl rfl run
            omega
        · have := RunN.le_table table_ok (k := 104) (b := 0) rfl rfl run
          omega
      · have := RunN.le_table table_ok (k := 103) (b := 0) rfl rfl run
        omega
    · rauto
      rcases call_verify hsg hwalk run hs with ⟨d', w', n', hs', run', hn1, hn2⟩ | ⟨hn1, -⟩
      · have := run'.le_callBound table_ok dispatch_tail_bound
        omega
      · omega
  · rdead

end Blanc.Lift.BrainChain.SlhCount
