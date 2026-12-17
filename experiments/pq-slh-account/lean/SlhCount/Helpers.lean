import Blanc.Lift.BrainChain.SlhCount.Chain

/-!
# solc's checked `uint32` helpers, with their values

`checked_add_t_uint32` (0x4321), `checked_mul_t_uint32` (0x433d) and `checked_sub_t_uint32`
(0x435c) make no call and return the masked result; their overflow paths revert.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift

variable {sevm : Sevm} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {n : Nat}

/-- A call into an entry whose runs make no call and return `S'` from `S`. -/
theorem call_of_spec {k : Nat} {g : SFunc} {t : B256} {S S' : List B256}
    (hg : prog[k]? = some g)
    (spec : ∀ {d o n}, d.stack = S → RunN prog sevm d g o n →
      n = 0 ∧ ∃ D, o = .returned D ∧ D.stack = S')
    (run : RunN prog sevm d (.callNext k f) o n) (hs : d.stack = t :: S) :
    ∃ d', d'.stack = S' ∧ RunN prog sevm d' f o n := by
  obtain ⟨d₁, hs₁, ⟨D, n₁, n₂, callee, rest, rfl⟩ | ⟨D, callee, -⟩⟩ := rn_call hg run hs
  · obtain ⟨rfl, D', hD, hst⟩ := spec hs₁ callee
    cases hD
    exact ⟨D, hst, by simpa using rest⟩
  · obtain ⟨-, D', hD, -⟩ := spec hs₁ callee
    cases hD

theorem sub32_spec {a b r : B256} (hs : d.stack = a :: b :: r :: S)
    (run : RunN prog sevm d t_435c_c33 o n) :
    n = 0 ∧ ∃ D, o = .returned D ∧
      D.stack = ((Bytes.toB256 [255, 255, 255, 255] &&& a) -
        (Bytes.toB256 [255, 255, 255, 255] &&& b)) :: S := by
  rwalk
  rbranchTo
  · rdead
  · rwalk
    obtain ⟨rfl, D, rfl, hD⟩ := rn_ret run hs
    exact ⟨rfl, D, rfl, hD⟩

theorem mul32_spec {a b r : B256} (hs : d.stack = a :: b :: r :: S)
    (run : RunN prog sevm d t_433d_c32 o n) :
    n = 0 ∧ ∃ D, o = .returned D ∧
      D.stack = ((Bytes.toB256 [255, 255, 255, 255] &&& b) *
        (Bytes.toB256 [255, 255, 255, 255] &&& a) &&& Bytes.toB256 [255, 255, 255, 255]) :: S := by
  rwalk
  rbranchTo
  · rdead
  · rwalk
    obtain ⟨rfl, D, rfl, hD⟩ := rn_ret run hs
    exact ⟨rfl, D, rfl, hD⟩

theorem add32_spec {a b r : B256} (hs : d.stack = a :: b :: r :: S)
    (run : RunN prog sevm d t_4321_c24 o n) :
    n = 0 ∧ ∃ D, o = .returned D ∧
      D.stack = ((Bytes.toB256 [255, 255, 255, 255] &&& b) +
        (Bytes.toB256 [255, 255, 255, 255] &&& a)) :: S := by
  rwalk
  rbranchTo
  · rdead
  · rwalk
    obtain ⟨rfl, D, rfl, hD⟩ := rn_ret run hs
    exact ⟨rfl, D, rfl, hD⟩

end Blanc.Lift.BrainChain.SlhCount

set_option hygiene false in
/-- Cross a call to `checked_sub_t_uint32`. -/
macro "rsub32" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.call_of_spec rfl
    (fun hs run => Blanc.Lift.BrainChain.SlhCount.sub32_spec hs run) run hs
  clear run hs; try clear d
  obtain ⟨d, hs, run⟩ := h'))

set_option hygiene false in
/-- Cross a call to `checked_mul_t_uint32`. -/
macro "rmul32" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.call_of_spec rfl
    (fun hs run => Blanc.Lift.BrainChain.SlhCount.mul32_spec hs run) run hs
  clear run hs; try clear d
  obtain ⟨d, hs, run⟩ := h'))

set_option hygiene false in
/-- Cross a call to `checked_add_t_uint32`. -/
macro "radd32" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.call_of_spec rfl
    (fun hs run => Blanc.Lift.BrainChain.SlhCount.add32_spec hs run) run hs
  clear run hs; try clear d
  obtain ⟨d, hs, run⟩ := h'))

set_option hygiene false in
/-- Walk through straight-line code, bound-0 calls and jumps, up to a branch, a call that is not
in the table at 0, a `STATICCALL`, a return or a terminal instruction. -/
macro "rauto" : tactic => `(tactic| repeat (first | rstep | rcall0 | rjump))
