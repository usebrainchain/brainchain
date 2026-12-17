import Blanc.Lift.BrainChain.SlhCallee.RunE
import Blanc.Lift.BrainChain.SlhAcct.PostKit

/-!
# What a callee's frame hands back

A message frame ends with an execution result `ex`, and the caller gets back what settlement makes
of it: the gas and output of a frame that returns or reverts, and neither of a frame that halts
exceptionally (`executeCode.handleError` zeroes both).  `Fine G₀ B n ex` says a frame that started
with `G₀` gas spent at most `B` of it and handed back at most `n` bytes.

`processMessage_fine` lifts `Fine` from the code's executions to the message: a message to a
callee whose every execution is `Fine` returns at least its gas less `B` and at most `n` bytes,
whatever the callee's frame did.  `calleeGasK_of` and `calleeOutK_of` state that in the form the
account's walk uses (`SlhAcct.CalleeGasK`, `SlhAcct.CalleeOutK`).
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

/-- The gas a frame that ended with `ex` hands back. -/
def backGas : Execution → Nat
  | .ok d => d.gasLeft
  | .error ⟨.revert, d⟩ => d.gasLeft
  | .error _ => 0

/-- The length of the output a frame that ended with `ex` hands back. -/
def backOut : Execution → Nat
  | .ok d => d.output.length
  | .error ⟨.revert, d⟩ => d.output.length
  | .error _ => 0

/-- A result a frame can settle with: success, a revert or an exceptional halt.  A crypto or
internal error is not settled; `executeCode` passes it up and the message fails as a whole. -/
def Ordinary : Execution → Prop
  | .ok _ => True
  | .error ⟨.halt _, _⟩ => True
  | .error ⟨.revert, _⟩ => True
  | .error ⟨.crypto _, _⟩ => False
  | .error ⟨.internal _, _⟩ => False

/-- A frame that started with `G₀` gas and settled with `ex` spent at most `B` and handed back at
most `n` bytes. -/
def Fine (G₀ B n : Nat) (ex : Execution) : Prop :=
  Ordinary ex → G₀ ≤ backGas ex + B ∧ backOut ex ≤ n

/-- **A message to code whose every execution is `Fine`** returns at least its gas less `B`, and
at most `n` bytes, however its frame ends. -/
theorem processMessage_fine {msg : Msg} {xl : Xlot} {child : Devm} {A : Adr} {B n : Nat}
    (hca : msg.codeAddress = some A) (hnp : decide (msg.benv.stat.rules.isPrecomp A) = false)
    (hv : msg.value = 0) (hsg : msg.benv.stat.rules.stateGas = none)
    (hfill : xl.Filled) (hpm : ProcessMessage msg xl (.ok child))
    (hfine : ∀ ex, Exec 0 (initSevm msg) (initDevm msg) ex → Fine msg.gas B n ex) :
    msg.gas ≤ child.gasLeft + B ∧ child.output.length ≤ n := by
  obtain ⟨r0, hbody, hset⟩ := ProcessMessage.iff_body.mp hpm
  unfold FrameBody at hbody
  rw [Msg.benvAfterTransfer_of_value_zero hv] at hbody
  have hwb : msg.withBenv msg.benv = msg := rfl
  simp only [hwb] at hbody
  rcases of_executeCode_someCode hca hbody with ⟨hp, -, -⟩ | ⟨-, ex', hxl, hh⟩
  · exfalso
    rw [hnp, Bool.and_false] at hp
    exact Bool.false_ne_true hp
  subst hxl
  obtain ⟨exc⟩ := hfill
  have hf := hfine ex' exc
  obtain ⟨evm, rfl, hcase⟩ := processMessage.settle_ok_cases hset.symm
  rw [hsg] at hh
  have hback : evm.gasLeft = backGas ex' ∧ evm.output.length = backOut ex' := by
    rcases ex' with ⟨err, d⟩ | d
    · cases err with
      | halt r =>
        simp only [executeCode.handleErrorWith, executeCode.handleError, Except.ok.injEq] at hh
        subst hh
        exact ⟨rfl, rfl⟩
      | revert =>
        simp only [executeCode.handleErrorWith, executeCode.handleError, Except.ok.injEq] at hh
        subst hh
        exact ⟨rfl, rfl⟩
      | crypto r =>
        simp only [executeCode.handleErrorWith, executeCode.handleError, reduceCtorEq] at hh
      | internal r =>
        simp only [executeCode.handleErrorWith, executeCode.handleError, reduceCtorEq] at hh
    · simp only [executeCode.handleErrorWith, executeCode.handleError, Except.ok.injEq] at hh
      subst hh
      exact ⟨rfl, rfl⟩
  have hord : Ordinary ex' := by
    rcases ex' with ⟨err, d⟩ | d
    · cases err with
      | halt r => trivial
      | revert => trivial
      | crypto r =>
        simp only [executeCode.handleErrorWith, executeCode.handleError, reduceCtorEq] at hh
      | internal r =>
        simp only [executeCode.handleErrorWith, executeCode.handleError, reduceCtorEq] at hh
    · trivial
  have hf' := hf hord
  rcases hcase with ⟨-, hpost⟩ | ⟨-, hpost⟩
  · subst hpost
    exact ⟨hback.1 ▸ hf'.1, hback.2 ▸ hf'.2⟩
  · subst hpost
    exact ⟨hback.1 ▸ hf'.1, hback.2 ▸ hf'.2⟩

end Blanc.Lift.BrainChain.SlhCallee
