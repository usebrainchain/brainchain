import Blanc.Lift.CursorExact
import Blanc.Lift.CursorExactLine
import Blanc.Lift.BrainChain.SlhCount.Count

/-!
# Lifted runs that keep the gas of every control step

`SlhCount.RunN` inherits `SFunc.Run`'s jump frames, which keep only that a `JUMP`, `JUMPI` or
`JUMPDEST` burns some gas.  `RunX` is the same run relation with those frames pinned to the
instruction's exact charge (`gMid`, `gHigh`, `gJumpdest`), as in `SFunc.RunExact`, while an
instruction step stays the actual `Ninst.Run`, whose charge the instruction lemmas of
`SlhGas.Cost` read off.

`runX_of_exec` is the bridge: every successful execution of certified bytes from pc 0 is a `RunX`
of the certificate's entry 0.  The control charges come from the bytes the certificate checks at
each control node (`CursorOK.jumpiAt_of_branch` and its siblings) and the instruction's own charge
(`Devm.gasLeft_of_jumpi_run` and its siblings).  Nothing is assumed and Blanc is unchanged: the proof reuses
the cursor step that `frameSpawns_le_runN` uses.

Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift

/-- `SFunc.Run` with every control step charged exactly. -/
inductive RunX (fs : List SFunc) (sevm : Sevm) : Devm → SFunc → Outcome → Prop
  | zero {devm devm' : Devm} {f g : SFunc} {o : Outcome} (d : B256) :
    Devm.PopBurnBy [d, 0] gHigh devm devm' → RunX fs sevm devm' f o →
    RunX fs sevm devm (.branch f g) o
  | succ {devm devm' : Devm} {f g : SFunc} {o : Outcome} (d w : B256) :
    w ≠ 0 → Devm.PopBurnBy [d, w] gHigh devm devm' → RunX fs sevm devm' g o →
    RunX fs sevm devm (.branch f g) o
  | toZero {devm devm' : Devm} {f : SFunc} {k : Nat} {o : Outcome} (d : B256) :
    Devm.PopBurnBy [d, 0] gHigh devm devm' → RunX fs sevm devm' f o →
    RunX fs sevm devm (.branchTo f k) o
  | toSucc {devm devm' : Devm} {f g : SFunc} {k : Nat} {o : Outcome} (d w : B256) :
    w ≠ 0 → fs[k]? = some g → Devm.PopBurnBy [d, w] gHigh devm devm' → RunX fs sevm devm' g o →
    RunX fs sevm devm (.branchTo f k) o
  | last {devm devm' : Devm} {l : Linst} :
    Linst.Run sevm devm l (.ok devm') → RunX fs sevm devm (.last l) (.halted devm')
  | next {devm devm' : Devm} {n : Ninst} {f : SFunc} {o : Outcome} :
    Ninst.Run sevm devm n devm' → RunX fs sevm devm' f o → RunX fs sevm devm (.next n f) o
  | dest {devm devm' : Devm} {f : SFunc} {o : Outcome} :
    Devm.BurnBy gJumpdest devm devm' → RunX fs sevm devm' f o → RunX fs sevm devm (.dest f) o
  | jump {devm devm' : Devm} {k : Nat} {f : SFunc} {o : Outcome} (d : B256) :
    fs[k]? = some f → Devm.PopBurnBy [d] gMid devm devm' → RunX fs sevm devm' f o →
    RunX fs sevm devm (.jump k) o
  | ret {devm devm' : Devm} (d : B256) :
    Devm.PopBurnBy [d] gMid devm devm' → RunX fs sevm devm .ret (.returned devm')
  | callHalt {devm devm' devm'' : Devm} {k : Nat} {f g : SFunc} (d : B256) :
    fs[k]? = some g → Devm.PopBurnBy [d] gMid devm devm' → RunX fs sevm devm' g (.halted devm'') →
    RunX fs sevm devm (.callNext k f) (.halted devm'')
  | callRet {devm devm' devm'' : Devm} {k : Nat} {f g : SFunc} {o : Outcome} (d : B256) :
    fs[k]? = some g → Devm.PopBurnBy [d] gMid devm devm' →
    RunX fs sevm devm' g (.returned devm'') → RunX fs sevm devm'' f o →
    RunX fs sevm devm (.callNext k f) o
  | pcAt {devm devm' : Devm} {p : Nat} {f : SFunc} {o : Outcome} :
    Ninst.Run sevm devm (.reg .pc) devm' → Ninst.StepRun p sevm devm (.reg .pc) .none (.ok devm') →
    RunX fs sevm devm' f o → RunX fs sevm devm (.pcAt p f) o

variable {fs : List SFunc} {sevm : Sevm}

/-- Forgetting the exact charges. -/
theorem RunX.toRun {d : Devm} {f : SFunc} {o : Outcome} (run : RunX fs sevm d f o) :
    SFunc.Run fs sevm d f o := by
  induction run with
  | zero d pop _ ih => exact .zero d (Devm.PopBurn.of_popBurnBy pop) ih
  | succ d w hw pop _ ih => exact .succ d w hw (Devm.PopBurn.of_popBurnBy pop) ih
  | toZero d pop _ ih => exact .toZero d (Devm.PopBurn.of_popBurnBy pop) ih
  | toSucc d w hw hk pop _ ih => exact .toSucc d w hw hk (Devm.PopBurn.of_popBurnBy pop) ih
  | last h => exact .last h
  | next h _ ih => exact .next h ih
  | dest h _ ih => exact .dest (Devm.Burn.of_burnBy h) ih
  | jump d hk pop _ ih => exact .jump d hk (Devm.PopBurn.of_popBurnBy pop) ih
  | ret d pop => exact .ret d (Devm.PopBurn.of_popBurnBy pop)
  | callHalt d hk pop _ ih => exact .callHalt d hk (Devm.PopBurn.of_popBurnBy pop) ih
  | callRet d hk pop _ _ ih₁ ih₂ => exact .callRet d hk (Devm.PopBurn.of_popBurnBy pop) ih₁ ih₂
  | pcAt h hpc _ ih => exact .pcAt h hpc ih

/-! ## Pinning a loose frame -/

theorem popBurnBy_of {xs : List B256} {c : Nat} {d d' : Devm} (h : Devm.PopBurn xs d d')
    (hg : d.gasLeft = d'.gasLeft + c) : Devm.PopBurnBy xs c d d' :=
  { h with gasLeft := hg }

theorem burnBy_of {c : Nat} {d d' : Devm} (h : Devm.Burn d d')
    (hg : d.gasLeft = d'.gasLeft + c) : Devm.BurnBy c d d' :=
  { h with gasLeft := hg }

/-- The exact charge of a control node's step from `d` to `d'`; nothing for other nodes. -/
def CtlGas : SFunc → Devm → Devm → Prop
  | .branch _ _, d, d' => d.gasLeft = d'.gasLeft + gHigh
  | .branchTo _ _, d, d' => d.gasLeft = d'.gasLeft + gHigh
  | .dest _, d, d' => d.gasLeft = d'.gasLeft + gJumpdest
  | .jump _, d, d' => d.gasLeft = d'.gasLeft + gMid
  | .callNext _ _, d, d' => d.gasLeft = d'.gasLeft + gMid
  | .ret, d, d' => d.gasLeft = d'.gasLeft + gMid
  | _, _, _ => True

/-! ## Counted-free runs over pending continuations -/

/-- Run `f` from `d`; while it returns, run the pending continuations `K` in order; the last run
halts with `post`. -/
def RunXK (fs : List SFunc) (sevm : Sevm) : Devm → SFunc → List SFunc → Devm → Prop
  | d, f, [], post => RunX fs sevm d f (.halted post)
  | d, f, k :: K, post => RunX fs sevm d f (.halted post) ∨
      ∃ d₁, RunX fs sevm d f (.returned d₁) ∧ RunXK fs sevm d₁ k K post

theorem RunXK.of_halted {d post : Devm} {f : SFunc} {K : List SFunc}
    (run : RunX fs sevm d f (.halted post)) : RunXK fs sevm d f K post := by
  cases K with
  | nil => exact run
  | cons k K => exact .inl run

theorem RunXK.of_head {d d₁ post : Devm} {g g₁ : SFunc} {K : List SFunc}
    (h : ∀ {o}, RunX fs sevm d₁ g₁ o → RunX fs sevm d g o)
    (run : RunXK fs sevm d₁ g₁ K post) : RunXK fs sevm d g K post := by
  cases K with
  | nil => exact h run
  | cons k K =>
    rcases run with run | ⟨e, r, rest⟩
    · exact .inl (h run)
    · exact .inr ⟨e, h r, rest⟩

theorem RunXK.callRet {d d₁ d₂ post : Devm} {k : Nat} {f g : SFunc} {K : List SFunc}
    {t : B256} (hk : fs[k]? = some g) (pop : Devm.PopBurnBy [t] gMid d d₁)
    (callee : RunX fs sevm d₁ g (.returned d₂)) (rest : RunXK fs sevm d₂ f K post) :
    RunXK fs sevm d (.callNext k f) K post := by
  cases K with
  | nil => exact RunX.callRet t hk pop callee rest
  | cons k' K =>
    rcases rest with rest | ⟨e, r, rest⟩
    · exact .inl (RunX.callRet t hk pop callee rest)
    · exact .inr ⟨e, RunX.callRet t hk pop callee r, rest⟩

/-- A synthetic step whose control charge is known prepends to a run. -/
theorem RunXK.back {d d₁ post : Devm} {g g₁ : SFunc} {K K₁ : List SFunc}
    (step : ConfStep Ninst.Run fs sevm ⟨d, g, K⟩ ⟨d₁, g₁, K₁⟩) (hg : CtlGas g d d₁)
    (run : RunXK fs sevm d₁ g₁ K₁ post) : RunXK fs sevm d g K post := by
  generalize ha : (⟨d, g, K⟩ : Conf) = a at step
  generalize hb : (⟨d₁, g₁, K₁⟩ : Conf) = b at step
  cases step with
  | next h => cases ha; cases hb; exact RunXK.of_head (fun r => .next h r) run
  | dest h =>
    cases ha; cases hb; exact RunXK.of_head (fun r => .dest (burnBy_of h hg) r) run
  | zero t h =>
    cases ha; cases hb; exact RunXK.of_head (fun r => .zero t (popBurnBy_of h hg) r) run
  | succ t w hw h =>
    cases ha; cases hb; exact RunXK.of_head (fun r => .succ t w hw (popBurnBy_of h hg) r) run
  | toZero t h =>
    cases ha; cases hb; exact RunXK.of_head (fun r => .toZero t (popBurnBy_of h hg) r) run
  | toSucc t w hw hk h =>
    cases ha; cases hb
    exact RunXK.of_head (fun r => .toSucc t w hw hk (popBurnBy_of h hg) r) run
  | jump t hk h =>
    cases ha; cases hb; exact RunXK.of_head (fun r => .jump t hk (popBurnBy_of h hg) r) run
  | pcAt h hr => cases ha; cases hb; exact RunXK.of_head (fun r => .pcAt h hr r) run
  | call t hk h =>
    cases ha; cases hb
    rcases run with run | ⟨e, callee, rest⟩
    · exact RunXK.of_halted (RunX.callHalt t hk (popBurnBy_of h hg) run)
    · exact RunXK.callRet hk (popBurnBy_of h hg) callee rest
  | ret t h =>
    cases ha; cases hb
    exact .inr ⟨_, RunX.ret t (popBurnBy_of h hg), run⟩

/-! ## The control charge of an actual step -/

theorem CursorOK.jumpAt_of_jump {code : ByteArray} {c : Cert} {F : Exec.Deriv} {κ : Cursor}
    {k : Nat} (ok : CursorOK code c F κ) (tree : κ.f = .jump k) :
    Jinst.At F.sevm.code F.pc .jump := by
  have check := ok.check
  rw [tree] at check
  rw [ok.code_eq, ok.pc_eq]
  apply byteAt_jinst_at
  simp only [checkNode] at check
  split at check
  · simp only [Bool.and_eq_true, beq_iff_eq] at check
    exact check.1.1.1
  · cases check

/-- **The control charge of a step**: the step out of a node at a checked cursor charges the
node's control instruction exactly. -/
theorem ctlGas_of_edge {code : ByteArray} {c : Cert} {n n' : Exec.Deriv} {κ : Cursor}
    (ok : CursorOK code c n κ) (edge : Exec.Deriv.ParentStep n' n) :
    CtlGas κ.f n.devm n'.devm := by
  cases hf : κ.f with
  | branch f g =>
    exact Devm.gasLeft_of_jumpi_run (Cursor.parentStep_jinst edge (ok.jumpiAt_of_branch hf))
  | branchTo f k =>
    exact Devm.gasLeft_of_jumpi_run (Cursor.parentStep_jinst edge (ok.jumpiAt_of_branchTo hf))
  | dest f =>
    exact Devm.gasLeft_of_jumpdest_run (Cursor.parentStep_jinst edge (ok.jumpdestAt_of_dest hf))
  | jump k =>
    exact Devm.gasLeft_of_jump_run (Cursor.parentStep_jinst edge (CursorOK.jumpAt_of_jump ok hf))
  | callNext k f =>
    exact Devm.gasLeft_of_jump_run (Cursor.parentStep_jinst edge (ok.jumpAt_of_callNext hf))
  | ret =>
    exact Devm.gasLeft_of_jump_run (Cursor.parentStep_jinst edge (ok.jumpAt_of_ret hf))
  | last _ => trivial
  | next _ _ => trivial
  | pcAt _ _ => trivial
  | undefined => trivial

/-! ## The bridge -/

/-- A successful derivation from a node at a checked cursor is a `RunX` of the cursor's tree
through its pending continuations. -/
theorem runXK_of_exec {code : ByteArray} {c : Cert} (hc : Cert.check code c = true) :
    ∀ {pc : Nat} {sevm : Sevm} {devm : Devm} {ex : Execution} (exc : Exec pc sevm devm ex)
      {post : Devm}, ex = .ok post → sevm.benvStat.rules.stateGas = none →
      ∀ {κ : Cursor}, CursorOK code c ⟨pc, sevm, devm, ex, exc⟩ κ →
      RunXK c.prog sevm devm κ.f (κ.K.map Cont.f) post := by
  intro pc sevm devm ex exc
  induction exc with
  | halt h =>
    intro post hex hsg κ ok
    subst hex
    obtain ⟨l, hat, hrun⟩ := SlhCount.step_halt_ok h
    rw [ok.tree_of_last hat]
    exact RunXK.of_halted (RunX.last hrun)
  | cont hstep next ih =>
    intro post hex hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ := cursor_stepS_noStateGas hc ok (.cont hstep next) hsg
    exact RunXK.back (cstep.mono Ninst.RunWith.toRun) (ctlGas_of_edge ok (.cont hstep next))
      (ih hex hsg ok')
  | doneErr => intro post hex; cases hex
  | doneOk hstep henter hresume next ih =>
    intro post hex hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.doneOk hstep henter hresume next) hsg
    exact RunXK.back (cstep.mono Ninst.RunWith.toRun)
      (ctlGas_of_edge ok (.doneOk hstep henter hresume next)) (ih hex hsg ok')
  | runErr => intro post hex; cases hex
  | runOk hstep henter child hresume next _ ih =>
    intro post hex hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.runOk hstep henter child hresume next) hsg
    exact RunXK.back (cstep.mono Ninst.RunWith.toRun)
      (ctlGas_of_edge ok (.runOk hstep henter child hresume next)) (ih hex hsg ok')

/-- **The bridge.**  A successful execution of certified bytes from pc 0 is a run of the
certificate's entry 0 whose control steps charge exactly. -/
theorem runX_of_exec {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {sevm : Sevm} {pre post : Devm} (hcode : sevm.code = code)
    (hsg : sevm.benvStat.rules.stateGas = none) (exc : Exec 0 sevm pre (.ok post)) :
    RunX c.prog sevm pre (Cursor.start c).f (.halted post) := by
  have ok := cursor_start hc (F := ⟨0, sevm, pre, .ok post, exc⟩) rfl hcode
  have run := runXK_of_exec hc exc rfl hsg ok
  have hK : (Cursor.start c).K = [] := by
    cases c with
    | nil => rfl
    | cons p c => rfl
  rw [hK] at run
  exact run

end Blanc.Lift.BrainChain.SlhGas
