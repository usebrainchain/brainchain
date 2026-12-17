import Blanc.Lift.BrainChain.SlhGas.RunX

/-!
# Runs that keep a fact at every instruction

`RunX` keeps the outcome of a run and nothing of the states it passes through, so no statement
about it can name the state at an instruction inside the run.  `RunXQ Q` is `RunX` whose
instruction steps also carry `Q d n` for the state `d` the instruction `n` starts from.  With
`Q` true it is `RunX` (`RunX.toQ`), and every walk lemma of the account is stated over `RunXQ Q`
for any `Q`, so the same walk serves both.

`runXQ_of_exec` is the bridge with a useful `Q`: every successful execution of certified bytes
from pc 0 is a `RunXQ (OnPath top post sevm)` of the certificate's entry 0, where `OnPath` says
that the state an instruction starts from is the state of a sub-derivation of the execution
`top`, at a pc that holds that instruction.  A walk that reaches an instruction therefore names a
state of the execution itself.  The proof is `runX_of_exec`'s, carrying the sub-derivation order.

Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas

/-- `RunX` with `Q d n` at every instruction step from `d`. -/
inductive RunXQ (Q : Devm → Ninst → Prop) (fs : List SFunc) (sevm : Sevm) :
    Devm → SFunc → Outcome → Prop
  | zero {devm devm' : Devm} {f g : SFunc} {o : Outcome} (d : B256) :
    Devm.PopBurnBy [d, 0] gHigh devm devm' → RunXQ Q fs sevm devm' f o →
    RunXQ Q fs sevm devm (.branch f g) o
  | succ {devm devm' : Devm} {f g : SFunc} {o : Outcome} (d w : B256) :
    w ≠ 0 → Devm.PopBurnBy [d, w] gHigh devm devm' → RunXQ Q fs sevm devm' g o →
    RunXQ Q fs sevm devm (.branch f g) o
  | toZero {devm devm' : Devm} {f : SFunc} {k : Nat} {o : Outcome} (d : B256) :
    Devm.PopBurnBy [d, 0] gHigh devm devm' → RunXQ Q fs sevm devm' f o →
    RunXQ Q fs sevm devm (.branchTo f k) o
  | toSucc {devm devm' : Devm} {f g : SFunc} {k : Nat} {o : Outcome} (d w : B256) :
    w ≠ 0 → fs[k]? = some g → Devm.PopBurnBy [d, w] gHigh devm devm' → RunXQ Q fs sevm devm' g o →
    RunXQ Q fs sevm devm (.branchTo f k) o
  | last {devm devm' : Devm} {l : Linst} :
    Linst.Run sevm devm l (.ok devm') → RunXQ Q fs sevm devm (.last l) (.halted devm')
  | next {devm devm' : Devm} {n : Ninst} {f : SFunc} {o : Outcome} :
    Ninst.Run sevm devm n devm' → Q devm n → RunXQ Q fs sevm devm' f o →
    RunXQ Q fs sevm devm (.next n f) o
  | dest {devm devm' : Devm} {f : SFunc} {o : Outcome} :
    Devm.BurnBy gJumpdest devm devm' → RunXQ Q fs sevm devm' f o → RunXQ Q fs sevm devm (.dest f) o
  | jump {devm devm' : Devm} {k : Nat} {f : SFunc} {o : Outcome} (d : B256) :
    fs[k]? = some f → Devm.PopBurnBy [d] gMid devm devm' → RunXQ Q fs sevm devm' f o →
    RunXQ Q fs sevm devm (.jump k) o
  | ret {devm devm' : Devm} (d : B256) :
    Devm.PopBurnBy [d] gMid devm devm' → RunXQ Q fs sevm devm .ret (.returned devm')
  | callHalt {devm devm' devm'' : Devm} {k : Nat} {f g : SFunc} (d : B256) :
    fs[k]? = some g → Devm.PopBurnBy [d] gMid devm devm' → RunXQ Q fs sevm devm' g (.halted devm'') →
    RunXQ Q fs sevm devm (.callNext k f) (.halted devm'')
  | callRet {devm devm' devm'' : Devm} {k : Nat} {f g : SFunc} {o : Outcome} (d : B256) :
    fs[k]? = some g → Devm.PopBurnBy [d] gMid devm devm' →
    RunXQ Q fs sevm devm' g (.returned devm'') → RunXQ Q fs sevm devm'' f o →
    RunXQ Q fs sevm devm (.callNext k f) o
  | pcAt {devm devm' : Devm} {p : Nat} {f : SFunc} {o : Outcome} :
    Ninst.Run sevm devm (.reg .pc) devm' → Ninst.StepRun p sevm devm (.reg .pc) .none (.ok devm') →
    RunXQ Q fs sevm devm' f o → RunXQ Q fs sevm devm (.pcAt p f) o

variable {Q : Devm → Ninst → Prop} {fs : List SFunc} {sevm : Sevm}

/-- `RunX` is `RunXQ` with nothing kept. -/
theorem _root_.Blanc.Lift.BrainChain.SlhGas.RunX.toQ {d : Devm} {f : SFunc} {o : Outcome} (run : RunX fs sevm d f o) :
    RunXQ (fun _ _ => True) fs sevm d f o := by
  induction run with
  | zero d pop _ ih => exact .zero d pop ih
  | succ d w hw pop _ ih => exact .succ d w hw pop ih
  | toZero d pop _ ih => exact .toZero d pop ih
  | toSucc d w hw hk pop _ ih => exact .toSucc d w hw hk pop ih
  | last h => exact .last h
  | next h _ ih => exact .next h trivial ih
  | dest h _ ih => exact .dest h ih
  | jump d hk pop _ ih => exact .jump d hk pop ih
  | ret d pop => exact .ret d pop
  | callHalt d hk pop _ ih => exact .callHalt d hk pop ih
  | callRet d hk pop _ _ ih₁ ih₂ => exact .callRet d hk pop ih₁ ih₂
  | pcAt h hpc _ ih => exact .pcAt h hpc ih

/-- An instruction node: its step and the rest of the run. -/
theorem rxq_next {d : Devm} {n : Ninst} {f : SFunc} {o : Outcome}
    (run : RunXQ Q fs sevm d (.next n f) o) :
    ∃ d', Ninst.Run sevm d n d' ∧ RunXQ Q fs sevm d' f o := by
  cases run with
  | next h _ k => exact ⟨_, h, k⟩

/-- An instruction node, with the fact the run keeps at it. -/
theorem rxq_nextQ {d : Devm} {n : Ninst} {f : SFunc} {o : Outcome}
    (run : RunXQ Q fs sevm d (.next n f) o) :
    Q d n ∧ ∃ d', Ninst.Run sevm d n d' ∧ RunXQ Q fs sevm d' f o := by
  cases run with
  | next h hq k => exact ⟨hq, _, h, k⟩

theorem xnq_revert {d : Devm} {o : Outcome} (run : RunXQ Q fs sevm d (.last .revert) o) : False := by
  cases run with
  | last h => exact Linst.not_run_revert_ok h

/-! ## Pending continuations -/

/-- `RunXK` for `RunXQ`. -/
def RunXQK (Q : Devm → Ninst → Prop) (fs : List SFunc) (sevm : Sevm) :
    Devm → SFunc → List SFunc → Devm → Prop
  | d, f, [], post => RunXQ Q fs sevm d f (.halted post)
  | d, f, k :: K, post => RunXQ Q fs sevm d f (.halted post) ∨
      ∃ d₁, RunXQ Q fs sevm d f (.returned d₁) ∧ RunXQK Q fs sevm d₁ k K post

theorem RunXQK.of_halted {d post : Devm} {f : SFunc} {K : List SFunc}
    (run : RunXQ Q fs sevm d f (.halted post)) : RunXQK Q fs sevm d f K post := by
  cases K with
  | nil => exact run
  | cons k K => exact .inl run

theorem RunXQK.of_head {d d₁ post : Devm} {g g₁ : SFunc} {K : List SFunc}
    (h : ∀ {o}, RunXQ Q fs sevm d₁ g₁ o → RunXQ Q fs sevm d g o)
    (run : RunXQK Q fs sevm d₁ g₁ K post) : RunXQK Q fs sevm d g K post := by
  cases K with
  | nil => exact h run
  | cons k K =>
    rcases run with run | ⟨e, r, rest⟩
    · exact .inl (h run)
    · exact .inr ⟨e, h r, rest⟩

theorem RunXQK.callRet {d d₁ d₂ post : Devm} {k : Nat} {f g : SFunc} {K : List SFunc}
    {t : B256} (hk : fs[k]? = some g) (pop : Devm.PopBurnBy [t] gMid d d₁)
    (callee : RunXQ Q fs sevm d₁ g (.returned d₂)) (rest : RunXQK Q fs sevm d₂ f K post) :
    RunXQK Q fs sevm d (.callNext k f) K post := by
  cases K with
  | nil => exact RunXQ.callRet t hk pop callee rest
  | cons k' K =>
    rcases rest with rest | ⟨e, r, rest⟩
    · exact .inl (RunXQ.callRet t hk pop callee rest)
    · exact .inr ⟨e, RunXQ.callRet t hk pop callee r, rest⟩

/-- A synthetic step whose control charge is known, and whose instruction (if it is one) meets
`Q`, prepends to a run. -/
theorem RunXQK.back {d d₁ post : Devm} {g g₁ : SFunc} {K K₁ : List SFunc}
    (step : ConfStep Ninst.Run fs sevm ⟨d, g, K⟩ ⟨d₁, g₁, K₁⟩) (hg : CtlGas g d d₁)
    (hq : ∀ {n f'}, g = .next n f' → Q d n)
    (run : RunXQK Q fs sevm d₁ g₁ K₁ post) : RunXQK Q fs sevm d g K post := by
  generalize ha : (⟨d, g, K⟩ : Conf) = a at step
  generalize hb : (⟨d₁, g₁, K₁⟩ : Conf) = b at step
  cases step with
  | next h =>
    cases ha; cases hb; exact RunXQK.of_head (fun r => .next h (hq rfl) r) run
  | dest h =>
    cases ha; cases hb; exact RunXQK.of_head (fun r => .dest (burnBy_of h hg) r) run
  | zero t h =>
    cases ha; cases hb; exact RunXQK.of_head (fun r => .zero t (popBurnBy_of h hg) r) run
  | succ t w hw h =>
    cases ha; cases hb; exact RunXQK.of_head (fun r => .succ t w hw (popBurnBy_of h hg) r) run
  | toZero t h =>
    cases ha; cases hb; exact RunXQK.of_head (fun r => .toZero t (popBurnBy_of h hg) r) run
  | toSucc t w hw hk h =>
    cases ha; cases hb
    exact RunXQK.of_head (fun r => .toSucc t w hw hk (popBurnBy_of h hg) r) run
  | jump t hk h =>
    cases ha; cases hb; exact RunXQK.of_head (fun r => .jump t hk (popBurnBy_of h hg) r) run
  | pcAt h hr => cases ha; cases hb; exact RunXQK.of_head (fun r => .pcAt h hr r) run
  | call t hk h =>
    cases ha; cases hb
    rcases run with run | ⟨e, callee, rest⟩
    · exact RunXQK.of_halted (RunXQ.callHalt t hk (popBurnBy_of h hg) run)
    · exact RunXQK.callRet hk (popBurnBy_of h hg) callee rest
  | ret t h =>
    cases ha; cases hb
    exact .inr ⟨_, RunXQ.ret t (popBurnBy_of h hg), run⟩

/-! ## The bridge that keeps the execution -/

/-- The state `d` that instruction `n` starts from is the state of a sub-derivation of `top`,
which ends in `post`, at a pc that holds `n`. -/
def OnPath (top : Exec.Deriv) (post : Devm) (sevm : Sevm) (d : Devm) (n : Ninst) : Prop :=
  ∃ pc, ∃ e : Exec pc sevm d (.ok post), Exec.Deriv.le ⟨pc, sevm, d, .ok post, e⟩ top ∧
    Ninst.At sevm.code pc n

/-- At a checked cursor whose tree is an instruction node, the code holds that instruction at the
node's pc. -/
theorem cursorOK_ninstAt {code : ByteArray} {c : Cert} {n : Exec.Deriv} {κ : Cursor} {i : Ninst}
    {f : SFunc} (ok : CursorOK code c n κ) (hf : κ.f = .next i f) :
    Ninst.At n.sevm.code n.pc i := by
  have check := ok.check
  rw [hf] at check
  simp only [checkNode, Bool.and_eq_true] at check
  obtain ⟨⟨hbytes, _⟩, _⟩ := check
  rw [ok.code_eq, ok.pc_eq]
  exact Ninst.at_of_slice (bytesAt_slice (ninst_bytes_ne_nil i) hbytes)

theorem deriv_le_of_prec {p q r : Exec.Deriv} (h : p ≺ q) (hq : Exec.Deriv.le q r) :
    Exec.Deriv.le p r :=
  deriv_le_trans (.step (.refl _) h) hq

/-- A successful sub-derivation of `top` at a checked cursor is a `RunXQ (OnPath top post)` of the
cursor's tree through its pending continuations. -/
theorem runXQK_of_exec {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    (top : Exec.Deriv) {post : Devm} :
    ∀ {pc : Nat} {sevm : Sevm} {devm : Devm} {ex : Execution} (exc : Exec pc sevm devm ex),
      ex = .ok post → Exec.Deriv.le ⟨pc, sevm, devm, ex, exc⟩ top →
      sevm.benvStat.rules.stateGas = none →
      ∀ {κ : Cursor}, CursorOK code c ⟨pc, sevm, devm, ex, exc⟩ κ →
      RunXQK (OnPath top post sevm) c.prog sevm devm κ.f (κ.K.map Cont.f) post := by
  intro pc sevm devm ex exc
  induction exc with
  | halt h =>
    intro hex hle hsg κ ok
    subst hex
    obtain ⟨l, hat, hrun⟩ := SlhCount.step_halt_ok h
    rw [ok.tree_of_last hat]
    exact RunXQK.of_halted (RunXQ.last hrun)
  | cont hstep next ih =>
    intro hex hle hsg κ ok
    subst hex
    obtain ⟨κ', -, cstep, ok'⟩ := cursor_stepS_noStateGas hc ok (.cont hstep next) hsg
    exact RunXQK.back (cstep.mono Ninst.RunWith.toRun) (ctlGas_of_edge ok (.cont hstep next))
      (fun hf => ⟨_, _, hle, cursorOK_ninstAt ok hf⟩)
      (ih rfl (deriv_le_of_prec (.cont hstep next) hle) hsg ok')
  | doneErr => intro hex; cases hex
  | doneOk hstep henter hresume next ih =>
    intro hex hle hsg κ ok
    subst hex
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.doneOk hstep henter hresume next) hsg
    exact RunXQK.back (cstep.mono Ninst.RunWith.toRun)
      (ctlGas_of_edge ok (.doneOk hstep henter hresume next))
      (fun hf => ⟨_, _, hle, cursorOK_ninstAt ok hf⟩)
      (ih rfl (deriv_le_of_prec (.doneOk hstep henter hresume next) hle) hsg ok')
  | runErr => intro hex; cases hex
  | runOk hstep henter child hresume next _ ih =>
    intro hex hle hsg κ ok
    subst hex
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.runOk hstep henter child hresume next) hsg
    exact RunXQK.back (cstep.mono Ninst.RunWith.toRun)
      (ctlGas_of_edge ok (.runOk hstep henter child hresume next))
      (fun hf => ⟨_, _, hle, cursorOK_ninstAt ok hf⟩)
      (ih rfl (deriv_le_of_prec (.runOkCont hstep henter child hresume next) hle) hsg ok')

/-- **The bridge that keeps the execution.**  A successful execution `exc` of certified bytes from
pc 0 is a run of the certificate's entry 0 whose every instruction starts from the state of a
sub-derivation of `exc`, at a pc that holds the instruction. -/
theorem runXQ_of_exec {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {sevm : Sevm} {pre post : Devm} (hcode : sevm.code = code)
    (hsg : sevm.benvStat.rules.stateGas = none) (exc : Exec 0 sevm pre (.ok post)) :
    RunXQ (OnPath ⟨0, sevm, pre, .ok post, exc⟩ post sevm) c.prog sevm pre (Cursor.start c).f
      (.halted post) := by
  have ok := cursor_start hc (F := ⟨0, sevm, pre, .ok post, exc⟩) rfl hcode
  have run := runXQK_of_exec hc ⟨0, sevm, pre, .ok post, exc⟩ exc rfl (.refl _) hsg ok
  have hK : (Cursor.start c).K = [] := by
    cases c with
    | nil => rfl
    | cons p c => rfl
  rw [hK] at run
  exact run

end Blanc.Lift.BrainChain.SlhAcct
