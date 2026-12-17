import Blanc.Lift.BrainChain.SlhGas.RunX
import Blanc.Lift.ReturnDataBound
import Blanc.Lift.CursorCuts
import Blanc.Lift.CursorJump
import Blanc.Lift.Sound
import Blanc.ExecDeterminism

/-!
# Lifted runs that end any way a frame can end

`SlhGas.RunX` follows a successful execution only: its leaves are `STOP` and `RETURN`.  A callee's
budget has to hold for every way its frame ends, so `RunE` is `RunX` with two more leaves: a
`.last` node ends the frame with whatever its instruction yields (`REVERT` included), and any other
node may *stop* the frame, when the step out of it fails (out of gas, a bad jump, an undefined
byte).  A stopped step keeps the frame's output, so the caller sees nothing a stopped frame wrote.

`runEK_of_exec` is the bridge: every execution of certified bytes from pc 0, whatever its result,
is a `RunE` of the certificate's entry 0.  It reuses the cursor step of `runXK_of_exec` for every
step that continues and reads the failing step off the node's bytes.  Nothing here mentions a
contract.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas

/-- How a run of a tree ends: the frame ends with an execution result, or the internal function the
tree belongs to returns. -/
inductive OutE
  | done (ex : Execution)
  | returned (d : Devm)

/-- The step out of a node, from `devm`, fails with `e`. -/
def NodeStop (sevm : Sevm) (devm : Devm) (e : EvmError × Devm) : SFunc → Prop
  | .next n _ => ∃ xl : Xlot, xl.Filled ∧ ∃ pc, Ninst.StepRun pc sevm devm n xl (.error e)
  | .pcAt p _ => Ninst.StepRun p sevm devm (.reg .pc) .none (.error e)
  | .dest _ => ∃ pc, Jinst.runCore pc devm sevm .jumpdest = .error e
  | .branch _ _ => ∃ pc, Jinst.runCore pc devm sevm .jumpi = .error e
  | .branchTo _ _ => ∃ pc, Jinst.runCore pc devm sevm .jumpi = .error e
  | .jump _ => ∃ pc, Jinst.runCore pc devm sevm .jump = .error e
  | .callNext _ _ => ∃ pc, Jinst.runCore pc devm sevm .jump = .error e
  | .ret => ∃ pc, Jinst.runCore pc devm sevm .jump = .error e
  | .last _ => False
  | .undefined => e = ⟨.halt (.invalidOpcode .none), devm⟩

/-- A failed step keeps the frame's output.  Message calls (whose failures the call's own lemmas
read) and the EIP-8024 stack instructions (which no certificate here contains) are not tracked. -/
def StopOut (devm : Devm) (e : EvmError × Devm) : SFunc → Prop
  | .next (.reg _) _ => e.2.output = devm.output
  | .next (.push _ _) _ => e.2.output = devm.output
  | .next _ _ => True
  | _ => e.2.output = devm.output

/-- `SlhGas.RunX` with the frame allowed to end at any node. -/
inductive RunE (fs : List SFunc) (sevm : Sevm) : Devm → SFunc → OutE → Prop
  | zero {devm devm' : Devm} {f g : SFunc} {o : OutE} (d : B256) :
    Devm.PopBurnBy [d, 0] gHigh devm devm' → RunE fs sevm devm' f o →
    RunE fs sevm devm (.branch f g) o
  | succ {devm devm' : Devm} {f g : SFunc} {o : OutE} (d w : B256) :
    w ≠ 0 → Devm.PopBurnBy [d, w] gHigh devm devm' → RunE fs sevm devm' g o →
    RunE fs sevm devm (.branch f g) o
  | toZero {devm devm' : Devm} {f : SFunc} {k : Nat} {o : OutE} (d : B256) :
    Devm.PopBurnBy [d, 0] gHigh devm devm' → RunE fs sevm devm' f o →
    RunE fs sevm devm (.branchTo f k) o
  | toSucc {devm devm' : Devm} {f g : SFunc} {k : Nat} {o : OutE} (d w : B256) :
    w ≠ 0 → fs[k]? = some g → Devm.PopBurnBy [d, w] gHigh devm devm' → RunE fs sevm devm' g o →
    RunE fs sevm devm (.branchTo f k) o
  | last {devm : Devm} {l : Linst} {ex : Execution} :
    Linst.Run sevm devm l ex → RunE fs sevm devm (.last l) (.done ex)
  | next {devm devm' : Devm} {n : Ninst} {f : SFunc} {o : OutE} :
    Ninst.Run sevm devm n devm' → RunE fs sevm devm' f o → RunE fs sevm devm (.next n f) o
  | dest {devm devm' : Devm} {f : SFunc} {o : OutE} :
    Devm.BurnBy gJumpdest devm devm' → RunE fs sevm devm' f o → RunE fs sevm devm (.dest f) o
  | jump {devm devm' : Devm} {k : Nat} {f : SFunc} {o : OutE} (d : B256) :
    fs[k]? = some f → Devm.PopBurnBy [d] gMid devm devm' → RunE fs sevm devm' f o →
    RunE fs sevm devm (.jump k) o
  | ret {devm devm' : Devm} (d : B256) :
    Devm.PopBurnBy [d] gMid devm devm' → RunE fs sevm devm .ret (.returned devm')
  | callDone {devm devm' : Devm} {k : Nat} {f g : SFunc} {ex : Execution} (d : B256) :
    fs[k]? = some g → Devm.PopBurnBy [d] gMid devm devm' → RunE fs sevm devm' g (.done ex) →
    RunE fs sevm devm (.callNext k f) (.done ex)
  | callRet {devm devm' devm'' : Devm} {k : Nat} {f g : SFunc} {o : OutE} (d : B256) :
    fs[k]? = some g → Devm.PopBurnBy [d] gMid devm devm' →
    RunE fs sevm devm' g (.returned devm'') → RunE fs sevm devm'' f o →
    RunE fs sevm devm (.callNext k f) o
  | pcAt {devm devm' : Devm} {p : Nat} {f : SFunc} {o : OutE} :
    Ninst.Run sevm devm (.reg .pc) devm' → Ninst.StepRun p sevm devm (.reg .pc) .none (.ok devm') →
    RunE fs sevm devm' f o → RunE fs sevm devm (.pcAt p f) o
  | stop {devm : Devm} {f : SFunc} {e : EvmError × Devm} :
    NodeStop sevm devm e f → StopOut devm e f → RunE fs sevm devm f (.done (.error e))

variable {fs : List SFunc} {sevm : Sevm}

/-! ## Runs over pending continuations -/

/-- Run `f` from `d`; while it returns, run the pending continuations `K` in order; the frame ends
with `ex`. -/
def RunEK (fs : List SFunc) (sevm : Sevm) : Devm → SFunc → List SFunc → Execution → Prop
  | d, f, [], ex => RunE fs sevm d f (.done ex)
  | d, f, k :: K, ex => RunE fs sevm d f (.done ex) ∨
      ∃ d₁, RunE fs sevm d f (.returned d₁) ∧ RunEK fs sevm d₁ k K ex

theorem RunEK.of_done {d : Devm} {f : SFunc} {K : List SFunc} {ex : Execution}
    (run : RunE fs sevm d f (.done ex)) : RunEK fs sevm d f K ex := by
  cases K with
  | nil => exact run
  | cons k K => exact .inl run

theorem RunEK.of_head {d d₁ : Devm} {g g₁ : SFunc} {K : List SFunc} {ex : Execution}
    (h : ∀ {o}, RunE fs sevm d₁ g₁ o → RunE fs sevm d g o)
    (run : RunEK fs sevm d₁ g₁ K ex) : RunEK fs sevm d g K ex := by
  cases K with
  | nil => exact h run
  | cons k K =>
    rcases run with run | ⟨e, r, rest⟩
    · exact .inl (h run)
    · exact .inr ⟨e, h r, rest⟩

theorem RunEK.callIn {d d₁ : Devm} {k : Nat} {f g : SFunc} {K : List SFunc} {ex : Execution}
    {t : B256} (hk : fs[k]? = some g) (pop : Devm.PopBurnBy [t] gMid d d₁)
    (run : RunEK fs sevm d₁ g (f :: K) ex) : RunEK fs sevm d (.callNext k f) K ex := by
  rcases run with run | ⟨d₂, callee, rest⟩
  · exact RunEK.of_done (RunE.callDone t hk pop run)
  · cases K with
    | nil => exact RunE.callRet t hk pop callee rest
    | cons k' K =>
      rcases rest with rest | ⟨e, r, rest⟩
      · exact .inl (RunE.callRet t hk pop callee rest)
      · exact .inr ⟨e, RunE.callRet t hk pop callee r, rest⟩

/-- A step whose control charge is known prepends to a run. -/
theorem RunEK.back {d d₁ : Devm} {g g₁ : SFunc} {K K₁ : List SFunc} {ex : Execution}
    (step : ConfStep Ninst.Run fs sevm ⟨d, g, K⟩ ⟨d₁, g₁, K₁⟩) (hg : CtlGas g d d₁)
    (run : RunEK fs sevm d₁ g₁ K₁ ex) : RunEK fs sevm d g K ex := by
  generalize ha : (⟨d, g, K⟩ : Conf) = a at step
  generalize hb : (⟨d₁, g₁, K₁⟩ : Conf) = b at step
  cases step with
  | next h => cases ha; cases hb; exact RunEK.of_head (fun r => .next h r) run
  | dest h =>
    cases ha; cases hb; exact RunEK.of_head (fun r => .dest (burnBy_of h hg) r) run
  | zero t h =>
    cases ha; cases hb; exact RunEK.of_head (fun r => .zero t (popBurnBy_of h hg) r) run
  | succ t w hw h =>
    cases ha; cases hb; exact RunEK.of_head (fun r => .succ t w hw (popBurnBy_of h hg) r) run
  | toZero t h =>
    cases ha; cases hb; exact RunEK.of_head (fun r => .toZero t (popBurnBy_of h hg) r) run
  | toSucc t w hw hk h =>
    cases ha; cases hb
    exact RunEK.of_head (fun r => .toSucc t w hw hk (popBurnBy_of h hg) r) run
  | jump t hk h =>
    cases ha; cases hb; exact RunEK.of_head (fun r => .jump t hk (popBurnBy_of h hg) r) run
  | pcAt h hr => cases ha; cases hb; exact RunEK.of_head (fun r => .pcAt h hr r) run
  | call t hk h => cases ha; cases hb; exact RunEK.callIn hk (popBurnBy_of h hg) run
  | ret t h =>
    cases ha; cases hb
    exact .inr ⟨_, RunE.ret t (popBurnBy_of h hg), run⟩

/-! ## The failing step -/

theorem push_output {pc : Nat} {devm : Devm} {xs : Bytes} {le : xs.length ≤ 32}
    {e : EvmError × Devm} (h : Ninst.step ⟨pc, sevm, devm⟩ (.push xs le) = .halt (.error e)) :
    e.2.output = devm.output := by
  simp only [Ninst.step] at h
  split at h
  · simp only [Step.ofExecution, Step.halt.injEq, Except.error.injEq] at h
    rw [← h]
  · have hc := chargeGas_machFrame (if xs = [] then gBase else gVerylow) devm
    cases hcg : chargeGas (if xs = [] then gBase else gVerylow) devm with
    | error e' =>
      rw [hcg] at h hc
      simp only [Step.ofExecution, bind, Except.bind, Step.halt.injEq, Except.error.injEq] at h
      subst h
      exact hc.output.symm
    | ok d' =>
      rw [hcg] at h hc
      have hp := Devm.push_machFrame xs.toB256 d'
      simp only [bind, Except.bind] at h
      cases hpu : Devm.push xs.toB256 d' with
      | error e' =>
        rw [hpu] at h hp
        simp only [Step.ofExecution, Step.halt.injEq, Except.error.injEq] at h
        subst h
        exact hp.output.symm.trans hc.output.symm
      | ok d'' =>
        rw [hpu] at h
        simp only [Step.ofExecution, reduceCtorEq] at h

/-- A control instruction whose step halts the frame fails, keeping the frame's output. -/
theorem stop_of_jinst {pc : Nat} {devm : Devm} {j : Jinst} {ex : Execution}
    (hat : Jinst.At sevm.code pc j) (h : Evm.step ⟨pc, sevm, devm⟩ = .halt ex) :
    ∃ e, ex = .error e ∧ Jinst.runCore pc devm sevm j = .error e ∧ e.2.output = devm.output := by
  rw [Evm.step_jump hat] at h
  have ho := ReturnDataBound.jump_output (pc := pc) (sevm := sevm) (pre := devm) j
  cases hj : Jinst.run ⟨pc, sevm, devm⟩ j with
  | error e =>
    rw [hj] at h ho
    simp only [Step.ofJump, Step.halt.injEq] at h
    exact ⟨e, h.symm, hj, ho.symm⟩
  | ok p =>
    rw [hj] at h
    simp only [Step.ofJump, reduceCtorEq] at h

/-- The step out of a cursor-placed node that halts the frame: a `.last` node's result, or a
failed step. -/
theorem runE_halt {code : ByteArray} {c : Cert} {F : Exec.Deriv} {κ : Cursor}
    (ok : CursorOK code c F κ) (hsg : F.sevm.benvStat.rules.stateGas = none) {ex : Execution}
    (h : Evm.step ⟨F.pc, F.sevm, F.devm⟩ = .halt ex) : RunE c.prog F.sevm F.devm κ.f (.done ex) := by
  have hcheck := ok.check
  cases hf : κ.f with
  | last l =>
    rw [hf] at hcheck
    simp only [checkNode, beq_iff_eq] at hcheck
    have hat : Linst.At F.sevm.code F.pc l := by
      rw [ok.code_eq, ok.pc_eq]; exact byteAt_linst_at hcheck
    rw [Evm.step_last hat, Step.halt.injEq] at h
    exact .last h
  | next n f =>
    have hat := ok.ninstAt_of_next hf
    rw [Evm.step_next hat] at h
    rcases ex with e | post
    · refine .stop ⟨.none, trivial, F.pc, ?_⟩ ?_
      · show Step.Run _ _ _
        rw [h]
        exact ⟨rfl, rfl⟩
      · cases n with
        | reg r =>
          have ho := ReturnDataBound.regular_output (pc := F.pc) (pre := F.devm) r hsg
          simp only [Ninst.step] at h
          cases hr : Rinst.run ⟨F.pc, F.sevm, F.devm⟩ r with
          | error e' =>
            rw [hr] at h ho
            simp only [Step.ofExecution, Step.halt.injEq, Except.error.injEq] at h
            subst h
            exact ho.symm
          | ok d' =>
            rw [hr] at h
            simp only [Step.ofExecution, reduceCtorEq] at h
        | push xs le => exact push_output h
        | exec x => trivial
        | dupn a => trivial
        | swapn a => trivial
        | exchange a => trivial
    · exfalso
      rw [← Evm.step_next hat] at h
      obtain ⟨l, hl, -⟩ := SlhCount.step_halt_ok h
      rw [Ninst.At] at hat
      rw [Linst.At, hat] at hl
      cases hl
  | dest f =>
    obtain ⟨e, rfl, hj, ho⟩ := stop_of_jinst (ok.jumpdestAt_of_dest hf) h
    exact .stop ⟨_, hj⟩ ho
  | branch f g =>
    obtain ⟨e, rfl, hj, ho⟩ := stop_of_jinst (ok.jumpiAt_of_branch hf) h
    exact .stop ⟨_, hj⟩ ho
  | branchTo f k =>
    obtain ⟨e, rfl, hj, ho⟩ := stop_of_jinst (ok.jumpiAt_of_branchTo hf) h
    exact .stop ⟨_, hj⟩ ho
  | jump k =>
    obtain ⟨e, rfl, hj, ho⟩ := stop_of_jinst (CursorOK.jumpAt_of_jump ok hf) h
    exact .stop ⟨_, hj⟩ ho
  | callNext k f =>
    obtain ⟨e, rfl, hj, ho⟩ := stop_of_jinst (ok.jumpAt_of_callNext hf) h
    exact .stop ⟨_, hj⟩ ho
  | ret =>
    obtain ⟨e, rfl, hj, ho⟩ := stop_of_jinst (ok.jumpAt_of_ret hf) h
    exact .stop ⟨_, hj⟩ ho
  | undefined =>
    rw [hf] at hcheck
    simp only [checkNode, Option.isNone_iff_eq_none] at hcheck
    rw [← ok.code_eq, ← ok.pc_eq] at hcheck
    rw [Evm.step_invOp hcheck, Step.halt.injEq] at h
    subst h
    exact .stop rfl rfl
  | pcAt p f =>
    rw [hf] at hcheck
    simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨hbytes, hp⟩, -⟩ := hcheck
    have hat : Ninst.At F.sevm.code F.pc (.reg .pc) := by
      rw [ok.code_eq, ok.pc_eq]
      exact Ninst.at_of_slice (bytesAt_slice (ninst_bytes_ne_nil _) hbytes)
    have hpF : p = F.pc := by rw [hp, ok.pc_eq]
    subst hpF
    rw [Evm.step_next hat] at h
    have ho := ReturnDataBound.regular_output (pc := F.pc) (pre := F.devm) .pc hsg
    simp only [Ninst.step] at h
    cases hr : Rinst.run ⟨F.pc, F.sevm, F.devm⟩ .pc with
    | error e =>
      rw [hr] at h ho
      simp only [Step.ofExecution, Step.halt.injEq] at h
      subst h
      refine .stop ?_ ho.symm
      show Step.Run _ _ _
      rw [Ninst.step]
      simp only [hr, Step.ofExecution]
      exact ⟨rfl, rfl⟩
    | ok d' =>
      rw [hr] at h
      simp only [Step.ofExecution, reduceCtorEq] at h

/-- A message call whose child or resume fails stops the frame at the call's node. -/
theorem runE_spawnErr {code : ByteArray} {c : Cert} {F : Exec.Deriv} {κ : Cursor}
    (ok : CursorOK code c F κ) {fr : Frame} {rsm : Resume} {pc' : Nat} {xl : Xlot}
    {r : Except (EvmError × State × AdrSet × Tra) Devm} {e : EvmError × Devm}
    (hstep : Evm.step ⟨F.pc, F.sevm, F.devm⟩ = .spawn fr rsm pc') (hfill : xl.Filled)
    (hrf : RunFrame fr xl r) (hres : rsm.run r = .error e) :
    RunE c.prog F.sevm F.devm κ.f (.done (.error e)) := by
  obtain ⟨x, hat, hx, -⟩ := Evm.step_spawn_inv hstep
  obtain ⟨g, hf, -⟩ := ok.tree_of_exec hat
  rw [hf]
  refine .stop ⟨xl, hfill, F.pc, ?_⟩ trivial
  show Step.Run _ _ _
  simp only [Ninst.step, XStep.toStep, hx]
  exact ⟨r, hrf, hres.symm⟩

/-- **The bridge, from a cursor-placed node.**  Every derivation from a node at a checked cursor,
whatever its result, is a `RunE` of the cursor's tree through its pending continuations. -/
theorem runEK_of_exec {code : ByteArray} {c : Cert} (hc : Cert.check code c = true) :
    ∀ {pc : Nat} {sevm : Sevm} {devm : Devm} {ex : Execution} (exc : Exec pc sevm devm ex),
      sevm.benvStat.rules.stateGas = none →
      ∀ {κ : Cursor}, CursorOK code c ⟨pc, sevm, devm, ex, exc⟩ κ →
      RunEK c.prog sevm devm κ.f (κ.K.map Cont.f) ex := by
  intro pc sevm devm ex exc
  induction exc with
  | halt h =>
    intro hsg κ ok
    exact RunEK.of_done (runE_halt ok hsg h)
  | cont hstep next ih =>
    intro hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ := cursor_stepS_noStateGas hc ok (.cont hstep next) hsg
    exact RunEK.back (cstep.mono Ninst.RunWith.toRun) (ctlGas_of_edge ok (.cont hstep next))
      (ih hsg ok')
  | doneErr hstep henter hresume =>
    intro hsg κ ok
    refine RunEK.of_done (runE_spawnErr ok hstep (xl := .none) trivial ?_ hresume)
    simp only [RunFrame, henter]
    exact ⟨trivial, trivial⟩
  | doneOk hstep henter hresume next ih =>
    intro hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.doneOk hstep henter hresume next) hsg
    exact RunEK.back (cstep.mono Ninst.RunWith.toRun)
      (ctlGas_of_edge ok (.doneOk hstep henter hresume next)) (ih hsg ok')
  | @runErr pc sevm devm fr rsm pc' cevm raw e hstep henter child hresume ih =>
    intro hsg κ ok
    refine RunEK.of_done (runE_spawnErr ok hstep (xl := .some ⟨cevm, raw⟩) ⟨child⟩ ?_ hresume)
    simp only [RunFrame, henter]
    exact ⟨raw, rfl, rfl⟩
  | runOk hstep henter child hresume next _ ih =>
    intro hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.runOk hstep henter child hresume next) hsg
    exact RunEK.back (cstep.mono Ninst.RunWith.toRun)
      (ctlGas_of_edge ok (.runOk hstep henter child hresume next)) (ih hsg ok')

/-- **The bridge.**  Every execution of certified bytes from pc 0, whatever its result, is a run
of the certificate's entry 0. -/
theorem runE_of_exec {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {sevm : Sevm} {pre : Devm} {ex : Execution} (hcode : sevm.code = code)
    (hsg : sevm.benvStat.rules.stateGas = none) (exc : Exec 0 sevm pre ex) :
    RunE c.prog sevm pre (Cursor.start c).f (.done ex) := by
  have ok := cursor_start hc (F := ⟨0, sevm, pre, ex, exc⟩) rfl hcode
  have run := runEK_of_exec hc exc hsg ok
  have hK : (Cursor.start c).K = [] := by
    cases c with
    | nil => rfl
    | cons p c => rfl
  rw [hK] at run
  exact run

end Blanc.Lift.BrainChain.SlhCallee
