import Blanc.Lift.BrainChain.SlhCallee.Kit
import Blanc.Lift.BrainChain.SlhAcct.PostKit
import Blanc.ForwardCall
import Blanc.LadderBase

/-!
# A callee's own calls, however they end

A walk that follows `RunE` has to pay for every way a step can end the frame.  For a message call
there are two.  The charge for the call itself (the access and the memory the two windows reach)
can fail for want of gas; then the frame stops with less than that charge and its output untouched,
as at any other step.  Or the child fails on the non-consensus channel (a cryptographic or internal
error), which `executeCode` passes up unsettled; that result is not `Ordinary`, so `Fine` asks
nothing of it.  Nothing else can fail: the call carries no value, the stack below the operands has
room for the flag, and a child that halts or reverts comes back as an ordinary result.

`call_any` and `staticcall_any` read one step of each, from any result; `es_callK` and `es_staticK`
are the walk steps, with the charge of `cost_callK` and `cost_staticcallK` when the call goes
through.  `goal_nonord` closes the walk on the non-consensus branch.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f : SFunc} {o : OutE}
  {img : Bytes} {W : Nat}

/-- A failed charge of the value-free message call: less gas than the access and memory parts. -/
theorem msgCall_lt {gas G mem extra cs : Nat}
    (h : G < (calculateMsgCallGas 0 gas G mem extra cs).1 + mem) : G < extra + mem := by
  by_cases hc : G < extra + mem
  · exact hc
  · exfalso
    have h64 := except64th_le (G - mem - extra)
    have he : (calculateMsgCallGas 0 gas G mem extra cs).1 =
        min gas (except64th (G - mem - extra)) + extra := by
      simp only [calculateMsgCallGas, hc, ↓reduceIte]
    omega

/-- An error no settlement stores is not an ordinary result. -/
theorem not_ordinary {err : EvmError} {dv : Devm} (h : NonConsensus err) :
    ¬ Ordinary (.error (err, dv)) := by
  cases err with
  | halt r => exact absurd rfl (h (.halt r))
  | revert => exact absurd rfl (h .revert)
  | crypto r => exact id
  | internal r => exact id

/-- A call frame fails only on the non-consensus channel. -/
theorem runFrame_ofCall_error {msg : Msg} {xl : Xlot} {p : EvmError × State × AdrSet × Tra}
    (h : RunFrame (Frame.ofCall msg) xl (.error p)) : NonConsensus p.1 := by
  unfold RunFrame at h
  split at h
  · rename_i r' he
    obtain ⟨-, rfl⟩ := h
    exact Frame.enter_done_error_inv rfl he
  · obtain ⟨raw, -, hr⟩ := h
    exact handleError_error_inv (Frame.settle_error_inv rfl hr.symm)

/-- A failed child resumes as a failure with the child's error. -/
theorem resume_call_err {parent : Devm} {oi os : Nat} (p : EvmError × State × AdrSet × Tra) :
    ∃ dv, (Resume.call parent oi os).run (.error p) = .error (p.1, dv) := by
  rcases p with ⟨err, st, ac, tra⟩
  exact ⟨_, rfl⟩

/-- A child that settled resumes: the flag fits on the parent's stack. -/
theorem resume_call_ok {parent child : Devm} {oi os : Nat} (hp : parent.stack.length < 1024) :
    ∃ sf, (Resume.call parent oi os).run (.ok child) = .ok sf := by
  unfold Resume.run liftToExecution
  simp only [bind, Except.bind]
  split
  · rw [Devm.push_eq_ok (devm := incorporateChildOnError parent child child.output) hp]
    exact ⟨_, rfl⟩
  · rw [Devm.push_eq_ok (devm := incorporateChildOnSuccess parent child child.output) hp]
    exact ⟨_, rfl⟩

/-- **The value-free `CALL`, from any result.**  It fails only for want of the access and memory
charge, keeping the frame's output, or on the non-consensus channel; when it goes through, the
frame's output is kept. -/
theorem call_any {b : Devm} {M : Mem} {G pc : Nat} {xl : Xlot} {ex : Execution}
    {g T ii is oi os : B256} {A : Adr} (hA : T.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (hnd : getDelegatedCodeAddress (b.getCode A) = none) (hS : S.length ≤ 1000)
    (h_run : Ninst.StepRun pc sevm (St b (g :: T :: 0 :: ii :: is :: oi :: os :: S) M G)
      (.exec .call) xl ex) :
    (∃ e : EvmError × Devm, ex = .error e ∧
      ((G + calculateMemoryGasCost M.size < sevm.benvStat.rules.gas.accessCost A b.accessedAddresses +
          calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) ∧
        e.2.output = b.output) ∨ ¬ Ordinary (.error e))) ∨
      ∃ d', ex = .ok d' ∧ d'.output = b.output := by
  simp only [Ninst.StepRun, Ninst.step_exec, XStep.run_toStep, Xinst.step,
    Bind.bind, Except.bind, hfork.rules_stateGas_none, hfork.rules_access] at h_run
  rw [show (St b (g :: T :: 0 :: ii :: is :: oi :: os :: S) M G).pop =
    .ok (g, St b (T :: 0 :: ii :: is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (T :: 0 :: ii :: is :: oi :: os :: S) M G).popToAdr =
    .ok (A, St b (0 :: ii :: is :: oi :: os :: S) M G) from by rw [← hA]; rfl] at h_run
  simp only at h_run
  rw [show (St b (0 :: ii :: is :: oi :: os :: S) M G).pop =
    .ok (0, St b (ii :: is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (ii :: is :: oi :: os :: S) M G).popToNat =
    .ok (ii.toNat, St b (is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (is :: oi :: os :: S) M G).popToNat =
    .ok (is.toNat, St b (oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (oi :: os :: S) M G).popToNat =
    .ok (oi.toNat, St b (os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (os :: S) M G).popToNat =
    .ok (os.toNat, St b S M G) from rfl] at h_run
  simp only at h_run
  rw [show addAccessedAddress (St b S M G) A = St (addAccessedAddress b A) S M G from rfl] at h_run
  rw [accessDelegation_none_St (b := addAccessedAddress b A) hnd] at h_run
  simp only at h_run
  have hlt : ∀ x : B256, (x < 0) = False := fun x => propext ⟨fun h => by
    rw [B256.lt_iff_toNat_lt_toNat, B256.toNat_zero] at h; exact Nat.not_lt_zero _ h, False.elim⟩
  simp only [B256.toNat_zero, or_true, ↓reduceIte, Nat.add_zero, Except.assert, hlt] at h_run
  have hext : (St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) -
        calculateMemoryGasCost M.size := rfl
  have hmono := calculateMemoryGasCost_mono
    (memExtsSize_ge M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
  split at h_run
  · rename_i e' hcharge
    left
    refine ⟨e', XStep.run_ofExcept_error h_run, Or.inl ⟨?_, (chargeGas_err hcharge).2⟩⟩
    have h1 : G < sevm.benvStat.rules.gas.accessCost A b.accessedAddresses +
        (St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] :=
      msgCall_lt (chargeGas_err hcharge).1
    omega
  rename_i v hcharge
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St (addAccessedAddress b A) S M Gv :=
    ⟨_, Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas hcharge)⟩
  by_cases hdepth : sevm.depth = 0
  · simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_true] at h_run
    rw [Devm.push_eq_ok] at h_run
    · simp only [bind, Except.bind, XStep.Run] at h_run
      exact .inr ⟨_, h_run.2, rfl⟩
    · show S.length < 1024
      omega
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨r, hrf, hex⟩
  rcases r with p | child
  · obtain ⟨dv, hdv⟩ := resume_call_err (parent := ((St (addAccessedAddress b A) S M Gv).memExtends
      [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData []) (oi := oi.toNat)
      (os := os.toNat) p
    exact .inl ⟨_, hex.trans hdv, Or.inr (not_ordinary (runFrame_ofCall_error hrf))⟩
  · obtain ⟨sf, hsf⟩ := resume_call_ok (parent := ((St (addAccessedAddress b A) S M Gv).memExtends
      [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData []) (oi := oi.toNat)
      (os := os.toNat) (child := child) (show S.length < 1024 by omega)
    exact .inr ⟨sf, hex.trans hsf, (Resume.call_output hsf).trans rfl⟩

/-- **The `STATICCALL`, from any result**: as `call_any`. -/
theorem staticcall_any {b : Devm} {M : Mem} {G pc : Nat} {xl : Xlot} {ex : Execution}
    {g T ii is oi os : B256} {A : Adr} (hA : T.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (hnd : getDelegatedCodeAddress (b.getCode A) = none) (hS : S.length ≤ 1000)
    (h_run : Ninst.StepRun pc sevm (St b (g :: T :: ii :: is :: oi :: os :: S) M G)
      (.exec .staticcall) xl ex) :
    (∃ e : EvmError × Devm, ex = .error e ∧
      ((G + calculateMemoryGasCost M.size < sevm.benvStat.rules.gas.accessCost A b.accessedAddresses +
          calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) ∧
        e.2.output = b.output) ∨ ¬ Ordinary (.error e))) ∨
      ∃ d', ex = .ok d' ∧ d'.output = b.output := by
  simp only [Ninst.StepRun, Ninst.step_exec, XStep.run_toStep, Xinst.step,
    Bind.bind, Except.bind, hfork.rules_stateGas_none, hfork.rules_access] at h_run
  rw [show (St b (g :: T :: ii :: is :: oi :: os :: S) M G).pop =
    .ok (g, St b (T :: ii :: is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (T :: ii :: is :: oi :: os :: S) M G).popToAdr =
    .ok (A, St b (ii :: is :: oi :: os :: S) M G) from by rw [← hA]; rfl] at h_run
  simp only at h_run
  rw [show (St b (ii :: is :: oi :: os :: S) M G).popToNat =
    .ok (ii.toNat, St b (is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (is :: oi :: os :: S) M G).popToNat =
    .ok (is.toNat, St b (oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (oi :: os :: S) M G).popToNat =
    .ok (oi.toNat, St b (os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (os :: S) M G).popToNat =
    .ok (os.toNat, St b S M G) from rfl] at h_run
  simp only at h_run
  rw [show addAccessedAddress (St b S M G) A = St (addAccessedAddress b A) S M G from rfl] at h_run
  rw [accessDelegation_none_St (b := addAccessedAddress b A) hnd] at h_run
  simp only at h_run
  have hext : (St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) -
        calculateMemoryGasCost M.size := rfl
  have hmono := calculateMemoryGasCost_mono
    (memExtsSize_ge M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
  split at h_run
  · rename_i e' hcharge
    left
    refine ⟨e', XStep.run_ofExcept_error h_run, Or.inl ⟨?_, (chargeGas_err hcharge).2⟩⟩
    have h1 : G < sevm.benvStat.rules.gas.accessCost A b.accessedAddresses +
        (St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] :=
      msgCall_lt (chargeGas_err hcharge).1
    omega
  rename_i v hcharge
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St (addAccessedAddress b A) S M Gv :=
    ⟨_, Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas hcharge)⟩
  by_cases hdepth : sevm.depth = 0
  · simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_true] at h_run
    rw [Devm.push_eq_ok] at h_run
    · simp only [bind, Except.bind, XStep.Run] at h_run
      exact .inr ⟨_, h_run.2, rfl⟩
    · show S.length < 1024
      omega
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨r, hrf, hex⟩
  rcases r with p | child
  · obtain ⟨dv, hdv⟩ := resume_call_err (parent := ((St (addAccessedAddress b A) S M Gv).memExtends
      [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData []) (oi := oi.toNat)
      (os := os.toNat) p
    exact .inl ⟨_, hex.trans hdv, Or.inr (not_ordinary (runFrame_ofCall_error hrf))⟩
  · obtain ⟨sf, hsf⟩ := resume_call_ok (parent := ((St (addAccessedAddress b A) S M Gv).memExtends
      [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData []) (oi := oi.toNat)
      (os := os.toNat) (child := child) (show S.length < 1024 by omega)
    exact .inr ⟨sf, hex.trans hsf, (Resume.call_output hsf).trans rfl⟩

/-- The memory both windows of a call reach is priced within `memW W`. -/
theorem call_mem_W {M : Mem} {ii is oi os : B256} (hm : M.size ≤ 32 * W)
    (hzi : ii.toNat + is.toNat ≤ 32 * W) (hzo : oi.toNat + os.toNat ≤ 32 * W) :
    calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) ≤
      memW W := by
  apply calculateMemoryGasCost_mono
  simp only [memExtsSize]
  exact memExtSize_W (memExtSize_W hm hzi) hzo

/-- **A value-free `CALL` to a pinned callee, as a `RunE` step.**  The frame stops at the call's
own charge (at most 2,600 for the access, plus memory within `memW W`), or ends on the
non-consensus channel, or the call goes through with the charge of `cost_callK`: the walk goes on
with one word in place of the seven operands, the return data within `n`, every nonempty code and
every byte outside the output window kept, and the output still empty. -/
theorem es_callK {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat} (hA : T.toAdr = A)
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C false Dp B)
    (hO : CalleeOutK K A C false Dp n) (hK : CodesAt K d.state) (hC : d.getCode A = C)
    (hnd : getDelegatedCodeAddress C = none) (hst : sevm.isStatic = false)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (run : RunE fs sevm d (.next (.exec .call) f) o)
    (hs : d.stack = g :: T :: 0 :: ii :: is :: oi :: os :: S) (hS : S.length ≤ 1000)
    (hD : Dp (img.sliceD ii.toNat is.toNat 0))
    (hzi : ii.toNat + is.toNat ≤ 32 * W) (hzo : oi.toNat + os.toNat ≤ 32 * W) :
    Stopped W 2600 (adj d) o ∨ (∃ e, o = .done (.error e) ∧ ¬ Ordinary (.error e)) ∨
      ∃ d' w img', d'.stack = w :: S ∧
        adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + B is.toNat) ∧
        d'.returnData.length ≤ n ∧ CodeKeep d d' ∧ AMem W d'.memory img' ∧ d'.output = [] ∧
        Keep 0 oi.toNat img img' ∧ (∀ c, Keep (oi.toNat + os.toNat) c img img') ∧
        RunE fs sevm d' f o := by
  have hnd' : getDelegatedCodeAddress (d.getCode A) = none := by rw [hC]; exact hnd
  rcases re_next run with ⟨e, rfl, hstop, -⟩ | ⟨d', h, run'⟩
  · obtain ⟨xl, -, pc, hr⟩ := hstop
    rw [St.self hs rfl] at hr
    rcases call_any hA hfork hnd' hS hr with ⟨e', he, hcase⟩ | ⟨d', he, -⟩
    · cases he
      rcases hcase with ⟨hlt, hout⟩ | hno
      · left
        have hW := call_mem_W hm.2.2 hzi hzo
        have hac := Blanc.Lift.BrainChain.SlhAcct.accessCost_le hfork A d.accessedAddresses
        refine ⟨?_, _, rfl, hout.trans ho⟩
        unfold adj phi
        omega
      · exact .inr (.inl ⟨_, rfl, hno⟩)
    · cases he
  · right; right
    have hkeep := codeKeep_run h
    have hout : d'.output = [] := by
      obtain ⟨xl, -, pc, hr⟩ := h
      rw [St.self hs rfl] at hr
      rcases call_any hA hfork hnd' hS hr with ⟨e, he, -⟩ | ⟨d'', he, ho'⟩
      · cases he
      · cases he
        exact ho'.trans ho
    rw [St.self hs rfl] at h
    have hD' : Dp (d.memory.read ii.toNat is.toNat).1 := by rw [Mem.Reads.read hm.1]; exact hD
    obtain ⟨hc, ⟨w, hw⟩, hmem, hrd⟩ := cost_callK hA hfork hB hO hK hC hnd hst hD' h
    obtain ⟨img', hm', hk1, hk2⟩ := callMem_img hm hzi hzo hmem
    refine ⟨d', w, img', hw, ?_, hrd, hkeep, hm', hout, hk1, hk2, run'⟩
    rw [St.self hs rfl]
    exact hc

/-- **A `STATICCALL` to a pinned callee, as a `RunE` step**: as `es_callK`. -/
theorem es_staticK {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat} (hA : T.toAdr = A)
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C true Dp B)
    (hO : CalleeOutK K A C true Dp n) (hK : CodesAt K d.state) (hC : d.getCode A = C)
    (hnd : getDelegatedCodeAddress C = none)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (run : RunE fs sevm d (.next (.exec .staticcall) f) o)
    (hs : d.stack = g :: T :: ii :: is :: oi :: os :: S) (hS : S.length ≤ 1000)
    (hD : Dp (img.sliceD ii.toNat is.toNat 0))
    (hzi : ii.toNat + is.toNat ≤ 32 * W) (hzo : oi.toNat + os.toNat ≤ 32 * W) :
    Stopped W 2600 (adj d) o ∨ (∃ e, o = .done (.error e) ∧ ¬ Ordinary (.error e)) ∨
      ∃ d' w img', d'.stack = w :: S ∧
        adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + B is.toNat) ∧
        d'.returnData.length ≤ n ∧ CodeKeep d d' ∧ AMem W d'.memory img' ∧ d'.output = [] ∧
        Keep 0 oi.toNat img img' ∧ (∀ c, Keep (oi.toNat + os.toNat) c img img') ∧
        RunE fs sevm d' f o := by
  have hnd' : getDelegatedCodeAddress (d.getCode A) = none := by rw [hC]; exact hnd
  rcases re_next run with ⟨e, rfl, hstop, -⟩ | ⟨d', h, run'⟩
  · obtain ⟨xl, -, pc, hr⟩ := hstop
    rw [St.self hs rfl] at hr
    rcases staticcall_any hA hfork hnd' hS hr with ⟨e', he, hcase⟩ | ⟨d', he, -⟩
    · cases he
      rcases hcase with ⟨hlt, hout⟩ | hno
      · left
        have hW := call_mem_W hm.2.2 hzi hzo
        have hac := Blanc.Lift.BrainChain.SlhAcct.accessCost_le hfork A d.accessedAddresses
        refine ⟨?_, _, rfl, hout.trans ho⟩
        unfold adj phi
        omega
      · exact .inr (.inl ⟨_, rfl, hno⟩)
    · cases he
  · right; right
    have hkeep := codeKeep_run h
    have hout : d'.output = [] := by
      obtain ⟨xl, -, pc, hr⟩ := h
      rw [St.self hs rfl] at hr
      rcases staticcall_any hA hfork hnd' hS hr with ⟨e, he, -⟩ | ⟨d'', he, ho'⟩
      · cases he
      · cases he
        exact ho'.trans ho
    rw [St.self hs rfl] at h
    have hD' : Dp (d.memory.read ii.toNat is.toNat).1 := by rw [Mem.Reads.read hm.1]; exact hD
    obtain ⟨hc, ⟨w, hw⟩, hmem, hrd⟩ := cost_staticcallK hA hfork hB hO hK hC hnd hD' h
    obtain ⟨img', hm', hk1, hk2⟩ := callMem_img hm hzi hzo hmem
    refine ⟨d', w, img', hw, ?_, hrd, hkeep, hm', hout, hk1, hk2, run'⟩
    rw [St.self hs rfl]
    exact hc

/-- A frame that ends on the non-consensus channel meets any goal: `Fine` asks nothing of it. -/
theorem goal_nonord {a B n : Nat} {R : Devm → Prop}
    (h : ∃ e : EvmError × Devm, o = .done (.error e) ∧ ¬ Ordinary (.error e)) :
    Goal a B n R o := by
  obtain ⟨e, rfl, hn⟩ := h
  exact fun ho => absurd ho hn

end Blanc.Lift.BrainChain.SlhCallee
