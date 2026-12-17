import Blanc.Lift.BrainChain.SlhAcctLift.Check
import Blanc.Lift.BrainChain.SlhGas.Run
import Blanc.ExecutionTraceWarmth

/-!
# The account's bytes, lifted, and the frame it hands the verifier

`SlhAcct/Code.lean` holds the 8,974 runtime bytes of `SlhAgentAccount` as the bound run deployed
it (its six immutable words filled in); `SlhAcctLift` is the certificate Blanc's patched lifter
produces for them, checked against the bytes by `cert_check`.  `acct_runX` is the account's
counterpart of the verifier's bridge: every successful execution of the account from pc 0 is a
`RunX` of the certificate's entry 0, every control step charged exactly.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas

/-- The account's lifted program. -/
abbrev accountProg : List SFunc := SlhAcctLift.cert.prog

/-- **The account's bridge.**  A successful execution of the account's runtime from pc 0, on a
fork without state gas, is a run of its certificate's entry 0 whose control steps charge
exactly. -/
theorem acct_runX {sevm : Sevm} {pre post : Devm} (hcode : sevm.code = SlhAcct.code)
    (hsg : sevm.benvStat.rules.stateGas = none) (exc : Exec 0 sevm pre (.ok post)) :
    RunX accountProg sevm pre SlhAcctLift.t_0000_c0 (.halted post) :=
  runX_of_exec SlhAcctLift.cert_check hcode hsg exc

/-! ## The verifier's frame, seen from its caller -/

/-- **The verifier's frame, from the caller's side.**  A message carrying no value whose code is
the verifier's 19,911 bytes, at an address that is not a precompile, on a covered fork, with
address 2 warm and undelegated: a run of it that ends clean spent at most `gasMax` =
11,063,071 of the message's gas.  This is `verifier_gas` read through Jaune's frame relation. -/
theorem processMessage_verifier_gas {msg : Msg} {V : Adr} {xl : Xlot} {child : Devm}
    (hcode : msg.code = SlhCap.code) (hca : msg.codeAddress = some V)
    (hnp : decide (msg.benv.stat.rules.isPrecomp V) = false)
    (hv : msg.value = 0)
    (hpre : decide (msg.benv.stat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork msg.benv.stat.fork)
    (hdel : getDelegatedCodeAddress (msg.benv.state.get 2).code = none)
    (hacc : (2 : Adr) ∈ msg.accessedAddresses)
    (hfill : xl.Filled) (hpm : ProcessMessage msg xl (.ok child))
    (hclean : child.error.isSome = false) :
    msg.gas ≤ child.gasLeft + gasMax := by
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
  obtain ⟨evm, rfl, hcase⟩ := processMessage.settle_ok_cases hset.symm
  rw [hfork.rules_stateGas_none] at hh
  rcases hcase with ⟨hbad, hpost⟩ | ⟨hok, hpost⟩
  · subst hpost
    change evm.error.isSome = false at hclean
    rw [hbad] at hclean
    exact Bool.noConfusion hclean
  subst hpost
  show msg.gas ≤ evm.gasLeft + gasMax
  have hpost : ex' = .ok evm := by
    rcases ex' with ⟨err, e⟩ | e
    · exfalso
      cases err <;> simp only [executeCode.handleErrorWith, executeCode.handleError,
        reduceCtorEq, Except.ok.injEq] at hh <;> subst hh <;> exact hok rfl
    · simp only [executeCode.handleErrorWith, executeCode.handleError, Except.ok.injEq] at hh
      rw [hh]
  subst hpost
  have hg := (verifier_gas (sevm := initSevm msg) (msg := msg) hcode hfork.rules_stateGas_none
    hpre hfork hdel hacc exc).1
  omega

/-- The verifier's bytes are not a delegation designator (they are not 23 bytes long). -/
theorem slhcap_not_delegation : getDelegatedCodeAddress SlhCap.code = none := by
  unfold getDelegatedCodeAddress
  rw [ite_eq_right_iff.mpr]
  intro h
  have : SlhCap.code.size = 19911 := by decide +kernel
  rw [h.1] at this
  exact absurd this (by decide)

variable {sevm : Sevm}

/-- **The account's `STATICCALL` to the verifier, charged.**  A step from
`St b (g :: V :: ii :: is :: oi :: os :: S)` on a covered fork, where `V` names an address `A`
that is not a precompile and whose code is the verifier's bytes, in a frame where address 2 is
warm and undelegated, that pushed a nonzero flag lowers `adj` by at most the access charge of
`A` (100 warm, the schedule's cold charge otherwise) plus `gasMax`.  The forwarded gas comes back
less what the verifier's frame spent, which `processMessage_verifier_gas` bounds; the expansion
of both windows is in the memory term of `adj`. -/
theorem cost_staticcall_verifier_St {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g V ii is oi os w : B256} {A : Adr} (hA : V.toAdr = A)
    (hnodeleg : getDelegatedCodeAddress (b.getCode 2) = none)
    (hwarm : (2 : Adr) ∈ b.accessedAddresses)
    (hcodeV : b.getCode A = SlhCap.code)
    (hnp : decide (sevm.benvStat.rules.isPrecomp A) = false)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (g :: V :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d)
    (hw : d.stack = w :: S) (hw0 : w ≠ 0) :
    adj (St b (g :: V :: ii :: is :: oi :: os :: S) M G) ≤
      adj d + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses + gasMax) := by
  rcases h with ⟨xl, h_fill, pc, h_run⟩
  have hdeleg : sevm.benvStat.rules.delegationEnabled = true :=
    hfork.cases (motive := fun f => (Fork.ruleSet f).delegationEnabled = true) rfl rfl rfl rfl
  simp only [Ninst.StepRun, Ninst.step_exec, XStep.run_toStep, Xinst.step,
    Bind.bind, Except.bind, hfork.rules_stateGas_none, hfork.rules_access,
    ForkRules.accessDelegation_enabled hdeleg] at h_run
  rw [show (St b (g :: V :: ii :: is :: oi :: os :: S) M G).pop =
    .ok (g, St b (V :: ii :: is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (V :: ii :: is :: oi :: os :: S) M G).popToAdr =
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
  have hAD : sevm.benvStat.rules.gas.accessDelegation (addAccessedAddress (St b S M G) A) A =
      ⟨false, A, b.getCode A, 0, addAccessedAddress (St b S M G) A⟩ := by
    unfold GasSchedule.accessDelegation
    simp only [show (addAccessedAddress (St b S M G) A).state.getCode A = b.getCode A from rfl,
      hcodeV, slhcap_not_delegation]
  rw [hAD] at h_run
  simp only at h_run
  split at h_run
  · cases XStep.run_ofExcept_error h_run
  rename_i v hcharge
  have hcost := Devm.gasLeft_of_chargeGas hcharge
  rw [calculateMsgCallGas_zero_value_cost] at hcost
  by_cases hdepth : sevm.depth = 0
  · exfalso
    simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_true] at h_run
    simp only [bind, Except.bind] at h_run
    split at h_run
    · simp only [XStep.Run, ExceptT.stM_eq, reduceCtorEq, and_false] at h_run
    · rename_i d' hp
      split at hp
      · cases hp
      · rename_i d'' hpush
        cases hp
        simp only [XStep.Run, Except.ok.injEq] at h_run
        rw [h_run.2, Devm.eq_of_push_ok hpush] at hw
        exact hw0 (List.cons.inj hw).1.symm
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨ex', run_pm₀, h_split⟩
  rcases ex' with err' | child
  · cases Resume.call_run_error h_split.symm
  have hsplit := h_split.symm
  have hstk := Resume.call_stack_flag hsplit
  have hclean : child.error.isSome = false := by
    cases e : child.error.isSome with
    | false => rfl
    | true =>
      rw [e] at hstk
      simp only [↓reduceIte] at hstk
      rw [hw] at hstk
      exact absurd (List.cons.inj hstk).1 hw0
  have hb' : addAccessedAddress (St b S M G) A = St (addAccessedAddress b A) S M G := rfl
  rw [hb'] at hcharge
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St (addAccessedAddress b A) S M Gv :=
    ⟨_, Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas hcharge)⟩
  set P := ((St (addAccessedAddress b A) S M Gv).memExtends
    [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData [] with hP
  set gas := (calculateMsgCallGas 0 g.toNat (addAccessedAddress (St b S M G) A).gasLeft
    ((St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
    (sevm.benvStat.rules.gas.accessCost A (St b S M G).accessedAddresses + 0)).2 with hgas
  have hacc2 : (2 : Adr) ∈ P.accessedAddresses := Std.HashSet.mem_insert.mpr (Or.inr hwarm)
  have hchild : gas ≤ child.gasLeft + gasMax :=
    processMessage_verifier_gas (V := A) (hpm := run_pm₀) (hfill := h_fill) (hclean := hclean)
      (hcode := by exact hcodeV) (hca := rfl) (hnp := by exact hnp) (hv := rfl)
      (hpre := by exact hpre) (hfork := by exact hfork) (hdel := by exact hnodeleg)
      (hacc := by exact hacc2)
  obtain ⟨hg, hm⟩ := Resume.call_ok_parts hsplit hclean
  have hext : (St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) -
        calculateMemoryGasCost M.size := rfl
  have hmono := calculateMemoryGasCost_mono
    (memExtsSize_ge M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
  have hsz : calculateMemoryGasCost d.memory.size =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) := by
    rw [hm, calc_write']
    show calculateMemoryGasCost (memExtSize (memExtSize (memExtSize M.size ii.toNat is.toNat)
      oi.toNat os.toNat) oi.toNat (List.take os.toNat child.output).length) = _
    rw [memExtSize_absorb _ _ _ _ (List.length_take_le _ _)]
    rfl
  have hac : sevm.benvStat.rules.gas.accessCost A (St b S M G).accessedAddresses =
      sevm.benvStat.rules.gas.accessCost A b.accessedAddresses := rfl
  rw [hac] at hcost hgas
  unfold adj phi
  rw [hsz, hg]
  simp only [St.gasLeft, St.memory] at hcost ⊢
  change G = Gv + _ at hcost
  change G + _ ≤ Gv + child.gasLeft + _ + _
  omega

/-- **The account's `STATICCALL` to the verifier, charged**, from any state whose stack starts
with the call's six operands. -/
theorem cost_staticcall_verifier {d d' : Devm} {S : List B256} {g V ii is oi os w : B256}
    {A : Adr} (hA : V.toAdr = A) (hr : Ready d) (hcodeV : d.getCode A = SlhCap.code)
    (hnp : decide (sevm.benvStat.rules.isPrecomp A) = false)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (hs : d.stack = g :: V :: ii :: is :: oi :: os :: S)
    (h : Ninst.Run sevm d (.exec .staticcall) d')
    (hw : d'.stack = w :: S) (hw0 : w ≠ 0) :
    adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + gasMax) := by
  rw [St.self hs rfl] at h ⊢
  exact cost_staticcall_verifier_St hA hr.1 hr.2 hcodeV hnp hpre hfork h hw hw0

/-- On a covered fork an account access costs at most 2,600. -/
theorem accessCost_le (hfork : CoveredFork sevm.benvStat.fork) (A : Adr) (s : AdrSet) :
    sevm.benvStat.rules.gas.accessCost A s ≤ 2600 := by
  unfold GasSchedule.accessCost
  split
  · decide
  · exact hfork.cases (motive := fun f => (Fork.ruleSet f).gas.coldAccountAccess ≤ 2600)
      (by decide) (by decide) (by decide) (by decide)

/-- **Every frame a transaction enters starts with address 2 warm** (EIP-2929 pre-warms the
precompiles, and a frame's accessed set only grows): the account's frame, and the verifier's
frame it calls, in particular.  Blanc's `TransactionTrace.rawFrames_precompile_warm` at `a = 2`. -/
theorem tx_frames_warm2 {benv : Benv} {bout : BlockOutput} {tx : Tx} {index : Nat}
    {state : State} {bout' : BlockOutput}
    (trace : ExecutionTrace.TransactionTrace benv bout tx index state bout')
    (hfork : CoveredFork benv.stat.fork) (hpre : decide (benv.stat.rules.isPrecomp 2) = true) :
    ∀ root ∈ trace.rawFrames, (2 : Adr) ∈ root.devm.accessedAddresses :=
  ExecutionTrace.TransactionTrace.rawFrames_precompile_warm trace hfork (of_decide_eq_true hpre)

end Blanc.Lift.BrainChain.SlhAcct
