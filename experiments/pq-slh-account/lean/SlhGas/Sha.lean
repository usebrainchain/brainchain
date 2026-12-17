import Blanc.Lift.BrainChain.SlhGas.Cost
import Blanc.Lift.InvWalkSha
import Blanc.ExecutionWarmth

/-!
# The charge of a `STATICCALL` to SHA-256

A successful `STATICCALL` to the SHA-256 precompile at address 2, on a covered fork with the
address warm and undelegated, that pushed a nonzero flag lowers the adjusted gas `adj` by
exactly `100 + 60 + 12 × ⌈len / 32⌉`: the warm access, and the precompile's charge for an input
of `len` bytes.  The 63/64 forwarded to the child comes back less the precompile's charge, and
the expansion of both windows is in the memory term of `adj`.

A flag of `0` (a failed child, or depth 0) is not covered: the verifier reverts on it.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift

variable {sevm : Sevm}

/-- What a frame needs for its SHA-256 calls to be priced: address 2 undelegated and warm. -/
def Ready (d : Devm) : Prop :=
  getDelegatedCodeAddress (d.getCode 2) = none ∧ (2 : Adr) ∈ d.accessedAddresses

/-- The precompile's charge for an input of `n` bytes. -/
def shaCost (n : Nat) : Nat := 60 + 12 * ceilDiv n 32

/-- **A clean SHA-256 child** paid exactly its charge out of the gas it was given. -/
theorem processMessage_sha256_clean_gas
    {parent child : Devm} {gas : Nat} {calldata : Bytes} {code : ByteArray} {xl : Xlot}
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hpm : ProcessMessage
      (callMsg sevm parent gas 0 sevm.currentTarget 2 2 true true calldata code false) xl
        (.ok child))
    (hclean : child.error.isSome = false) :
    child.gasLeft + shaCost calldata.length = gas := by
  obtain ⟨r0, hbody, hset⟩ := ProcessMessage.iff_body.mp hpm
  unfold FrameBody at hbody
  rw [Msg.benvAfterTransfer_of_value_zero (by rfl)] at hbody
  have hca : ((callMsg sevm parent gas 0 sevm.currentTarget 2 2 true true calldata code
      false).withBenv (callMsg sevm parent gas 0 sevm.currentTarget 2 2 true true calldata code
        false).benv).codeAddress = some 2 := rfl
  rcases of_executeCode_someCode hca hbody with hpc | hinterp
  · have hexec := hpc.2.2
    change executeCode.handleErrorWith _ (applyPrecompResult _ (executeSha256 _)) = r0 at hexec
    unfold executeSha256 PrecompResult.chargeGas at hexec
    dsimp only at hexec
    split at hexec
    · rename_i hgas
      simp only [applyPrecompResult, executeCode.handleErrorWith] at hexec
      split at hexec <;>
        simp only [executeCode.handleError, executeCode.handleErrorAmsterdam] at hexec
      all_goals
        rw [← hexec] at hset
        unfold processMessage.settle at hset
        simp only [bind, Except.bind, Option.isSome] at hset
        injection hset with hchild
        subst child
        change 60 + 12 * ceilDiv calldata.length 32 ≤ gas at hgas
        change gas - shaCost calldata.length + shaCost calldata.length = gas
        unfold shaCost
        omega
    · simp only [applyPrecompResult, executeCode.handleErrorWith] at hexec
      split at hexec <;>
        simp only [executeCode.handleError, executeCode.handleErrorAmsterdam] at hexec
      all_goals
        rw [← hexec] at hset
        unfold processMessage.settle at hset
        simp only [bind, Except.bind, Option.isSome] at hset
        injection hset with hchild
        subst child
        change true = false at hclean
        contradiction
  · exact False.elim (hinterp.1 hpre)

/-- A `CALL` resumption with a clean child: the parent gets the child's gas back, pushes `1`
and writes the output window. -/
theorem Resume.call_ok_parts {parent child sf : Devm} {oi os : Nat}
    (h : (Resume.call parent oi os).run (.ok child) = .ok sf) (hc : child.error.isSome = false) :
    sf.gasLeft = parent.gasLeft + child.gasLeft ∧
      sf.memory = parent.memory.write oi (child.output.take os) := by
  unfold Resume.run liftToExecution at h
  simp only [bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte] at h
  rcases hp : (incorporateChildOnSuccess parent child child.output).push 1 with _ | d' <;>
    rw [hp] at h
  · cases h
  · cases h
    rw [Devm.eq_of_push_ok hp]
    exact ⟨rfl, rfl⟩

/-- Writing at most `os` bytes at `oi` into memory already extended over `[oi, oi + os)` does
not grow it. -/
theorem memExtSize_absorb (X oi os n : Nat) (hn : n ≤ os) :
    memExtSize (memExtSize X oi os) oi n = memExtSize X oi os := by
  by_cases h0 : n = 0
  · simp only [memExtSize, h0, ↓reduceIte]
  · have hos : os ≠ 0 := by omega
    simp only [memExtSize, h0, hos, ↓reduceIte, ceilDiv_eq]
    have := Nat.le_max_right ((X + 31) / 32) ((oi + os + 31) / 32)
    have h2 : (32 * max ((X + 31) / 32) ((oi + os + 31) / 32) + 31) / 32 =
        max ((X + 31) / 32) ((oi + os + 31) / 32) := by omega
    rw [h2]
    have : (oi + n + 31) / 32 ≤ (oi + os + 31) / 32 := Nat.div_le_div_right (by omega)
    rw [Nat.max_eq_left (by omega)]

/-- **A `STATICCALL` to SHA-256 keeps the frame ready**, whatever flag it pushed: a precompile
child changes no code, and the accessed set only grows. -/
theorem ready_staticcall_sha_St {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g ii is oi os : B256}
    (hnodeleg : getDelegatedCodeAddress (b.getCode 2) = none)
    (hwarm : (2 : Adr) ∈ b.accessedAddresses)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (g :: 2 :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d) :
    Ready d := by
  rcases h with ⟨xl, h_fill, pc, h_run⟩
  have hdeleg : sevm.benvStat.rules.delegationEnabled = true :=
    hfork.cases (motive := fun f => (Fork.ruleSet f).delegationEnabled = true) rfl rfl rfl rfl
  simp only [Ninst.StepRun, Ninst.step_exec, XStep.run_toStep, Xinst.step,
    Bind.bind, Except.bind, hfork.rules_stateGas_none, hfork.rules_access,
    ForkRules.accessDelegation_enabled hdeleg] at h_run
  rw [show (St b (g :: 2 :: ii :: is :: oi :: os :: S) M G).pop =
    .ok (g, St b (2 :: ii :: is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (2 :: ii :: is :: oi :: os :: S) M G).popToAdr =
    .ok ((2 : Adr), St b (ii :: is :: oi :: os :: S) M G) from rfl] at h_run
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
  have hAD : sevm.benvStat.rules.gas.accessDelegation (addAccessedAddress (St b S M G) 2) 2 =
      ⟨false, 2, b.getCode 2, 0, addAccessedAddress (St b S M G) 2⟩ := by
    unfold GasSchedule.accessDelegation
    simp only [show (addAccessedAddress (St b S M G) 2).state.getCode 2 = b.getCode 2 from rfl,
      hnodeleg]
  have hA : addAccessedAddress (St b S M G) 2 = St b S M G :=
    addAccessedAddress_eq_self_of_mem hwarm
  rw [hAD, hA] at h_run
  simp only at h_run
  split at h_run
  · cases XStep.run_ofExcept_error h_run
  rename_i v hcharge
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St b S M Gv :=
    ⟨_, Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas hcharge)⟩
  by_cases hdepth : sevm.depth = 0
  · simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_true] at h_run
    simp only [bind, Except.bind] at h_run
    split at h_run
    · simp only [XStep.Run, ExceptT.stM_eq, reduceCtorEq, and_false] at h_run
    · rename_i d' hp
      split at hp
      · cases hp
      · rename_i d'' hpush
        cases hp
        simp only [XStep.Run, Except.ok.injEq] at h_run
        rw [h_run.2, Devm.eq_of_push_ok hpush]
        exact ⟨hnodeleg, hwarm⟩
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨ex', run_pm₀, h_split⟩
  rcases ex' with err' | child
  · cases Resume.call_run_error h_split.symm
  have hsplit := h_split.symm
  set P := ((St b S M Gv).memExtends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData
    [] with hP
  obtain ⟨gas, pm⟩ : ∃ gas, ProcessMessage (callMsg sevm P gas 0 sevm.currentTarget 2 2 true
      true (Array.sliceD P.memory.data ii.toNat is.toNat 0) (b.getCode 2) false) xl (.ok child) :=
    ⟨_, by simpa only [ProcessMessage, St.gasLeft, add_zero] using run_pm₀⟩
  refine ⟨?_, ?_⟩
  · rw [getCode_eq_of_state_eq (Resume.call_state hsplit) 2,
      code_of_processMessage_staticPrecomp hpre pm 2]
    exact hnodeleg
  · exact Resume.run_call_accGrow P oi.toNat os.toNat (.ok child) d hsplit 2 hwarm

/-- **`STATICCALL` to SHA-256, charged.**  A step from `St b (g :: 2 :: ii :: is :: oi :: os :: S)`
that pushed a nonzero flag lowers `adj` by `100 + shaCost is`. -/
theorem cost_staticcall_sha_St {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g ii is oi os w : B256}
    (hnodeleg : getDelegatedCodeAddress (b.getCode 2) = none)
    (hwarm : (2 : Adr) ∈ b.accessedAddresses)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (g :: 2 :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d)
    (hw : d.stack = w :: S) (hw0 : w ≠ 0) :
    adj (St b (g :: 2 :: ii :: is :: oi :: os :: S) M G) = adj d + (100 + shaCost is.toNat) ∧
      Ready d ∧
      ∃ out, d.memory = (M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).write oi.toNat out ∧
        out.length ≤ os.toNat := by
  rcases h with ⟨xl, h_fill, pc, h_run⟩
  have hdeleg : sevm.benvStat.rules.delegationEnabled = true :=
    hfork.cases (motive := fun f => (Fork.ruleSet f).delegationEnabled = true) rfl rfl rfl rfl
  simp only [Ninst.StepRun, Ninst.step_exec, XStep.run_toStep, Xinst.step,
    Bind.bind, Except.bind, hfork.rules_stateGas_none, hfork.rules_access,
    ForkRules.accessDelegation_enabled hdeleg] at h_run
  rw [show (St b (g :: 2 :: ii :: is :: oi :: os :: S) M G).pop =
    .ok (g, St b (2 :: ii :: is :: oi :: os :: S) M G) from rfl] at h_run
  simp only at h_run
  rw [show (St b (2 :: ii :: is :: oi :: os :: S) M G).popToAdr =
    .ok ((2 : Adr), St b (ii :: is :: oi :: os :: S) M G) from rfl] at h_run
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
  have hAD : sevm.benvStat.rules.gas.accessDelegation (addAccessedAddress (St b S M G) 2) 2 =
      ⟨false, 2, b.getCode 2, 0, addAccessedAddress (St b S M G) 2⟩ := by
    unfold GasSchedule.accessDelegation
    simp only [show (addAccessedAddress (St b S M G) 2).state.getCode 2 = b.getCode 2 from rfl,
      hnodeleg]
  have hA : addAccessedAddress (St b S M G) 2 = St b S M G :=
    addAccessedAddress_eq_self_of_mem hwarm
  rw [hAD, hA] at h_run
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
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St b S M Gv :=
    ⟨_, Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas hcharge)⟩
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
  set P := ((St b S M Gv).memExtends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData
    [] with hP
  have hcd : Array.sliceD P.memory.data ii.toNat is.toNat 0 = (M.read ii.toNat is.toNat).1 := rfl
  rw [hcd] at run_pm₀
  obtain ⟨gas, pm, hgas⟩ : ∃ gas, ProcessMessage (callMsg sevm P gas 0 sevm.currentTarget 2 2 true
      true (M.read ii.toNat is.toNat).1 (b.getCode 2) false) xl (.ok child) ∧
      gas = (calculateMsgCallGas 0 g.toNat (St b S M G).gasLeft
        ((St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
        (sevm.benvStat.rules.gas.accessCost 2 (St b S M G).accessedAddresses + 0)).2 :=
    ⟨_, by simpa only [ProcessMessage, St.gasLeft, add_zero] using run_pm₀, rfl⟩
  have hlen : (M.read ii.toNat is.toNat).1.length = is.toNat := by
    show (Array.sliceD M.data ii.toNat is.toNat 0).length = is.toNat
    rw [Array.sliceD_eq_map, List.length_map, List.length_range]
  have hchild := processMessage_sha256_clean_gas hpre pm hclean
  rw [hlen] at hchild
  obtain ⟨hg, hm⟩ := Resume.call_ok_parts hsplit hclean
  have hacc : sevm.benvStat.rules.gas.accessCost 2 (St b S M G).accessedAddresses = 100 := by
    simp only [GasSchedule.accessCost, show (2 : Adr) ∈ (St b S M G).accessedAddresses from hwarm,
      ↓reduceIte, gasWarmAccess]
  rw [hacc] at hcost hgas
  rw [← hgas] at hcost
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
  have hready : Ready d := by
    obtain ⟨hra, -⟩ := Resume.call_ok_meta hsplit hclean
    refine ⟨?_, ?_⟩
    · rw [getCode_eq_of_state_eq (Resume.call_state hsplit) 2,
        code_of_processMessage_staticPrecomp hpre pm 2]
      exact hnodeleg
    · rw [hra]
      exact Std.HashSet.mem_union_of_left hwarm
  refine ⟨?_, hready, _, hm, List.length_take_le _ _⟩
  unfold adj phi
  rw [hsz, hg]
  simp only [St.gasLeft, St.memory] at hcost ⊢
  change G = Gv + _ at hcost
  change G + _ = Gv + child.gasLeft + _ + _
  omega

/-- **`STATICCALL` to SHA-256, charged**, from any state whose stack starts with the call's six
operands. -/
theorem ready_staticcall_sha {d d' : Devm} {S : List B256} {g ii is oi os : B256}
    (hr : Ready d)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (hs : d.stack = g :: 2 :: ii :: is :: oi :: os :: S)
    (h : Ninst.Run sevm d (.exec .staticcall) d') : Ready d' := by
  rw [St.self hs rfl] at h
  exact ready_staticcall_sha_St hr.1 hr.2 hpre hfork h

theorem cost_staticcall_sha {d d' : Devm} {S : List B256} {g ii is oi os w : B256}
    (hr : Ready d)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (hs : d.stack = g :: 2 :: ii :: is :: oi :: os :: S)
    (h : Ninst.Run sevm d (.exec .staticcall) d')
    (hw : d'.stack = w :: S) (hw0 : w ≠ 0) :
    adj d = adj d' + (100 + shaCost is.toNat) ∧ Ready d' := by
  rw [St.self hs rfl] at h ⊢
  have e := cost_staticcall_sha_St hr.1 hr.2 hpre hfork h hw hw0
  exact ⟨e.1, e.2.1⟩

/-- A successful `STATICCALL` to SHA-256 writes its output at `oi` over the memory extended to
cover the input and output windows, and nowhere else. -/
theorem mem_staticcall_sha {d d' : Devm} {S : List B256} {g ii is oi os w : B256}
    (hr : Ready d)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (hs : d.stack = g :: 2 :: ii :: is :: oi :: os :: S)
    (h : Ninst.Run sevm d (.exec .staticcall) d')
    (hw : d'.stack = w :: S) (hw0 : w ≠ 0) :
    ∃ out, d'.memory =
      (d.memory.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).write oi.toNat out ∧
        out.length ≤ os.toNat := by
  rw [St.self hs rfl] at h
  exact (cost_staticcall_sha_St hr.1 hr.2 hpre hfork h hw hw0).2.2

end Blanc.Lift.BrainChain.SlhGas
