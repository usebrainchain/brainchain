import Blanc.Lift.BrainChain.SlhAcct.Verify
import Blanc.Lift.BrainChain.SlhAcct.Call
import Blanc.Lift.CodeSizeWalk
import Blanc.ForwardStorageAccess
import Blanc.Lift.WalkCost

/-!
# The account's walk, continued: storage, hashes, logs, return data

`postTask` reads and writes storage, hashes, emits a log, reads a code size and copies the return
data of its token and TaskBoard calls into memory.  This file adds those steps to the walk of
`SlhAcct.Kit`, each with its charge in `adj`:

* `SLOAD` at most 2,100 and `SSTORE` at most 22,100 (`as_sload`, `as_sstore`), which keep any
  frame invariant that survives `afterSload` and `afterSstore`;
* `KECCAK256`, `LOG4`, `CHAINID`, `EXTCODESIZE`, `RETURNDATACOPY` and the final `RETURN`;
* the value-free `CALL` and the `STATICCALL` to a pinned callee (`cost_callK`, `cost_staticcallK`,
  `vn_callK`, `vn_staticRK`), charged under `CalleeGasK`, with the return data they leave bounded
  under `CalleeOutK`;
* `alloc_fp`: Solidity's `finalize_allocation` with the new free pointer it stores.

A callee's budget is pinned to what the callee is. `CallTo K A C st Dp msg` says the message goes
to `A`, runs `A`'s code `C` with `A` as its code address, carries no value, has the static flag
`st`, starts in a world whose code at each address in `K` is as `K` says, on a covered fork, with
input satisfying `Dp` (in practice a selector, `SelIs`). `CalleeGasK` and `CalleeOutK` quantify
over exactly those messages. A budget keyed only by the target address would quantify over every
code a message could carry and hold of none, and one keyed only by the input's length would cover
every function of the callee; neither can be met by a real contract.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

/-- A resumed call leaves the child's output as return data, whether the child failed or not. -/
theorem resume_call_returnData {parent child sf : Devm} {oi os : Nat}
    (h : (Resume.call parent oi os).run (.ok child) = .ok sf) : sf.returnData = child.output := by
  unfold Resume.run liftToExecution at h
  cases hc : child.error.isSome
  · simp only [bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte] at h
    rcases hp : (incorporateChildOnSuccess parent child child.output).push 1 with _ | d' <;>
      rw [hp] at h
    · cases h
    · cases h
      rw [Devm.eq_of_push_ok hp]
      rfl
  · simp only [bind, Except.bind, hc, ↓reduceIte] at h
    rcases hp : (incorporateChildOnError parent child child.output).push 0 with _ | d' <;>
      rw [hp] at h
    · cases h
    · cases h
      rw [Devm.eq_of_push_ok hp]
      rfl

/-- A message the account sends to the callee at `A`. -/
structure CallTo (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool)
    (Dp : Bytes → Prop) (msg : Msg) : Prop where
  target : msg.currentTarget = A
  code : msg.code = C
  codeAddress : msg.codeAddress = some A
  static : msg.isStatic = st
  value : msg.value = 0
  fork : CoveredFork msg.benv.stat.fork
  world : CodesAt K msg.benv.state
  data : Dp msg.data

/-- What the callee at `A` running `C` may spend on a message the account sends it, as a function
of the input size: every such message that completes, cleanly or not, leaves at least its gas less
`B n`. -/
def CalleeGasK (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool)
    (Dp : Bytes → Prop) (B : Nat → Nat) : Prop :=
  ∀ (msg : Msg) (xl : Xlot) (child : Devm), CallTo K A C st Dp msg → xl.Filled →
    ProcessMessage msg xl (.ok child) → msg.gas ≤ child.gasLeft + B msg.data.length

/-- What the callee at `A` running `C` returns to such a message: at most `n` bytes. -/
def CalleeOutK (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool)
    (Dp : Bytes → Prop) (n : Nat) : Prop :=
  ∀ (msg : Msg) (xl : Xlot) (child : Devm), CallTo K A C st Dp msg → xl.Filled →
    ProcessMessage msg xl (.ok child) → child.output.length ≤ n

theorem codes_sload (K : List (Adr × ByteArray)) :
    ∀ b k, CodesAt K b.state → CodesAt K (afterSload sevm b k).state := by
  intro b k h p hp
  exact (afterSload_getCode sevm b k p.1).trans (h p hp)

theorem codes_sstore (K : List (Adr × ByteArray)) :
    ∀ b k v, CodesAt K b.state → CodesAt K (afterSstore sevm b k v).state := by
  intro b k v h p hp
  exact (afterSstore_getCode sevm b k v p.1).trans (h p hp)

theorem codes_access (K : List (Adr × ByteArray)) :
    ∀ b A, CodesAt K b.state → CodesAt K (temporalAccountAccessBase b A).state := by
  intro b A h
  rw [temporalAccountAccessBase_state]
  exact h

/-- With no delegation at `A`, the delegation lookup a call makes passes `A`'s own code and
charges nothing. -/
theorem accessDelegation_none_St {b : Devm} {S : List B256} {M : Mem} {G : Nat} {A : Adr}
    (hnd : getDelegatedCodeAddress (b.getCode A) = none) :
    sevm.benvStat.rules.accessDelegation (St b S M G) A = ⟨false, A, b.getCode A, 0, St b S M G⟩ := by
  have hc : (St b S M G).state.getCode A = b.getCode A := rfl
  unfold ForkRules.accessDelegation
  split
  · unfold GasSchedule.accessDelegation
    simp only [hc, hnd]
  · rw [hc]

/-- **The account's value-free `CALL` to a pinned callee, charged**: with the callee's code `C` at
`A`, no delegation there, a frame that is not static, the world's code as `K` says and input as `Dp`
says, the fall in `adj` is at most the callee's access charge and `B` of the input size; the call
pushes one word, leaves at most `n` bytes of return data, and memory ends as `CallMem` says. -/
theorem cost_callK {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat}
    (hA : T.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (hB : CalleeGasK K A C false Dp B) (hO : CalleeOutK K A C false Dp n)
    (hK : CodesAt K b.state) (hC : b.getCode A = C) (hnd : getDelegatedCodeAddress C = none)
    (hst : sevm.isStatic = false) (hD : Dp (M.read ii.toNat is.toNat).1)
    (h : Ninst.Run sevm (St b (g :: T :: 0 :: ii :: is :: oi :: os :: S) M G) (.exec .call) d) :
    adj (St b (g :: T :: 0 :: ii :: is :: oi :: os :: S) M G) ≤
      adj d + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses + B is.toNat) ∧
    (∃ w, d.stack = w :: S) ∧ CallMem M ii is oi os d.memory ∧ d.returnData.length ≤ n := by
  rcases h with ⟨xl, h_fill, pc, h_run⟩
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
  have hcA : (addAccessedAddress b A).getCode A = C := hC
  rw [accessDelegation_none_St (by rw [hcA]; exact hnd), hcA] at h_run
  simp only at h_run
  have hlt : ∀ x : B256, (x < 0) = False := fun x => propext ⟨fun h => by
    rw [B256.lt_iff_toNat_lt_toNat, B256.toNat_zero] at h; exact Nat.not_lt_zero _ h, False.elim⟩
  simp only [B256.toNat_zero, or_true, ↓reduceIte, Nat.add_zero, Except.assert, hlt] at h_run
  split at h_run
  · cases XStep.run_ofExcept_error h_run
  rename_i v hcharge
  have hcost := Devm.gasLeft_of_chargeGas hcharge
  rw [calculateMsgCallGas_zero_value_cost] at hcost
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St (addAccessedAddress b A) S M Gv :=
    ⟨_, Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas hcharge)⟩
  have hext : (St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) -
        calculateMemoryGasCost M.size := rfl
  have hmono := calculateMemoryGasCost_mono
    (memExtsSize_ge M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
  have hac : sevm.benvStat.rules.gas.accessCost A (St b S M G).accessedAddresses =
      sevm.benvStat.rules.gas.accessCost A b.accessedAddresses := rfl
  rw [hac] at hcost h_run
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
        refine ⟨?_, ⟨0, rfl⟩, Or.inl rfl, Nat.zero_le _⟩
        unfold adj phi
        simp only [St.gasLeft, St.memory] at hcost ⊢
        change G = Gv + _ at hcost
        change G + _ ≤ Gv + _ + calculateMemoryGasCost
          (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) + _
        omega
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨ex', run_pm₀, h_split⟩
  rcases ex' with err' | child
  · cases Resume.call_run_error h_split.symm
  have hsplit := h_split.symm
  set P := ((St (addAccessedAddress b A) S M Gv).memExtends
    [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData [] with hP
  have hcd : Array.sliceD P.memory.data ii.toNat is.toNat 0 = (M.read ii.toNat is.toNat).1 := rfl
  rw [hcd] at run_pm₀
  obtain ⟨gas, pm, hgas⟩ : ∃ gas, ProcessMessage (callMsg sevm P gas 0 sevm.currentTarget A A true
      false (M.read ii.toNat is.toNat).1 C false) xl (.ok child) ∧
      gas = (calculateMsgCallGas 0 g.toNat (St (addAccessedAddress b A) S M G).gasLeft
        ((St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
        (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses)).2 :=
    ⟨_, by simpa only [ProcessMessage, St.gasLeft] using run_pm₀, rfl⟩
  have hto : CallTo K A C false Dp (callMsg sevm P gas 0 sevm.currentTarget A A true
      false (M.read ii.toNat is.toNat).1 C false) :=
    ⟨rfl, rfl, rfl, by simp only [callMsg, Bool.false_or, hst], rfl, hfork, hK, hD⟩
  have hlen : (M.read ii.toNat is.toNat).1.length = is.toNat := by
    show (Array.sliceD M.data ii.toNat is.toNat 0).length = is.toNat
    rw [Array.sliceD_eq_map, List.length_map, List.length_range]
  have hchild := hB _ xl child hto h_fill pm
  simp only [callMsg] at hchild
  rw [hlen] at hchild
  have hgl : d.gasLeft = P.gasLeft + child.gasLeft := by
    cases hce : child.error.isSome
    · exact (Resume.call_ok_parts hsplit hce).1
    · exact Resume.call_gasLeft_error hsplit hce
  have hm := Resume.call_run_ok_memory hsplit
  have hstk := Resume.call_stack_flag hsplit
  rw [← hgas] at hcost
  have hsz : calculateMemoryGasCost d.memory.size =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) := by
    rw [hm, calc_write']
    show calculateMemoryGasCost (memExtSize (memExtSize (memExtSize M.size ii.toNat is.toNat)
      oi.toNat os.toNat) oi.toNat (List.take os.toNat child.output).length) = _
    rw [memExtSize_absorb _ _ _ _ (List.length_take_le _ _)]
    rfl
  refine ⟨?_, ⟨_, hstk⟩, Or.inr ⟨_, hm, List.length_take_le _ _⟩, ?_⟩
  · unfold adj phi
    rw [hsz, hgl]
    simp only [St.gasLeft, St.memory] at hcost ⊢
    change G = Gv + _ at hcost
    change G + _ ≤ Gv + child.gasLeft + _ + _
    omega
  · rw [resume_call_returnData hsplit]
    exact hO _ xl child hto h_fill pm

/-- **The account's `STATICCALL` to a pinned callee, charged**: the bound of `cost_callK`, for a
static message. -/
theorem cost_staticcallK {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat}
    (hA : T.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (hB : CalleeGasK K A C true Dp B) (hO : CalleeOutK K A C true Dp n)
    (hK : CodesAt K b.state) (hC : b.getCode A = C) (hnd : getDelegatedCodeAddress C = none)
    (hD : Dp (M.read ii.toNat is.toNat).1)
    (h : Ninst.Run sevm (St b (g :: T :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d) :
    adj (St b (g :: T :: ii :: is :: oi :: os :: S) M G) ≤
      adj d + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses + B is.toNat) ∧
    (∃ w, d.stack = w :: S) ∧ CallMem M ii is oi os d.memory ∧ d.returnData.length ≤ n := by
  rcases h with ⟨xl, h_fill, pc, h_run⟩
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
  have hcA : (addAccessedAddress b A).getCode A = C := hC
  rw [accessDelegation_none_St (by rw [hcA]; exact hnd), hcA] at h_run
  simp only at h_run
  split at h_run
  · cases XStep.run_ofExcept_error h_run
  rename_i v hcharge
  have hcost := Devm.gasLeft_of_chargeGas hcharge
  rw [calculateMsgCallGas_zero_value_cost] at hcost
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St (addAccessedAddress b A) S M Gv :=
    ⟨_, Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas hcharge)⟩
  have hext : (St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) -
        calculateMemoryGasCost M.size := rfl
  have hmono := calculateMemoryGasCost_mono
    (memExtsSize_ge M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
  have hac : sevm.benvStat.rules.gas.accessCost A (St b S M G).accessedAddresses =
      sevm.benvStat.rules.gas.accessCost A b.accessedAddresses := rfl
  rw [hac] at hcost h_run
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
        refine ⟨?_, ⟨0, rfl⟩, Or.inl rfl, Nat.zero_le _⟩
        unfold adj phi
        simp only [St.gasLeft, St.memory] at hcost ⊢
        change G = Gv + _ at hcost
        change G + _ ≤ Gv + _ + calculateMemoryGasCost
          (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) + _
        omega
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨ex', run_pm₀, h_split⟩
  rcases ex' with err' | child
  · cases Resume.call_run_error h_split.symm
  have hsplit := h_split.symm
  set P := ((St (addAccessedAddress b A) S M Gv).memExtends
    [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData [] with hP
  have hcd : Array.sliceD P.memory.data ii.toNat is.toNat 0 = (M.read ii.toNat is.toNat).1 := rfl
  rw [hcd] at run_pm₀
  obtain ⟨gas, pm, hgas⟩ : ∃ gas, ProcessMessage (callMsg sevm P gas 0 sevm.currentTarget A A true
      true (M.read ii.toNat is.toNat).1 C false) xl (.ok child) ∧
      gas = (calculateMsgCallGas 0 g.toNat (St (addAccessedAddress b A) S M G).gasLeft
        ((St b S M G).extCost [(ii.toNat, is.toNat), (oi.toNat, os.toNat)])
        (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses + 0)).2 :=
    ⟨_, by simpa only [ProcessMessage, St.gasLeft] using run_pm₀, rfl⟩
  have hto : CallTo K A C true Dp (callMsg sevm P gas 0 sevm.currentTarget A A true
      true (M.read ii.toNat is.toNat).1 C false) :=
    ⟨rfl, rfl, rfl, by simp only [callMsg, Bool.true_or], rfl, hfork, hK, hD⟩
  have hlen : (M.read ii.toNat is.toNat).1.length = is.toNat := by
    show (Array.sliceD M.data ii.toNat is.toNat 0).length = is.toNat
    rw [Array.sliceD_eq_map, List.length_map, List.length_range]
  have hchild := hB _ xl child hto h_fill pm
  simp only [callMsg] at hchild
  rw [hlen] at hchild
  have hgl : d.gasLeft = P.gasLeft + child.gasLeft := by
    cases hce : child.error.isSome
    · exact (Resume.call_ok_parts hsplit hce).1
    · exact Resume.call_gasLeft_error hsplit hce
  have hm := Resume.call_run_ok_memory hsplit
  have hstk := Resume.call_stack_flag hsplit
  rw [← hgas] at hcost
  have hsz : calculateMemoryGasCost d.memory.size =
      calculateMemoryGasCost (memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]) := by
    rw [hm, calc_write']
    show calculateMemoryGasCost (memExtSize (memExtSize (memExtSize M.size ii.toNat is.toNat)
      oi.toNat os.toNat) oi.toNat (List.take os.toNat child.output).length) = _
    rw [memExtSize_absorb _ _ _ _ (List.length_take_le _ _)]
    rfl
  refine ⟨?_, ⟨_, hstk⟩, Or.inr ⟨_, hm, List.length_take_le _ _⟩, ?_⟩
  · unfold adj phi
    rw [hsz, hgl]
    simp only [St.gasLeft, St.memory] at hcost ⊢
    change G = Gv + _ at hcost
    change G + _ ≤ Gv + child.gasLeft + _ + _
    omega
  · rw [resume_call_returnData hsplit]
    exact hO _ xl child hto h_fill pm

/-- How the bytes a call writes sit in the image: every byte outside the output window is kept. -/
theorem callMem_img {M N : Mem} {ii is oi os : B256} {img : Bytes} {W : Nat} (hm : AMem W M img)
    (hzi : ii.toNat + is.toNat ≤ 32 * W) (hzo : oi.toNat + os.toNat ≤ 32 * W)
    (h : CallMem M ii is oi os N) :
    ∃ img', AMem W N img' ∧ Keep 0 oi.toNat img img' ∧
      ∀ c, Keep (oi.toNat + os.toNat) c img img' := by
  have hext : (M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).size ≤ 32 * W := by
    show memExtsSize M.size _ ≤ 32 * W
    simp only [memExtsSize]
    exact memExtSize_W (memExtSize_W hm.2.2 hzi) hzo
  rcases h with rfl | ⟨out, rfl, hlen⟩
  · exact ⟨img, ⟨Mem.Reads.extends _ hm.1, Mem.Wf.extends _ hm.2.1, hext⟩, Keep.refl _ _ _,
      fun _ => Keep.refl _ _ _⟩
  · refine ⟨Bytes.writeAt img oi.toNat out,
      ⟨Mem.Reads.write (Mem.Wf.extends _ hm.2.1) (Mem.Reads.extends _ hm.1) oi.toNat out,
        Mem.Wf.write (Mem.Wf.extends _ hm.2.1) oi.toNat out, Mem.size_write_W hext (by omega)⟩,
      (Keep.refl _ _ _).write (Or.inl (Nat.le_refl _)), fun c => (Keep.refl _ _ _).write
        (Or.inr (by omega))⟩

section Steps

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}
  {W : Nat} {I : Devm → Prop}

/-- The account's value-free `CALL` to a pinned callee, as a walk step: charged under `CalleeGasK`,
its return data bounded under `CalleeOutK`, every nonempty code kept, every byte outside the output
window kept. -/
theorem vn_callK {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat} (hA : T.toAdr = A)
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C false Dp B)
    (hO : CalleeOutK K A C false Dp n) (hK : CodesAt K d.state) (hC : d.getCode A = C)
    (hnd : getDelegatedCodeAddress C = none) (hst : sevm.isStatic = false)
    (run : RunXQ Q fs sevm d (.next (.exec .call) f) o)
    (hs : d.stack = g :: T :: 0 :: ii :: is :: oi :: os :: S) (hm : AMem W d.memory img)
    (hD : Dp (img.sliceD ii.toNat is.toNat 0))
    (hzi : ii.toNat + is.toNat ≤ 32 * W := by awtac) (hzo : oi.toNat + os.toNat ≤ 32 * W := by awtac) :
    ∃ d' w img', d'.stack = w :: S ∧
      adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + B is.toNat) ∧
      d'.returnData.length ≤ n ∧ CodeKeep d d' ∧ AMem W d'.memory img' ∧ Keep 0 oi.toNat img img' ∧
      (∀ c, Keep (oi.toNat + os.toNat) c img img') ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hkeep := codeKeep_run h
  rw [St.self hs rfl] at h
  have hD' : Dp (d.memory.read ii.toNat is.toNat).1 := by rw [Mem.Reads.read hm.1]; exact hD
  obtain ⟨hc, ⟨w, hw⟩, hmem, hrd⟩ := cost_callK hA hfork hB hO hK hC hnd hst hD' h
  obtain ⟨img', hm', hk1, hk2⟩ := callMem_img hm hzi hzo hmem
  refine ⟨d', w, img', hw, ?_, hrd, hkeep, hm', hk1, hk2, run'⟩
  rw [St.self hs rfl]
  exact hc

/-- The account's `STATICCALL` to a pinned callee, as a walk step. -/
theorem vn_staticRK {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat} (hA : T.toAdr = A)
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C true Dp B)
    (hO : CalleeOutK K A C true Dp n) (hK : CodesAt K d.state) (hC : d.getCode A = C)
    (hnd : getDelegatedCodeAddress C = none)
    (run : RunXQ Q fs sevm d (.next (.exec .staticcall) f) o)
    (hs : d.stack = g :: T :: ii :: is :: oi :: os :: S) (hm : AMem W d.memory img)
    (hD : Dp (img.sliceD ii.toNat is.toNat 0))
    (hzi : ii.toNat + is.toNat ≤ 32 * W := by awtac) (hzo : oi.toNat + os.toNat ≤ 32 * W := by awtac) :
    ∃ d' w img', d'.stack = w :: S ∧
      adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + B is.toNat) ∧
      d'.returnData.length ≤ n ∧ CodeKeep d d' ∧ AMem W d'.memory img' ∧ Keep 0 oi.toNat img img' ∧
      (∀ c, Keep (oi.toNat + os.toNat) c img img') ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hkeep := codeKeep_run h
  rw [St.self hs rfl] at h
  have hD' : Dp (d.memory.read ii.toNat is.toNat).1 := by rw [Mem.Reads.read hm.1]; exact hD
  obtain ⟨hc, ⟨w, hw⟩, hmem, hrd⟩ := cost_staticcallK hA hfork hB hO hK hC hnd hD' h
  obtain ⟨img', hm', hk1, hk2⟩ := callMem_img hm hzi hzo hmem
  refine ⟨d', w, img', hw, ?_, hrd, hkeep, hm', hk1, hk2, run'⟩
  rw [St.self hs rfl]
  exact hc

/-- `SLOAD`, charged at most 2,100. -/
theorem as_sload {key : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunXQ Q fs sevm d (.next (.reg .sload) f) o) (hs : d.stack = key :: S)
    (hIs : Inv I) (hIl : ∀ b k, I b → I (afterSload sevm b k)) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d' w, d'.stack = w :: S ∧ adj d ≤ adj d' + 2100 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  rw [St.self hs rfl] at h
  have hc := cost_sload_St hfork h
  have hle := AccumulatedWalk.sloadCost_le_lit sevm d key
  rw [← St.self hs rfl] at hc
  obtain ⟨G', hd⟩ := ri_sload hfork.shanghaiOnwards h
  refine ⟨d', _, by rw [hd]; rfl, by omega, ?_, ?_, run'⟩
  · rw [hd]; exact hIs _ _ (same_St _ _ _ _) (hIl _ _ hI)
  · rw [hd]; exact hm

/-- `SSTORE`, charged at most 22,100. -/
theorem as_sstore {key v : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunXQ Q fs sevm d (.next (.reg .sstore) f) o) (hs : d.stack = key :: v :: S)
    (hIs : Inv I) (hIt : ∀ b k v, I b → I (afterSstore sevm b k v)) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d', d'.stack = S ∧ adj d ≤ adj d' + 22100 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  rw [St.self hs rfl] at h
  have hc := cost_sstore_St hfork h
  have hle := sstoreCost_le' sevm d key v
  rw [← St.self hs rfl] at hc
  obtain ⟨G', hd⟩ := ri_sstore hfork.shanghaiOnwards h
  refine ⟨d', by rw [hd]; rfl, by omega, ?_, ?_, run'⟩
  · rw [hd]; exact hIs _ _ (same_St _ _ _ _) (hIt _ _ _ hI)
  · rw [hd]; exact hm

/-- A successful `SSTORE` runs in a frame that is not static. -/
theorem sstore_nonstatic {b d' : Devm} {key v : B256} {S : List B256} {M : Mem} {G : Nat}
    (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (key :: v :: S) M G) (.reg .sstore) d') : sevm.isStatic = false := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, hfork.rules_stateGas_none, hfork.rules_sstore,
    hfork.rules_access] at run
  rw [show (St b (key :: v :: S) M G).pop = .ok (key, St b (v :: S) M G) from rfl] at run
  simp only [Except.bind_ok] at run
  rw [show (St b (v :: S) M G).pop = .ok (v, St b S M G) from rfl] at run
  simp only [Except.bind_ok] at run
  rcases Except.bind_eq_ok run with ⟨u, -, run⟩
  rcases Except.bind_eq_ok run with ⟨Y, -, run⟩
  rcases Except.bind_eq_ok run with ⟨u2, h2, -⟩
  cases hs : sevm.isStatic
  · rfl
  · simp [assertDynamic, Except.assert, hs] at h2

/-- `as_sstore`, also naming the frame as not static. -/
theorem as_sstoreS {key v : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunXQ Q fs sevm d (.next (.reg .sstore) f) o) (hs : d.stack = key :: v :: S)
    (hIs : Inv I) (hIt : ∀ b k v, I b → I (afterSstore sevm b k v)) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d', d'.stack = S ∧ adj d ≤ adj d' + 22100 ∧ I d' ∧ AMem W d'.memory img ∧
      sevm.isStatic = false ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  rw [St.self hs rfl] at h
  have hst := sstore_nonstatic hfork h
  have hc := cost_sstore_St hfork h
  have hle := sstoreCost_le' sevm d key v
  rw [← St.self hs rfl] at hc
  obtain ⟨G', hd⟩ := ri_sstore hfork.shanghaiOnwards h
  refine ⟨d', by rw [hd]; rfl, by omega, ?_, ?_, hst, run'⟩
  · rw [hd]; exact hIs _ _ (same_St _ _ _ _) (hIt _ _ _ hI)
  · rw [hd]; exact hm

/-- `KECCAK256` over `y` bytes at `x`, its value forgotten. -/
theorem as_keccak {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .keccak256) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hz : x.toNat + y.toNat ≤ 32 * W := by awtac) :
    ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + (30 + 6 * ceilDiv y.toNat 32) ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := (cost_keccak h hs).1
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_keccak h
  exact ⟨_, _, rfl, hc, hIs _ _ (same_St _ _ _ _) hI, ⟨Mem.Reads.extend hm.1 _ _,
    Mem.Wf.extend hm.2.1 _ _, memExtSize_W (i := x.toNat) (n := y.toNat) hm.2.2 hz⟩, run'⟩

/-- `LOG4` over `y` bytes at `x`. -/
theorem as_log4 {x y t1 t2 t3 t4 : B256} (run : RunXQ Q fs sevm d (.next (.reg (.log 4)) f) o)
    (hs : d.stack = x :: y :: t1 :: t2 :: t3 :: t4 :: S) (hIs : Inv I)
    (hIg : ∀ b g, I b → I (b.addLog g)) (hI : I d) (hm : AMem W d.memory img)
    (hz : x.toNat + y.toNat ≤ 32 * W := by awtac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (375 + 8 * y.toNat + 375 * 4) ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := (cost_log (n := 4) h hs)
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_log4 h
  exact ⟨_, rfl, hc.1, hIs _ _ (same_St _ _ _ _) (hIg _ _ hI), ⟨Mem.Reads.extend hm.1 _ _,
    Mem.Wf.extend hm.2.1 _ _, memExtSize_W (i := x.toNat) (n := y.toNat) hm.2.2 hz⟩, run'⟩

theorem ri_chainid' {b d : Devm} {M : Mem} {G : Nat}
    (h : Ninst.Run sevm (St b S M G) (.reg .chainid) d) :
    ∃ G', d = St b (sevm.benvStat.chainId.toB256 :: S) M G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  split at run
  · have hp := (Devm.pushBurn_of_pushItem run)
    have hs : d.stack = sevm.benvStat.chainId.toB256 :: S := by
      have := hp.stack
      simpa only [Stack.Push, Split, St.stack, List.cons_append, List.nil_append] using this
    have e := St.of_stackRel hp
    rw [hs] at e
    exact ⟨_, e⟩
  · cases run

/-- `CHAINID`. -/
theorem as_chainid (run : RunXQ Q fs sevm d (.next (.reg .chainid) f) o) (hs : d.stack = S)
    (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = sevm.benvStat.chainId.toB256 :: S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_chainid h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_chainid' h⟩

/-- `EXTCODESIZE` of `V`, its value forgotten, charged at most 2,600. -/
theorem as_extcodesize {V : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunXQ Q fs sevm d (.next (.reg .extcodesize) f) o) (hs : d.stack = V :: S)
    (hIs : Inv I) (hIa : ∀ b A, I b → I (temporalAccountAccessBase b A)) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d' w, d'.stack = w :: S ∧ adj d ≤ adj d' + 2600 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  rw [St.self hs rfl] at h
  have hc := cost_extcodesize_St rfl hfork h
  have hle := accessCost_le hfork V.toAdr d.accessedAddresses
  have h0 := codeReadSurcharge_zero hfork
  rw [← St.self hs rfl] at hc
  obtain ⟨G', hd⟩ := ri_extcodesize hfork h
  refine ⟨d', _, by rw [hd]; rfl, by omega, ?_, ?_, run'⟩
  · rw [hd]; exact hIs _ _ (same_St _ _ _ _) (hIa _ _ hI)
  · rw [hd]; exact hm

/-- `RETURNDATACOPY` of `z` bytes to `x`. -/
theorem as_returndatacopy {x y z : B256} (run : RunXQ Q fs sevm d (.next (.reg .returndatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hz : x.toNat + z.toNat ≤ 32 * W := by awtac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img x.toNat (d.returnData.sliceD y.toNat z.toNat 0)) ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := cost_returndatacopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨-, G', rfl⟩ := ri_returndatacopy h
  exact ⟨_, rfl, hc, hIs _ _ (same_St _ _ _ _) hI, ⟨Mem.Reads.write hm.2.1 hm.1 _ _,
    Mem.Wf.write hm.2.1 _ _, Mem.size_write_W (n := x.toNat)
      (xs := d.returnData.sliceD y.toNat z.toNat 0) hm.2.2 (by rw [List.length_sliceD]; exact hz)⟩,
    run'⟩

/-- `RETURN` of a window inside the bound: `adj` is unchanged and the memory stays inside. -/
theorem an_return {x y : B256} (run : RunXQ Q fs sevm d (.last .return_) o)
    (hs : d.stack = x :: y :: S) (hm : AMem W d.memory img)
    (hz : x.toNat + y.toNat ≤ 32 * W := by awtac) :
    ∃ D, o = .halted D ∧ adj d = adj D ∧ D.memory.size ≤ 32 * W := by
  cases run with
  | last h => exact ⟨_, rfl, cost_return h hs, (size_return h hs).symm ▸ memExtSize_W hm.2.2 hz⟩

end Steps

/-! ## `finalize_allocation` with its free pointer -/

theorem or_checks_zero {a b c e : B256} (h : (B256.gtCheck a b ||| B256.ltCheck c e) = 0) :
    ¬ b.toNat < a.toNat ∧ ¬ c.toNat < e.toNat := by
  unfold B256.gtCheck B256.ltCheck at h
  split_ifs at h with h1 h2 h2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rw [gt_iff_lt, B256.lt_iff_toNat_lt_toNat] at h1
    rw [B256.lt_iff_toNat_lt_toNat] at h2
    exact ⟨h1, h2⟩

section Alloc

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1b42, Solidity's `finalize_allocation`, with the free pointer it stores: `p` plus `n`
rounded up to a word, below 2^64. -/
theorem alloc_fp {p n t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = p :: n :: t :: S) (h60 : 0x60 ≤ 32 * W) (hn : n.toNat < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_1b42_c44 o) :
    ∃ D, o = .returned D ∧ ∃ q : B256, D.stack = S ∧ adj d = adj D + 88 ∧ I D ∧
      AMem W D.memory (Bytes.writeAt img 0x40 q.toBytes) ∧
      q.toNat = p.toNat + (n.toNat + 31) / 32 * 32 ∧ q.toNat < 2 ^ 64 := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · obtain ⟨h1, h2⟩ := or_checks_zero hw
    awalk
    astore
    aret
    refine ⟨D, rfl, _, hD, hg, hI, hm, ?_, ?_⟩
    all_goals
      simp only [B256.toNat_add, mask_notmask_toNat, litToNat, Jaune.Nat.lo,
        Nat.reducePow, SlhCount.b256_toNat_shl, B256.toNat_sub] at h1 h2 ⊢
      omega
  · adead

end Alloc


/-! ## Reading the image back, and the running charge in `≤` form -/

theorem rd_before {img xs : Bytes} {o n : Nat} (h : o + 32 ≤ n) :
    (Bytes.writeAt img n xs).sliceD o 32 0 = img.sliceD o 32 0 :=
  Bytes.sliceD_writeAt_before _ _ _ _ _ h

theorem rd_after {img xs : Bytes} {o n : Nat} (h : n + xs.length ≤ o) :
    (Bytes.writeAt img n xs).sliceD o 32 0 = img.sliceD o 32 0 :=
  Bytes.sliceD_writeAt_after _ _ _ _ _ h

theorem rd_afterW {img : Bytes} {o n : Nat} {w : B256} (h : n + 32 ≤ o) :
    (Bytes.writeAt img n w.toBytes).sliceD o 32 0 = img.sliceD o 32 0 :=
  Bytes.sliceD_writeAt_after _ _ _ _ _ (by rw [B256.length_toBytes]; exact h)

theorem rd_self {img : Bytes} {o n : Nat} {w : B256} (h : n = o) :
    (Bytes.writeAt img n w.toBytes).sliceD o 32 0 = w.toBytes := by
  subst h
  exact ImgWord.write_self img n w

/-- Proves an arithmetic side condition about addresses: `awtac`, also when the normalisation
alone closes it. -/
syntax "rtac" : tactic

macro_rules
  | `(tactic| rtac) => `(tactic| first
      | with_reducible assumption
      | omega
      | ((simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, B256.toNat_sub,
           SlhCount.mask32_toNat, SlhCount.b256_toNat_shl, Jaune.Nat.lo, Nat.shiftLeft_eq,
           maskE0_toNat, litToNat, Nat.reducePow, Nat.mod_eq_of_lt]) <;> omega))

set_option hygiene false in
/-- Reads the words an `MLOAD` left on the stack back from the writes that laid them. -/
syntax "aread" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| aread) => `(tactic| simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self,
      B256.toB256_toBytes, B256.length_toBytes] at hs)
  | `(tactic| aread [$hh,*]) => `(tactic| simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after,
      rd_self, B256.toB256_toBytes, B256.length_toBytes, $hh,*] at hs)

set_option hygiene false in
/-- Peels the writes over the outermost word read in `hs`, one `rw` at a time; unlike `aread` it
never looks inside the values written. -/
macro "apeel" : tactic => `(tactic| (
  try simp only [litToNat] at hs
  repeat (first
    | (rewrite [rd_self] at hs; on_goal 2 => rtac)
    | (rewrite [rd_afterW] at hs; on_goal 2 => rtac)
    | (rewrite [rd_before] at hs; on_goal 2 => rtac)
    | (rewrite [rd_after] at hs; on_goal 2 => (simp only [B256.length_toBytes, sliceD_length']; rtac)))
  try rw [B256.toB256_toBytes] at hs))

/-- Proves that a run of writes keeps a range of the image, down to an image named by a `Keep`
fact (`akeepH`) or to the image itself. -/
macro "akeep" : tactic => `(tactic| (
  repeat (refine Keep.write ?_ (by first
    | (left; rtac)
    | (right; simp only [B256.length_toBytes, sliceD_length', List.length_sliceD]; rtac)))
  try exact Keep.refl _ _ _))

/-- Steps `akeep` through an image that a `Keep` fact `h` relates to an earlier one. -/
macro "akeepH " h:term : tactic => `(tactic| (
  refine Keep.trans ?_ (Keep.mono $h (by rtac) (by rtac))
  akeep))

/-- Proves a word of an image laid by a run of writes, one `rw` at a time; what is left is the
word of the image below them, for an `ImgWord` fact to close. -/
macro "aword" : tactic => `(tactic| (
  unfold ImgWord
  try simp only [litToNat]
  repeat (first
    | (rewrite [rd_self]; on_goal 2 => rtac)
    | (rewrite [rd_afterW]; on_goal 2 => rtac)
    | (rewrite [rd_before]; on_goal 2 => rtac)
    | (rewrite [rd_after]; on_goal 2 => (simp only [B256.length_toBytes, sliceD_length']; rtac)))
  try rfl))

/-- Names the image a memory reads as. -/
theorem amem_name {W : Nat} {M : Mem} {img : Bytes} (h : AMem W M img) :
    ∃ img', AMem W M img' ∧ img' = img := ⟨img, h, rfl⟩

theorem acc_le {a x y c K : Nat} (hg : a ≤ x + K) (hc : x = y + c) : a ≤ y + (c + K) := by
  omega

theorem acc_le' {a x y c K : Nat} (hg : a ≤ x + K) (hc : x ≤ y + c) : a ≤ y + (c + K) := by
  omega

set_option hygiene false in
macro_rules
  | `(tactic| xfin) => `(tactic| ((first
      | replace hg := acc_le hg hc
      | replace hg := acc_le' hg hc
      | replace hg := le_step hg hc); clear hc; try simp only [Nat.reduceAdd] at hg))

theorem acc_callE {a x y z K c : Nat} (hg : a = x + K) (h8 : x = y + 8) (hc : y ≤ z + c) :
    a ≤ z + (c + (8 + K)) := by
  omega

theorem acc_callL {a x y z K c : Nat} (hg : a ≤ x + K) (h8 : x = y + 8) (hc : y = z + c) :
    a ≤ z + (c + (8 + K)) := by
  omega

theorem acc_callLL {a x y z K c : Nat} (hg : a ≤ x + K) (h8 : x = y + 8) (hc : y ≤ z + c) :
    a ≤ z + (c + (8 + K)) := by
  omega

set_option hygiene false in
/-- Adds an internal call's charge, of either form, to the running charge. -/
macro "xcall" : tactic => `(tactic| ((first
  | replace hg := acc_call hg h8 hc
  | replace hg := acc_callE hg h8 hc
  | replace hg := acc_callL hg h8 hc
  | replace hg := acc_callLL hg h8 hc); clear h8 hc; try simp only [Nat.reduceAdd] at hg))

/-- A branch whose nonzero side can only revert: carry on along the zero side. -/
macro "abz" : tactic => `(tactic| (abranch; on_goal 2 => adead))

/-- A branch whose zero side can only revert: carry on along the nonzero side. -/
macro "abnz" : tactic => `(tactic| (abranch; on_goal 1 => adead))

macro "abtz" : tactic => `(tactic| (abranchTo; on_goal 2 => adead))

macro "abtnz" : tactic => `(tactic| (abranchTo; on_goal 1 => adead))

/-- The return data, as a frame invariant: every step but a call keeps it. -/
theorem inv_rd (rd : Bytes) : Inv fun d => d.returnData = rd :=
  fun _ _ h ha => h.2.2.2.symm.trans ha

set_option hygiene false in
/-- `RETURNDATASIZE` under the invariant `hI : d.returnData = rd`, read as `rd`'s length. -/
macro "ardsize" : tactic => `(tactic| (
  have h' := as_returndatasize run hs hIs hI hm
  rw [hI] at h'
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

/-- `awalk`, reading `RETURNDATASIZE` through the invariant `hI : d.returnData = rd`. -/
macro "awalkR" : tactic => `(tactic| repeat (first | ardsize | astep0))

set_option hygiene false in
/-- `ardsize` under an invariant `hI : d.returnData = rd ∧ _`. -/
macro "ardsizeJ" : tactic => `(tactic| (
  have h' := as_returndatasize run hs hIs hI hm
  rw [hI.1] at h'
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

/-- `awalkR` under an invariant `hI : d.returnData = rd ∧ _`. -/
macro "awalkRJ" : tactic => `(tactic| repeat (first | ardsizeJ | astep0))

set_option hygiene false in
macro "asload" : tactic => `(tactic| (
  have h' := as_sload hfork run hs hIs hIl hI hm
  clear run hs hI hm; obtain ⟨d, w, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option hygiene false in
macro "asstore" : tactic => `(tactic| (
  have h' := as_sstore hfork run hs hIs hIt hI hm
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option hygiene false in
macro "asstoreS" : tactic => `(tactic| (
  have h' := as_sstoreS hfork run hs hIs hIt hI hm
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, hst, run⟩ := h'; xfin))

set_option hygiene false in
macro "akeccak" : tactic => `(tactic| (
  have h' := as_keccak run hs hIs hI hm
  clear run hs hI hm; obtain ⟨d, w, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option hygiene false in
macro "achainid" : tactic => `(tactic| (
  have h' := as_chainid run hs hIs hI hm
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

/-- `awalk` through stores and `CHAINID` too. -/
macro "awalkS" : tactic => `(tactic| repeat (first | astep0 | astore | achainid))


/-! ## Selectors, the static flag, and pinned external calls in the running charge -/

/-- The input's first four bytes are `sel`: the selector a Solidity callee dispatches on. -/
def SelIs (sel : Bytes) (data : Bytes) : Prop := data.take 4 = sel

theorem take4_sliceD (img : Bytes) (o n : Nat) (h : 4 ≤ n) :
    (img.sliceD o n 0).take 4 = img.sliceD o 4 0 := by
  rw [List.sliceD_eq_map, List.sliceD_eq_map, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem selIs_of {img sel : Bytes} {o n : Nat} (hn : 4 ≤ n) (h : img.sliceD o 4 0 = sel) :
    SelIs sel (img.sliceD o n 0) := by
  unfold SelIs
  rw [take4_sliceD img o n hn, h]

theorem sel_before {img xs : Bytes} {o n : Nat} (h : o + 4 ≤ n) :
    (Bytes.writeAt img n xs).sliceD o 4 0 = img.sliceD o 4 0 :=
  Bytes.sliceD_writeAt_before _ _ _ _ _ h

theorem sel_afterW {img : Bytes} {o n : Nat} {w : B256} (h : n + 32 ≤ o) :
    (Bytes.writeAt img n w.toBytes).sliceD o 4 0 = img.sliceD o 4 0 :=
  Bytes.sliceD_writeAt_after _ _ _ _ _ (by rw [B256.length_toBytes]; exact h)

theorem sel_self {img : Bytes} {o n : Nat} {w : B256} (h : n = o) :
    (Bytes.writeAt img n w.toBytes).sliceD o 4 0 = w.toBytes.sliceD 0 4 0 := by
  rw [Bytes.sliceD_writeAt_inside _ _ _ _ _ (by omega) (by rw [B256.length_toBytes]; omega)]
  congr 1
  omega

/-- Bytes a frame keeps read the same. -/
theorem Keep.sliceD {a b o n : Nat} {img0 img : Bytes} (h : Keep a b img0 img) (ho : a ≤ o)
    (hn : o + n ≤ b) : img.sliceD o n 0 = img0.sliceD o n 0 := by
  rw [List.sliceD_eq_map, List.sliceD_eq_map]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact h _ (by omega) (by omega)

set_option hygiene false in
/-- Reads the selector of a laid-out input, `img.sliceD o 4 0 = sel`, through the writes over it. -/
macro "asel" : tactic => `(tactic| (
  try simp only [litToNat]
  repeat (first
    | (rewrite [sel_self]; on_goal 2 => rtac)
    | (rewrite [sel_afterW]; on_goal 2 => rtac)
    | (rewrite [sel_before]; on_goal 2 => rtac)
    | fail "asel: no write to step over")
  try decide +kernel))

/-- Adds a pinned external call's charge, its access charge at most 2,600, to the running
charge. -/
theorem acc_extK {a x y K ac b : Nat} (hg : a ≤ x + K) (hc : x ≤ y + (ac + b))
    (hac : ac ≤ 2600) : a ≤ y + (2600 + b + K) := by
  omega

theorem acc_extKE {a x y K ac b : Nat} (hg : a = x + K) (hc : x ≤ y + (ac + b))
    (hac : ac ≤ 2600) : a ≤ y + (2600 + b + K) := by
  omega

set_option hygiene false in
macro "xextK " A:term : tactic => `(tactic| (
  first
    | replace hg := acc_extK hg hc (accessCost_le hfork $A _)
    | replace hg := acc_extKE hg hc (accessCost_le hfork $A _)
  clear hc))

end Blanc.Lift.BrainChain.SlhAcct
