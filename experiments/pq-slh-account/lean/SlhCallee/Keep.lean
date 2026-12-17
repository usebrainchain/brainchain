import Blanc.Lift.BrainChain.SlhCallee.Call
import Blanc.Lift.BrainChain.SlhCallee.Tok
import Blanc.Lift.ChainNoExec

/-!
# What a call leaves of the caller's own account

`es_callK` and `es_staticK` charge a call and bound the return data it leaves; they say nothing
about the caller's world afterwards.  A walk that writes a slot before a call and again after it
needs that slot's current and original values to be exactly as it left them, and the slot and the
callee's address to be warm.  `es_callKeep` and `es_staticKeep` are those steps with `CallKept`
added to the branch in which the call goes through: the caller's storage, its membership in the
created set (which `Devm.getOrigStorVal` reads), every warm address with the callee's added, and
the warm keys at the caller.  The child may have returned, reverted or halted: each settles as an
ordinary step of the caller.

The warmth needs nothing of the callee: a call adds its target to the warm set, and settlement
merges the child's sets into the caller's or leaves the caller's alone.  Storage and the created
set need `CalleeKeepK`: every message the caller can send the callee leaves the storage and the
created-set membership of every other address with code as it found them.

`tok_keep` meets `CalleeKeepK` for the token: its certified program decodes no external
instruction, so a token frame enters no frame (`tok_noExec`), keeps the foreign world
(`frameKeepsForeign_of_noExec`) and leaves the created set as it found it (`created_of_noExec`).
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

/-! ## A frame that enters no frame keeps the created set -/

/-- The created-account set is unchanged. -/
def SameCreated (d d' : Devm) : Prop := d.createdAccounts = d'.createdAccounts

theorem sameCreated_rel {pre : Devm} {out : Execution}
    (h : Execution.createdAccounts out = pre.createdAccounts) :
    Execution.Rel SameCreated pre out := by
  rcases out with ⟨e, d⟩ | d
  · exact h.symm
  · exact h.symm

theorem sameCreated_comp {a b : Devm} {o : Execution} (h1 : SameCreated a b)
    (h2 : Execution.Rel SameCreated b o) : Execution.Rel SameCreated a o := by
  rcases o with ⟨e, d⟩ | d
  · exact h1.trans h2
  · exact h1.trans h2

/-- One step at an instruction that is not a message call or a creation keeps the created set. -/
theorem step_created {pc : Nat} {sevm : Sevm} {devm : Devm} {out : Execution}
    (hx : ∀ x, ¬ Ninst.At sevm.code pc (.exec x))
    (hrun : Step.Run (Evm.step ⟨pc, sevm, devm⟩) .none out) :
    Execution.Rel SameCreated devm out := by
  have hIR : ∀ ⦃d d' : Devm⦄, Devm.InstructionFrame d d' → SameCreated d d' :=
    fun _ _ f => f.createdAccounts
  have none_rel : Xlot.Rel SameCreated .none := trivial
  rcases hgi : (Evm.getInst ⟨pc, sevm, devm⟩) with _ | i
  · rw [Evm.step_invOp hgi] at hrun
    obtain ⟨-, rfl⟩ := hrun
    exact rfl
  · cases i with
    | next n =>
      rw [Evm.step_next (n := n) hgi] at hrun
      cases n with
      | exec x => exact absurd hgi (hx x)
      | reg r =>
        exact Ninst.effectRec_reg (R := SameCreated)
          (fun run => sameCreated_rel (Rinst.run_code_created run 0).2) none_rel hrun
      | push xs hxs => exact Ninst.push_effectRec_of_instructionFrame hIR none_rel hrun
      | dupn a => exact Ninst.dupn_effectRec_of_instructionFrame hIR none_rel hrun
      | swapn a => exact Ninst.swapn_effectRec_of_instructionFrame hIR none_rel hrun
      | exchange a => exact Ninst.exchange_effectRec_of_instructionFrame hIR none_rel hrun
    | jump j =>
      rw [Evm.step_jump (j := j) hgi] at hrun
      obtain ⟨-, hcase⟩ := Step.run_ofJump hrun
      have hjr := Jinst.run_instructionFrame ⟨pc, sevm, devm⟩ j
      rcases hcase with ⟨e, hje, rfl⟩ | ⟨pc', d, hje, rfl⟩ <;> rw [hje] at hjr
      · have hf : Devm.InstructionFrame devm e.2 := hjr
        exact hf.createdAccounts
      · have hf : Devm.InstructionFrame devm d := hjr
        exact hf.createdAccounts
    | last l =>
      rw [Evm.step_last (l := l) hgi] at hrun
      obtain ⟨-, rfl⟩ := hrun
      exact sameCreated_rel (Linst.run_code_created rfl 0).2

/-- **A frame whose chain decodes no external instruction leaves the created set as it found
it**, on either result. -/
theorem created_of_noExec {root : Exec.Deriv}
    (hno : ∀ N, Exec.Deriv.ParentPrefix root N → ∀ x, ¬ Ninst.At N.sevm.code N.pc (.exec x)) :
    ∀ {pc : Nat} {sevm : Sevm} {pre : Devm} {out : Execution} (run : Exec pc sevm pre out),
      Exec.Deriv.ParentPrefix root ⟨pc, sevm, pre, out, run⟩ →
      Execution.Rel SameCreated pre out := by
  intro pc sevm pre out run
  induction run with
  | halt step =>
    intro chain
    exact step_created (hno _ chain) (by rw [step]; exact ⟨rfl, rfl⟩)
  | cont step next ih =>
    intro chain
    exact sameCreated_comp
      (step_created (out := .ok _) (hno _ chain) (by rw [step]; exact ⟨rfl, rfl⟩))
      (ih (chain.snoc (.cont step next)))
  | doneErr step =>
    intro chain
    obtain ⟨x, hx, -, -⟩ := Evm.step_spawn_inv step
    exact absurd hx (hno _ chain x)
  | doneOk step =>
    intro chain
    obtain ⟨x, hx, -, -⟩ := Evm.step_spawn_inv step
    exact absurd hx (hno _ chain x)
  | runErr step =>
    intro chain
    obtain ⟨x, hx, -, -⟩ := Evm.step_spawn_inv step
    exact absurd hx (hno _ chain x)
  | runOk step =>
    intro chain
    obtain ⟨x, hx, -, -⟩ := Evm.step_spawn_inv step
    exact absurd hx (hno _ chain x)

/-! ## What the callee must keep -/

/-- **What the callee at `A` running `C` keeps**: every message the caller sends it (as
`CallTo` says) that settles, cleanly or not, leaves the storage of every other address with code,
and that address's membership in the created set, as the message found them. -/
def CalleeKeepK (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool)
    (Dp : Bytes → Prop) : Prop :=
  ∀ (msg : Msg) (xl : Xlot) (child : Devm), CallTo K A C st Dp msg → xl.Filled →
    ProcessMessage msg xl (.ok child) → ∀ a, a ≠ A → ((initDevm msg).getCode a).toList ≠ [] →
      (∀ k, child.getStorVal a k = (initDevm msg).getStorVal a k) ∧
        (a ∈ child.createdAccounts ↔ a ∈ msg.benv.createdAccounts)

/-! ## The token keeps it -/

/-- Every entry of the token's certificate is exec-free. -/
theorem tokFree : ExecFreeSet SlhTokLift.cert.prog (List.range 22) = true := by decide +kernel

/-- **A token frame enters no frame**: no node of its chain decodes an external instruction, on
any input and any result. -/
theorem tok_noExec {sevm : Sevm} {pre : Devm} {out : Execution} (run : Exec 0 sevm pre out)
    (hcode : sevm.code = SlhTokLift.code) (hsg : sevm.benvStat.rules.stateGas = none) :
    ChainNoExec run :=
  noExec_of_reach SlhTokLift.cert_check rfl rfl run hcode hsg fun _ h t =>
    Reach.false_of_execFree tokFree h t (by decide +kernel) (fun _ hs => absurd hs List.not_mem_nil)

/-- **The token keeps every other account**: any message to the token's code at `tokenAdr`, on
any selector, static or not, from any state, leaves every other coded account's storage and its
created-set membership as it found them. -/
theorem tok_keep (K : List (Adr × ByteArray)) (st : Bool) (Dp : Bytes → Prop) :
    CalleeKeepK K tokenAdr SlhTokLift.code st Dp := by
  intro msg xl child hct hfill hpm a hne hcode
  have hsg : msg.benv.stat.rules.stateGas = none := hct.fork.rules_stateGas_none
  obtain ⟨r0, hbody, hset⟩ := ProcessMessage.iff_body.mp hpm
  unfold FrameBody at hbody
  rw [Msg.benvAfterTransfer_of_value_zero hct.value] at hbody
  have hwb : msg.withBenv msg.benv = msg := rfl
  simp only [hwb] at hbody
  rcases of_executeCode_someCode hct.codeAddress hbody with ⟨hp, -, -⟩ | ⟨-, ex', hxl, hh⟩
  · exfalso
    rw [tok_np hct.fork, Bool.and_false] at hp
    exact Bool.false_ne_true hp
  subst hxl
  obtain ⟨exc⟩ := hfill
  have run : Exec 0 (initSevm msg) (initDevm msg) ex' := exc
  have hno : ChainNoExec run := tok_noExec run hct.code hsg
  have hcr : Execution.Rel SameCreated (initDevm msg) ex' := created_of_noExec hno run (.refl _)
  obtain ⟨evm, rfl, hcase⟩ := processMessage.settle_ok_cases hset.symm
  rw [hsg] at hh
  have hev : (initDevm msg).createdAccounts = evm.createdAccounts ∧
      (¬ evm.error.isSome = true → ex' = .ok evm) := by
    rcases ex' with ⟨err, dv⟩ | post
    · cases err <;>
        simp only [executeCode.handleErrorWith, executeCode.handleError, Except.ok.injEq,
          reduceCtorEq] at hh
      · subst hh
        exact ⟨hcr, fun h => absurd rfl h⟩
      · subst hh
        exact ⟨hcr, fun h => absurd rfl h⟩
    · simp only [executeCode.handleErrorWith, executeCode.handleError, Except.ok.injEq] at hh
      subst hh
      exact ⟨hcr, fun _ => rfl⟩
  rcases hcase with ⟨-, hpost⟩ | ⟨hne', hpost⟩
  · subst hpost
    refine ⟨fun k => rfl, ?_⟩
    show a ∈ evm.createdAccounts ↔ a ∈ (initDevm msg).createdAccounts
    rw [hev.1]
  · have hex := hev.2 hne'
    subst hex hpost
    have hcm : Execution.commits (.ok evm) = true := by
      show evm.error.isNone = true
      cases hpe : evm.error with
      | none => rfl
      | some _ => rw [hpe] at hne'; exact absurd rfl hne'
    have hk : FrameKeepsForeign ⟨0, initSevm msg, initDevm msg, .ok evm, run, hcm⟩ :=
      frameKeepsForeign_of_noExec _ hsg hno
    obtain ⟨hst, -⟩ := hk (a := a) (show a ≠ msg.currentTarget by rw [hct.target]; exact hne)
    refine ⟨fun k => hst hcode k, ?_⟩
    show a ∈ evm.createdAccounts ↔ a ∈ (initDevm msg).createdAccounts
    rw [hev.1]

/-! ## The caller after the call -/

/-- **What a call leaves of the caller's own account**: its storage, the original values
`SSTORE` is priced from, every warm address with the callee's added, and its warm keys. -/
structure CallKept (sevm : Sevm) (A : Adr) (d d' : Devm) : Prop where
  stor : ∀ k, d'.getStorVal sevm.currentTarget k = d.getStorVal sevm.currentTarget k
  created : sevm.currentTarget ∈ d'.createdAccounts ↔ sevm.currentTarget ∈ d.createdAccounts
  orig : ∀ k, d'.getOrigStorVal sevm sevm.currentTarget k =
    d.getOrigStorVal sevm sevm.currentTarget k
  warmA : A ∈ d'.accessedAddresses
  warm : ∀ x, x ∈ d.accessedAddresses → x ∈ d'.accessedAddresses
  keys : ∀ k, (sevm.currentTarget, k) ∈ d.accessedStorageKeys →
    (sevm.currentTarget, k) ∈ d'.accessedStorageKeys

/-- The original values follow the created-set membership. -/
theorem origStor_of_created {sevm : Sevm} {d d' : Devm} {a : Adr}
    (h : a ∈ d'.createdAccounts ↔ a ∈ d.createdAccounts) (k : B256) :
    d'.getOrigStorVal sevm a k = d.getOrigStorVal sevm a k := by
  unfold Devm.getOrigStorVal
  by_cases hm : a ∈ d.createdAccounts
  · simp only [h.2 hm, hm, ↓reduceIte]
  · have hm' : a ∉ d'.createdAccounts := fun h' => hm (h.1 h')
    simp only [hm, hm', ↓reduceIte]

/-- A resumed call: the child's world and created set, and every warm address and key of the
parent still warm, whether the child failed or not. -/
theorem resume_call_keep {parent child sf : Devm} {oi os : Nat}
    (h : (Resume.call parent oi os).run (.ok child) = .ok sf) :
    sf.state = child.state ∧ sf.createdAccounts = child.createdAccounts ∧
      (∀ x, x ∈ parent.accessedAddresses → x ∈ sf.accessedAddresses) ∧
      (∀ k, k ∈ parent.accessedStorageKeys → k ∈ sf.accessedStorageKeys) := by
  refine ⟨Resume.call_state h, ?_⟩
  unfold Resume.run liftToExecution at h
  cases hc : child.error.isSome
  · simp only [bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte] at h
    rcases hp : (incorporateChildOnSuccess parent child child.output).push 1 with _ | d' <;>
      rw [hp] at h
    · cases h
    · cases h
      rw [Devm.eq_of_push_ok hp]
      exact ⟨rfl, fun x hx => Std.HashSet.mem_union_of_left hx,
        fun k hk => Std.HashSet.mem_union_of_left hk⟩
  · simp only [bind, Except.bind, hc, ↓reduceIte] at h
    rcases hp : (incorporateChildOnError parent child child.output).push 0 with _ | d' <;>
      rw [hp] at h
    · cases h
    · cases h
      rw [Devm.eq_of_push_ok hp]
      exact ⟨rfl, fun x hx => hx, fun k hk => hk⟩

/-- What the child's settlement gives the parent, read into `CallKept`. -/
theorem callKept_of {sevm : Sevm} {b P child d : Devm} {A : Adr} {oi os : Nat}
    (hPa : P.accessedAddresses = (addAccessedAddress b A).accessedAddresses)
    (hPk : P.accessedStorageKeys = b.accessedStorageKeys)
    (hs : ∀ k, child.getStorVal sevm.currentTarget k = b.getStorVal sevm.currentTarget k)
    (hc : sevm.currentTarget ∈ child.createdAccounts ↔ sevm.currentTarget ∈ b.createdAccounts)
    (h : (Resume.call P oi os).run (.ok child) = .ok d) : CallKept sevm A b d := by
  obtain ⟨hst, hcr, haa, hkk⟩ := resume_call_keep h
  have hcd : sevm.currentTarget ∈ d.createdAccounts ↔ sevm.currentTarget ∈ b.createdAccounts := by
    rw [hcr]; exact hc
  refine ⟨fun k => ?_, hcd, origStor_of_created hcd, ?_, fun x hx => ?_, fun k hk => ?_⟩
  · have e : d.getStorVal sevm.currentTarget k = child.getStorVal sevm.currentTarget k := by
      unfold Devm.getStorVal Devm.getAcct
      rw [hst]
    exact e.trans (hs k)
  · exact haa A (by rw [hPa]; exact Std.HashSet.mem_insert_self)
  · exact haa x (by rw [hPa]; exact Std.HashSet.mem_insert.2 (Or.inr hx))
  · exact hkk _ (by rw [hPk]; exact hk)

/-- A call that never reached its child (the depth limit) leaves the caller as `CallKept` says. -/
theorem callKept_same {sevm : Sevm} {b d : Devm} {A : Adr}
    (hs : d.state = b.state) (hc : d.createdAccounts = b.createdAccounts)
    (ha : d.accessedAddresses = (addAccessedAddress b A).accessedAddresses)
    (hkk : d.accessedStorageKeys = b.accessedStorageKeys) : CallKept sevm A b d := by
  have hcd : sevm.currentTarget ∈ d.createdAccounts ↔ sevm.currentTarget ∈ b.createdAccounts := by
    rw [hc]
  refine ⟨fun k => ?_, hcd, origStor_of_created hcd, ?_, fun x hx => ?_, fun k hk => ?_⟩
  · unfold Devm.getStorVal Devm.getAcct
    rw [hs]
  · rw [ha]; exact Std.HashSet.mem_insert_self
  · rw [ha]; exact Std.HashSet.mem_insert.2 (Or.inr hx)
  · rw [hkk]; exact hk

variable {sevm : Sevm}

/-- **The value-free `CALL` to a pinned callee keeps the caller**: with the callee keeping every
other account (`CalleeKeepK`), at an address other than the caller's, and the caller's own code
nonempty, the step leaves the caller as `CallKept` says. -/
theorem keep_callK {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop}
    (hA : T.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (hP : CalleeKeepK K A C false Dp)
    (hK : CodesAt K b.state) (hC : b.getCode A = C) (hnd : getDelegatedCodeAddress C = none)
    (hst : sevm.isStatic = false) (hD : Dp (M.read ii.toNat is.toNat).1)
    (hne : A ≠ sevm.currentTarget) (hcode : (b.getCode sevm.currentTarget).toList ≠ [])
    (h : Ninst.Run sevm (St b (g :: T :: 0 :: ii :: is :: oi :: os :: S) M G) (.exec .call) d) :
    CallKept sevm A b d := by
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
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St (addAccessedAddress b A) S M Gv :=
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
        exact callKept_same rfl rfl rfl rfl
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨ex', run_pm₀, h_split⟩
  rcases ex' with err' | child
  · cases Resume.call_run_error h_split.symm
  set P := ((St (addAccessedAddress b A) S M Gv).memExtends
    [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData [] with hP'
  have hcd : Array.sliceD P.memory.data ii.toNat is.toNat 0 = (M.read ii.toNat is.toNat).1 := rfl
  rw [hcd] at run_pm₀
  obtain ⟨gas, pm⟩ : ∃ gas, ProcessMessage (callMsg sevm P gas 0 sevm.currentTarget A A true
      false (M.read ii.toNat is.toNat).1 C false) xl (.ok child) :=
    ⟨_, by simpa only [ProcessMessage, St.gasLeft] using run_pm₀⟩
  have hto : CallTo K A C false Dp (callMsg sevm P gas 0 sevm.currentTarget A A true
      false (M.read ii.toNat is.toNat).1 C false) :=
    ⟨rfl, rfl, rfl, by simp only [callMsg, Bool.false_or, hst], rfl, hfork, hK, hD⟩
  obtain ⟨hs, hc⟩ := hP _ xl child hto h_fill pm sevm.currentTarget hne.symm hcode
  exact callKept_of (b := b) (P := P) rfl rfl hs hc h_split.symm

/-- **The `STATICCALL` to a pinned callee keeps the caller**: as `keep_callK`. -/
theorem keep_staticK {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop}
    (hA : T.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (hP : CalleeKeepK K A C true Dp)
    (hK : CodesAt K b.state) (hC : b.getCode A = C) (hnd : getDelegatedCodeAddress C = none)
    (hD : Dp (M.read ii.toNat is.toNat).1)
    (hne : A ≠ sevm.currentTarget) (hcode : (b.getCode sevm.currentTarget).toList ≠ [])
    (h : Ninst.Run sevm (St b (g :: T :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d) :
    CallKept sevm A b d := by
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
  obtain ⟨Gv, rfl⟩ : ∃ Gv, v = St (addAccessedAddress b A) S M Gv :=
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
        exact callKept_same rfl rfl rfl rfl
  simp only [pure, Except.pure, XStep.ofExcept, genericCall.step, hdepth, ite_false] at h_run
  simp only [XStep.Run] at h_run
  rcases h_run with ⟨ex', run_pm₀, h_split⟩
  rcases ex' with err' | child
  · cases Resume.call_run_error h_split.symm
  set P := ((St (addAccessedAddress b A) S M Gv).memExtends
    [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).withReturnData [] with hP'
  have hcd : Array.sliceD P.memory.data ii.toNat is.toNat 0 = (M.read ii.toNat is.toNat).1 := rfl
  rw [hcd] at run_pm₀
  obtain ⟨gas, pm⟩ : ∃ gas, ProcessMessage (callMsg sevm P gas 0 sevm.currentTarget A A true
      true (M.read ii.toNat is.toNat).1 C false) xl (.ok child) :=
    ⟨_, by simpa only [ProcessMessage, St.gasLeft] using run_pm₀⟩
  have hto : CallTo K A C true Dp (callMsg sevm P gas 0 sevm.currentTarget A A true
      true (M.read ii.toNat is.toNat).1 C false) :=
    ⟨rfl, rfl, rfl, by simp only [callMsg, Bool.true_or], rfl, hfork, hK, hD⟩
  obtain ⟨hs, hc⟩ := hP _ xl child hto h_fill pm sevm.currentTarget hne.symm hcode
  exact callKept_of (b := b) (P := P) rfl rfl hs hc h_split.symm

/-! ## The walk steps -/

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : OutE} {img : Bytes} {W : Nat}

/-- **A value-free `CALL` to a pinned callee, as a `RunE` step, with the caller kept**: the
three outcomes of `es_callK`, and when the call goes through, the caller's storage, its
created-set membership and original values, every warm address with `A` added, and its warm keys,
as `CallKept` says.  The callee must keep every other account (`CalleeKeepK`), sit at an address
other than the caller's, and the caller's own code must be nonempty. -/
theorem es_callKeep {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)} {C : ByteArray}
    {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat} (hA : T.toAdr = A)
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C false Dp B)
    (hO : CalleeOutK K A C false Dp n) (hP : CalleeKeepK K A C false Dp)
    (hK : CodesAt K d.state) (hC : d.getCode A = C)
    (hnd : getDelegatedCodeAddress C = none) (hst : sevm.isStatic = false)
    (hne : A ≠ sevm.currentTarget) (hcode : (d.getCode sevm.currentTarget).toList ≠ [])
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
        CallKept sevm A d d' ∧ RunE fs sevm d' f o := by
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
    have hkept := keep_callK hA hfork hP hK hC hnd hst hD' hne hcode h
    obtain ⟨img', hm', hk1, hk2⟩ := callMem_img hm hzi hzo hmem
    refine ⟨d', w, img', hw, ?_, hrd, hkeep, hm', hout, hk1, hk2, hkept, run'⟩
    rw [St.self hs rfl]
    exact hc

/-- **A `STATICCALL` to a pinned callee, as a `RunE` step, with the caller kept**: as
`es_callKeep`. -/
theorem es_staticKeep {g T ii is oi os : B256} {A : Adr} {K : List (Adr × ByteArray)}
    {C : ByteArray} {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat} (hA : T.toAdr = A)
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C true Dp B)
    (hO : CalleeOutK K A C true Dp n) (hP : CalleeKeepK K A C true Dp)
    (hK : CodesAt K d.state) (hC : d.getCode A = C)
    (hnd : getDelegatedCodeAddress C = none)
    (hne : A ≠ sevm.currentTarget) (hcode : (d.getCode sevm.currentTarget).toList ≠ [])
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
        CallKept sevm A d d' ∧ RunE fs sevm d' f o := by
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
    have hkept := keep_staticK hA hfork hP hK hC hnd hD' hne hcode h
    obtain ⟨img', hm', hk1, hk2⟩ := callMem_img hm hzi hzo hmem
    refine ⟨d', w, img', hw, ?_, hrd, hkeep, hm', hout, hk1, hk2, hkept, run'⟩
    rw [St.self hs rfl]
    exact hc

end Blanc.Lift.BrainChain.SlhCallee
