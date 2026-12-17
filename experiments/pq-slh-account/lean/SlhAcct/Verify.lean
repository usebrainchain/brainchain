import Blanc.Lift.BrainChain.SlhAcct.Kit

/-!
# `_verify`: the account's call to the verifier

`_verify(digest, auth)` (entry 0x1f3a, tree `t_1f3a_c41`) checks the verifier's runtime hash with
`EXTCODEHASH`, encodes `verifyDigest(auth.key, auth.signature, digest)` at the free pointer,
`STATICCALL`s the verifier with all its gas, decodes the boolean answer and reverts unless it is
true.  `verify_gas` bounds its cost by the two access charges (2,600 for the cold `EXTCODEHASH`,
100 for the call, the verifier's account then warm), the instructions around them, the two
calldata copies (48 and 16,224 bytes) and the verifier's own `gasMax`.

The verifier's address is the immutable `verifier` in `SlhAcct.code`.  The call is the only step
that needs the frame `Ready` and the verifier's bytes at that address (`VReady`); the walk drops
that invariant after it.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

/-- The immutable `verifier` word as `SlhAcct.code` pushes it at 0x1f3b. -/
def verifierWord : B256 := Bytes.toB256 [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x5a, 0x05, 0xe9, 0xa6, 0x19, 0x7c, 0xeb, 0x42, 0x60, 0x37, 0x6e, 0x89, 0x48,
  0x5d, 0x80, 0xed, 0xac, 0x29, 0xcd, 0xe6]

/-- The verifier's address, 0x5a05E9A6197ceB4260376e89485d80eDAc29cde6. -/
def verifierAdr : Adr := verifierWord.toAdr

/-- The word `_verify` computes for the verifier, `verifierWord` masked to 160 bits, is the
verifier's address. -/
theorem verifier_mask : (Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1] &&&
    Bytes.toB256 [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x5a, 0x05,
      0xe9, 0xa6, 0x19, 0x7c, 0xeb, 0x42, 0x60, 0x37, 0x6e, 0x89, 0x48, 0x5d, 0x80, 0xed, 0xac, 0x29,
      0xcd, 0xe6]).toAdr = verifierAdr := by
  decide +kernel

/-- The `bytes` field of the `Auth` struct at calldata offset `y` whose relative offset sits at
`y + k`: its length word, as the calldata accessor at 0x1dd1 reads it. -/
def authLen (sevm : Sevm) (y k : B256) : B256 :=
  Sevm.dataWord sevm (y + Sevm.dataWord sevm (y + k))

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

theorem call_verifier_St {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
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
      adj d + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses + gasMax) ∧
      ∃ out, d.memory = (M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).write oi.toNat out ∧
        out.length ≤ os.toNat := by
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
  refine ⟨?_, _, hm, List.length_take_le _ _⟩
  unfold adj phi
  rw [hsz, hg]
  simp only [St.gasLeft, St.memory] at hcost ⊢
  change G = Gv + _ at hcost
  change G + _ ≤ Gv + child.gasLeft + _ + _
  omega


/-- `EXTCODEHASH`, inverted: the successor's base has the account `A` accessed, the memory is
unchanged and one word is pushed. -/
theorem ri_extcodehash {b d' : Devm} {S : List B256} {M : Mem} {G : Nat} {V : B256} {A : Adr}
    (hA : V.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (V :: S) M G) (.reg .extcodehash) d') :
    ∃ w G', d' = St (addAccessedAddress b A) (w :: S) M G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, hfork.rules_access] at run
  split at run
  · rw [show (St b (V :: S) M G).popToAdr = .ok (A, St b S M G) from by rw [← hA]; rfl] at run
    simp only [Except.bind_ok] at run
    simp only [Devm.balReadAccount_of_bal_none hfork.rules_bal_none] at run
    by_cases hw : A ∈ b.accessedAddresses
    · simp only [show (St b S M G).accessedAddresses = b.accessedAddresses from rfl, hw,
        ite_true] at run
      rcases Except.bind_eq_ok run with ⟨s1, h1, h2⟩
      have e2 := Devm.eq_of_push_ok h2
      subst e2
      have e1 := Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas h1)
      rw [e1, addAccessedAddress_eq_self_of_mem hw]
      exact ⟨_, s1.gasLeft, rfl⟩
    · simp only [show (St b S M G).accessedAddresses = b.accessedAddresses from rfl, hw,
        ite_false] at run
      rcases Except.bind_eq_ok run with ⟨s1, h1, h2⟩
      have e2 := Devm.eq_of_push_ok h2
      subst e2
      have e1 := Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas h1)
      rw [e1]
      exact ⟨_, s1.gasLeft, rfl⟩
  · cases run

section Steps

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}
  {W : Nat}

/-- `EXTCODEHASH` of `A` from a `VReady` frame: charged its access, the frame stays `VReady`,
and `A` is accessed afterwards. -/
theorem vs_extcodehash {V : B256} {A A' : Adr} {J : Devm → Prop} (hA : V.toAdr = A)
    (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunXQ Q fs sevm d (.next (.reg .extcodehash) f) o) (hs : d.stack = V :: S)
    (hI : VReady A' d) (hJs : Inv J) (hJa : ∀ b, J b → J (addAccessedAddress b A)) (hJ : J d)
    (hm : AMem W d.memory img) :
    ∃ d' w, d'.stack = w :: S ∧
      adj d = adj d' + sevm.benvStat.rules.gas.accessCost A d.accessedAddresses ∧
      VReady A' d' ∧ J d' ∧ A ∈ d'.accessedAddresses ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  rw [St.self hs rfl] at h
  have hc := cost_extcodehash_St hA hfork h
  obtain ⟨w, G', rfl⟩ := ri_extcodehash hA hfork h
  refine ⟨_, w, rfl, hc, ⟨⟨hI.1.1, Std.HashSet.mem_insert.mpr (Or.inr hI.1.2)⟩, hI.2⟩,
    hJs _ _ (same_St _ _ _ _) (hJa _ hJ), Std.HashSet.mem_insert.mpr (Or.inl (by simp)), hm, run'⟩

/-- The account's `STATICCALL` to the verifier at `A` from a `VReady` frame: once its flag is
known nonzero, the step lowers `adj` by at most `A`'s access charge plus `gasMax`, and the memory
is the old image extended over both windows with the answer written in the output window. -/
theorem vn_verifier {g V ii is oi os : B256} {A : Adr} (hA : V.toAdr = A)
    (hnp : decide (sevm.benvStat.rules.isPrecomp A) = false)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunXQ Q fs sevm d (.next (.exec .staticcall) f) o)
    (hs : d.stack = g :: V :: ii :: is :: oi :: os :: S) (hI : VReady A d)
    (hm : AMem W d.memory img)
    (hzi : ii.toNat + is.toNat ≤ 32 * W := by awtac) (hzo : oi.toNat + os.toNat ≤ 32 * W := by awtac) :
    ∃ d' w, d'.stack = w :: S ∧
      (w ≠ 0 → adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + gasMax) ∧
        ∃ img', AMem W d'.memory img') ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  obtain ⟨w, hw⟩ := SlhCount.sk_staticcall (hfork.rules_stateGas_none) h hs
  refine ⟨d', w, hw, fun hw0 => ?_, run'⟩
  rw [St.self hs rfl] at h ⊢
  obtain ⟨hc, out, hd, hlen⟩ := call_verifier_St hA hI.1.1 hI.1.2 hI.2 hnp hpre hfork h hw hw0
  refine ⟨hc, Bytes.writeAt img oi.toNat out, ?_⟩
  rw [hd]
  have hext : (d.memory.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).size ≤ 32 * W := by
    show memExtsSize d.memory.size _ ≤ 32 * W
    simp only [memExtsSize]
    exact memExtSize_W (memExtSize_W hm.2.2 hzi) hzo
  exact ⟨Mem.Reads.write (Mem.Wf.extends _ hm.2.1) (Mem.Reads.extends _ hm.1) oi.toNat out,
    Mem.Wf.write (Mem.Wf.extends _ hm.2.1) oi.toNat out, Mem.size_write_W hext (by omega)⟩

end Steps

/-! ## The helpers `_verify` calls -/

section Helpers

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1dd1, the calldata accessor of a `bytes` field: from the struct base `a` and the field's
slot `b`, it returns the field's length `dataWord (a + dataWord b)` and its data offset, for
exactly 139. -/
theorem cdbytes_gas {a b t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = a :: b :: t :: S) (run : RunXQ Q accountProg sevm d t_1dd1_c47 o) :
    ∃ D, o = .returned D ∧ ∃ q, D.stack = Sevm.dataWord sevm (a + Sevm.dataWord sevm b) :: q :: S ∧
      adj d = adj D + 139 ∧ I D ∧ AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    abranch
    · awalk
      abranch
      · aret
        exact ⟨D, rfl, _, hD, hg, hI, hm⟩
      · adead
    · adead
  · adead

/-- `~0x1f` masks a word down to a multiple of 32. -/
theorem notmask_toNat (z : B256) : (~~~ Bytes.toB256 [31] &&& z).toNat = z.toNat / 32 * 32 := by
  rw [show ~~~ Bytes.toB256 [31] = Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 224] by decide, B256.toNat_and, Nat.land_comm, ← B256.toNat_and, maskE0_toNat]

theorem mask_notmask_toNat (z : B256) : (z &&& ~~~ Bytes.toB256 [31]).toNat = z.toNat / 32 * 32 := by
  rw [B256.toNat_and, Nat.land_comm, ← B256.toNat_and, notmask_toNat]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1e03 ABI-encodes `len` calldata bytes at `src` as `bytes` at `pos`: the length word, the
bytes, and a zero word after them.  It returns `pos + 32 + ⌈len / 32⌉ × 32`, for exactly 89 plus
3 per copied word. -/
theorem encbytes_gas {src len pos t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = src :: len :: pos :: t :: S)
    (hroom : pos.toNat + len.toNat + 64 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_1e03_c48 o) :
    ∃ D, o = .returned D ∧ ∃ v img', D.stack = v :: S ∧
      v.toNat = pos.toNat + 32 + (len.toNat + 31) / 32 * 32 ∧
      adj d = adj D + (89 + 3 * ceilDiv len.toNat 32) ∧ I D ∧ AMem W D.memory img' := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  astore
  awalk
  astore
  awalk
  astore
  awalk
  aret
  refine ⟨D, rfl, _, _, hD, ?_, by omega, hI, hm⟩
  simp (disch := omega) only [B256.toNat_add, notmask_toNat, litToNat, Jaune.Nat.lo,
    Nat.reducePow, Nat.mod_eq_of_lt]
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1b42, Solidity's `finalize_allocation`: it moves the free pointer past `n` bytes at `p`
(rounded up to a word), or panics if that overflows 64 bits, for exactly 88. -/
theorem alloc_gas {p n t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = p :: n :: t :: S) (h60 : 0x60 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_1b42_c44 o) :
    ∃ D, o = .returned D ∧ ∃ img', D.stack = S ∧ adj d = adj D + 88 ∧ I D ∧
      AMem W D.memory img' := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    astore
    aret
    exact ⟨D, rfl, _, hD, hg, hI, hm⟩
  · adead

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1f22, Solidity's ABI decoder of one `bool` between `p` and `e`: it reverts unless the data
holds a whole word that is 0 or 1, and returns that word, for exactly 74. -/
theorem decbool_gas {p e t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = p :: e :: t :: S) (hp : p.toNat + 32 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_1f22_c50 o) :
    ∃ D, o = .returned D ∧ ∃ v, D.stack = v :: S ∧ adj d = adj D + 74 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    abranch
    · awalk
      aret
      exact ⟨D, rfl, _, hD, hg, hI, hm⟩
    · adead
  · adead

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- The copy of 0x202e that `_verify` calls when the verifier returned fewer than 32 bytes (entry
60): it allocates the `n` returned bytes at `fp` and decodes them as a `bool`. -/
theorem tail60_gas {n fp t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = n :: fp :: t :: S) (h60 : 0x60 ≤ 32 * W) (hp : fp.toNat + 32 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_202e_c60 o) :
    ∃ D, o = .returned D ∧ ∃ v img', D.stack = v :: S ∧ adj d = adj D + 204 ∧ I D ∧
      AMem W D.memory img' := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => alloc_gas hIs hI hm hs h60 run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, hs, hc, hI, hm⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  awalk
  ajump
  obtain ⟨D, ho, v, hD, hc, hI, hm⟩ := decbool_gas hIs hI hm hs hp run
  replace hg := acc_step hg hc
  exact ⟨D, ho, v, img1, hD, hg, hI, hm⟩

end Helpers

/-! ## `_verify` -/

/-- What `_verify` spends up to 0x1fb6, besides the `EXTCODEHASH` access charge: 139 for each of
the two calldata reads and 130 for the code around them. -/
def verifyArgsW : Nat := 408

/-- What `_verify` spends from 0x1fb6 to the verifier call: the two encodings (95 for the key,
1,610 for the signature, 3 per copied word) and 156 for the code around them. -/
def verifyEncW : Nat := 1861

/-- What `_verify` spends after a verifier call that answered: 318 when 32 bytes or more came
back, 334 otherwise. -/
def verifyPostW : Nat := 334

/-- What `_verify` spends besides the verifier's own gas: its work before and after the call,
up to 2,600 for the `EXTCODEHASH` and 100 for the call, the verifier's account then warm; 5,303
in all. -/
def verifyW : Nat := verifyArgsW + verifyEncW + 2600 + 100 + verifyPostW

theorem verifyW_eq : verifyW = 5303 := rfl

theorem le_step {a x y K c : Nat} (hg : a = x + K) (hc : x ≤ y + c) : a ≤ y + (c + K) := by
  omega

theorem eqCheck_ne_zero' {w : B256} (hw : w ≠ 0) : B256.eqCheck w 0 = 0 := by
  unfold B256.eqCheck
  simp [hw]

/-- The bytes `_verify` adds above the free pointer: the 4-byte selector, three head words, the
key's length word and 64 bytes, the signature's length word and 16,224 bytes, and the zero word
written after the signature. -/
def verifyMem : Nat := 0x4064

/-- What `_verify` runs after the verifier's `STATICCALL`. -/
abbrev verifyTail : SFunc :=
  .next (.reg (.swap 0)) (.next (.reg (.dup 1)) (.next (.reg .iszero)
    (.next (.push [10, 170] (by decide)) (t_2001_c41.branch t_0aaa_c41))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_verify` up to 0x1fb6: the verifier's hash check and the two calldata reads, which leave the
key's and the signature's lengths on the stack. -/
theorem verify_args {d : Devm} {x y r : B256} {S : List B256} {o : Outcome} {img : Bytes}
    {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hs : d.stack = x :: y :: r :: S) (hI : VReady verifierAdr d) {J : Devm → Prop} (hJs : Inv J)
    (hJa : ∀ b A, J b → J (addAccessedAddress b A)) (hJ : J d) (hm : AMem W d.memory img)
    (run : RunXQ Q accountProg sevm d t_1f3a_c41 o) :
    ∃ d' V qK qS, d'.stack = authLen sevm y (Bytes.toB256 [160]) :: qS :: x ::
        authLen sevm y (Bytes.toB256 [128]) :: qK :: V :: Bytes.toB256 [31, 221] ::
        Bytes.toB256 [32] :: Bytes.toB256 [31, 239] :: r :: S ∧
      V.toAdr = verifierAdr ∧
      adj d ≤ adj d' + (verifyArgsW + 2600) ∧
      VReady verifierAdr d' ∧ J d' ∧ verifierAdr ∈ d'.accessedAddresses ∧ AMem W d'.memory img ∧
      RunXQ Q accountProg sevm d' t_1fb6_c41 o := by
  have hIs := inv_and (inv_vready verifierAdr) hJs
  replace hI : VReady verifierAdr d ∧ J d := ⟨hI, hJ⟩
  clear hJ
  have hg : adj d = adj d + 0 := rfl
  awalk
  have hac := accessCost_le hfork verifierAdr d.accessedAddresses
  have h' := vs_extcodehash (A := verifierAdr) verifier_mask hfork run hs hI.1 hJs
    (fun b h => hJa b verifierAdr h) hI.2 hm
  clear run hs hI hm
  obtain ⟨d, w, hs, hc, hI, hJ, hwv, hm, run⟩ := h'
  xfin
  replace hI : (VReady verifierAdr d ∧ J d) ∧ verifierAdr ∈ d.accessedAddresses := ⟨⟨hI, hJ⟩, hwv⟩
  replace hIs : Inv (fun d => (VReady verifierAdr d ∧ J d) ∧ verifierAdr ∈ d.accessedAddresses) :=
    fun a b hab h => ⟨hIs a b hab h.1, hab.2.1 ▸ h.2⟩
  clear hwv hJ
  awalk
  abranch
  swap
  · adead
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => cdbytes_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => cdbytes_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q2, hs, hc, hI, hm⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  exact ⟨d, _, _, _, hs, verifier_mask, by unfold verifyArgsW; omega, hI.1.1, hI.1.2, hI.2, hm, run⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_verify` from 0x1fb6 to the verifier's `STATICCALL`: the encoding of
`verifyDigest(key, signature, digest)` at the free pointer, for a 48-byte key and a 16,224-byte
signature. -/
theorem verify_enc {d : Devm} {lenS qS x lenK qK V r fp : B256} {S : List B256} {o : Outcome}
    {img : Bytes} {W : Nat} {I : Devm → Prop} (hIs : Inv I) (hI : I d)
    (hs : d.stack = lenS :: qS :: x :: lenK :: qK :: V :: Bytes.toB256 [31, 221] ::
      Bytes.toB256 [32] :: Bytes.toB256 [31, 239] :: r :: S)
    (hm : AMem W d.memory img) (hfpw : ImgWord img 0x40 fp)
    (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : lenK.toNat = 48) (hsl : lenS.toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_1fb6_c41 o) :
    ∃ d' g is img', d'.stack = g :: V :: fp :: is :: fp :: Bytes.toB256 [32] :: fp :: r :: S ∧
      fp.toNat + is.toNat ≤ 32 * W ∧ fp.toNat + 32 ≤ 32 * W ∧
      adj d = adj d' + verifyEncW ∧ I d' ∧ AMem W d'.memory img' ∧
      RunXQ Q accountProg sevm d' (.next (.exec .staticcall) verifyTail) o := by
  unfold verifyMem at hroom
  have hg : adj d = adj d + 0 := rfl
  awalk
  rw [lit40, ImgWord.read hfpw] at hs
  astore
  awalk
  astore
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => encbytes_gas hIs hI hm hs (by awtac) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v1, img1, hs, hv1, hc, hI, hm⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  rw [hkl] at hv1 hg
  simp (disch := omega) only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow,
    Nat.mod_eq_of_lt] at hv1
  awalk
  astore
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => encbytes_gas hIs hI hm hs (by awtac) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v2, img2, hs, hv2, hc, hI, hm⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  rw [hsl] at hv2 hg
  awalk
  astore
  awalk
  rw [show ceilDiv 16224 32 = 507 by decide, show ceilDiv 48 32 = 2 by decide] at hg
  exact ⟨d, _, _, _, hs, by awtac, by awtac, by unfold verifyEncW; omega, hI, hm, run⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_verify` after a verifier call that pushed a nonzero flag: the answer's decoding and the
check that it is true. -/
theorem verify_post {d : Devm} {w fp r : B256} {S : List B256} {o : Outcome} {img : Bytes}
    {W : Nat} (hs : d.stack = w :: fp :: r :: S) (hw0 : w ≠ 0) (hm : AMem W d.memory img)
    (hroom : fp.toNat + verifyMem ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d verifyTail o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + verifyPostW ∧
      ∃ img', AMem W D.memory img' := by
  unfold verifyMem at hroom
  have hIs : Inv fun _ => True := inv_true
  have hI : True := trivial
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  swap
  · adead
  awalk
  abranch
  · exact absurd hw hw0
  awalk
  abranch
  · -- 32 bytes or more came back
    awalk
    have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => alloc_gas hIs hI hm hs (by awtac) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨img4, hs, hc, hI, hm⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => decbool_gas hIs hI hm hs (by awtac) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    awalk
    ajump
    awalk
    abranchTo
    · aret
      exact ⟨D, rfl, hD, by unfold verifyPostW; omega, _, hm⟩
    · adead
  · -- fewer than 32 bytes came back
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => tail60_gas hIs hI hm hs (by awtac) (by awtac) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨v, img5, hs, hc, hI, hm⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    awalk
    ajump
    awalk
    abranchTo
    · aret
      exact ⟨D, rfl, hD, by unfold verifyPostW; omega, _, hm⟩
    · adead

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`_verify`, charged**, over a run that keeps any fact `Q` at its instructions. -/
theorem verify_gasQ {d : Devm} {x y r fp : B256} {S : List B256} {o : Outcome} {img : Bytes}
    {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hV : d.getCode verifierAdr = SlhCap.code)
    (hm : AMem W d.memory img) (hfpw : ImgWord img 0x40 fp)
    (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm y (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm y (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_1f3a_c41 o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + (verifyW + gasMax) ∧
      ∃ img', AMem W D.memory img' := by
  obtain ⟨d₀, V, qK, qS, hs₀, hA, hc₀, hI₀, -, hwarm, hm₀, run₀⟩ :=
    verify_args hfork hs ⟨hr, hV⟩ inv_true (fun _ _ h => h) trivial hm run
  have hIs : Inv fun d => VReady verifierAdr d ∧ verifierAdr ∈ d.accessedAddresses :=
    fun a b hab h => ⟨inv_vready verifierAdr a b hab h.1, hab.2.1 ▸ h.2⟩
  obtain ⟨d₁, g, is, img₁, hs₁, hzi, hzo, hc₁, ⟨hI₁, hwarm⟩, hm₁, run₁⟩ :=
    verify_enc hIs ⟨hI₀, hwarm⟩ hs₀ hm₀ hfpw hroom hW hkl hsl run₀
  obtain ⟨d₂, w, hs₂, hok, run₂⟩ := vn_verifier hA hVnp hpre hfork run₁ hs₁ hI₁ hm₁ hzi hzo
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨d, hs, run⟩ := ks_swap run₂ hs₂ rfl
    obtain ⟨d, hs, run⟩ := ks_dup run hs rfl
    obtain ⟨d, hs, run⟩ := ks_iszero run hs
    obtain ⟨d, hs, run⟩ := ks_push run hs
    rcases kn_branch run hs with ⟨hw, -⟩ | ⟨-, _, run⟩
    · exact absurd hw (by decide)
    · adead
  obtain ⟨hcall, img₂, hm₂⟩ := hok hw0
  have hwarm' : sevm.benvStat.rules.gas.accessCost verifierAdr d₁.accessedAddresses = 100 := by
    simp only [GasSchedule.accessCost, hwarm, ↓reduceIte, gasWarmAccess]
  rw [hwarm'] at hcall
  obtain ⟨D, ho, hD, hc₃, img₃, hm₃⟩ := verify_post hs₂ hw0 hm₂ hroom run₂
  refine ⟨D, ho, hD, ?_, img₃, hm₃⟩
  unfold verifyW
  omega

/-- **`_verify`, charged.** -/
theorem verify_gas {d : Devm} {x y r fp : B256} {S : List B256} {o : Outcome} {img : Bytes}
    {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hV : d.getCode verifierAdr = SlhCap.code)
    (hm : AMem W d.memory img) (hfpw : ImgWord img 0x40 fp)
    (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm y (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm y (Bytes.toB256 [160])).toNat = 16224)
    (run : RunX accountProg sevm d t_1f3a_c41 o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + (verifyW + gasMax) ∧
      ∃ img', AMem W D.memory img' :=
  verify_gasQ hfork hpre hVnp hs hr hV hm hfpw hroom hW hkl hsl run.toQ

end Blanc.Lift.BrainChain.SlhAcct
