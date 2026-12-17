import Blanc.Lift.BrainChain.SlhGas.RunX
import Blanc.Lift.BrainChain.SlhCount.Walk
import Blanc.Lift.StepMemory

/-!
# What one instruction step charges

`adj d` is a state's gas plus the memory cost its memory size has already paid,
`calculateMemoryGasCost d.memory.size`.  Memory expansion moves gas from the first summand to the
second, so it leaves `adj` alone: an instruction step lowers `adj` by exactly its static charge and
its copy charge, whatever memory it touches.  Along a run the expansion charges therefore add up
to the memory cost of the final size, paid once (`gas_le_of_adj`).

One lemma per instruction the verifier's runtime contains, read off Jaune's step functions.
Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift

/-- The memory cost a state's memory size has paid. -/
def phi (d : Devm) : Nat := calculateMemoryGasCost d.memory.size

/-- Gas left plus the memory cost already paid. -/
def adj (d : Devm) : Nat := d.gasLeft + phi d

/-- **Gas from the adjusted account**: the gas a stretch of execution uses is the fall in `adj`
plus the memory cost of the final size. -/
theorem gas_le_of_adj {pre post : Devm} {G : Nat} (h : adj pre ≤ adj post + G) :
    pre.gasLeft - post.gasLeft ≤ G + phi post := by
  unfold adj at h
  omega

/-! ## Memory cost depends only on the word count -/

theorem calc_congr {a b : Nat} (h : ceilDiv a 32 = ceilDiv b 32) :
    calculateMemoryGasCost a = calculateMemoryGasCost b := by
  simp only [calculateMemoryGasCost, h]

theorem ceilDiv_eq (a : Nat) : ceilDiv a 32 = (a + 31) / 32 := by
  simp only [ceilDiv]; split <;> omega

theorem ceilDiv_mul32 (k : Nat) : ceilDiv (32 * k) 32 = k := by
  rw [ceilDiv_eq]; omega

theorem ceilDiv_ceil32 (n : Nat) : ceilDiv (ceil32 n) 32 = ceilDiv n 32 := by
  rw [ceilDiv_eq, ceilDiv_eq]
  unfold ceil32
  split
  · rfl
  · rename_i m hm
    omega

theorem ceilDiv_mono {a b : Nat} (h : a ≤ b) : ceilDiv a 32 ≤ ceilDiv b 32 := by
  rw [ceilDiv_eq, ceilDiv_eq]; omega

theorem ceilDiv_memExtSize (s i n : Nat) (hn : n ≠ 0) :
    ceilDiv (memExtSize s i n) 32 = max (ceilDiv s 32) (ceilDiv (i + n) 32) := by
  simp only [memExtSize, hn, ↓reduceIte, ceilDiv_mul32]

/-- A nonempty write leaves the memory size the expansion charge priced. -/
theorem calc_write (M : Mem) (i : Nat) (xs : Bytes) (hx : xs ≠ []) :
    calculateMemoryGasCost (M.write i xs).size =
      calculateMemoryGasCost (memExtSize M.size i xs.length) := by
  apply calc_congr
  have hn : xs.length ≠ 0 := by
    intro h; exact hx (List.eq_nil_of_length_eq_zero h)
  rw [ceilDiv_memExtSize _ _ _ hn]
  cases xs with
  | nil => exact absurd rfl hx
  | cons x xs =>
    simp only [Mem.write]
    split_ifs with h1 h2
    · have := ceilDiv_mono h1; simp only at this ⊢; omega
    · have := ceilDiv_mono h1; simp only at this ⊢; omega
    · simp only
      rw [ceilDiv_ceil32]
      have := ceilDiv_mono (show M.size ≤ i + (x :: xs).length by omega)
      omega

/-- Memory sizes only grow under the expansion. -/
theorem calc_memExtSize_ge (s i n : Nat) :
    calculateMemoryGasCost s ≤ calculateMemoryGasCost (memExtSize s i n) :=
  calculateMemoryGasCost_mono (memExtSize_ge s i n)

/-! ## Charges of the fixed-price instructions -/

variable {sevm : Sevm} {d d' : Devm} {S S' : List B256}

theorem adj_of {c : Nat} (hg : d.gasLeft = d'.gasLeft + c) (hm : d'.memory = d.memory) :
    adj d = adj d' + c := by
  unfold adj phi; rw [hm]; omega

theorem chargePush {c : Nat} {x : B256} (h : (chargeGas c d >>= Devm.push x) = .ok d') :
    d.gasLeft = d'.gasLeft + c ∧ d'.memory = d.memory := by
  refine ⟨(Devm.pushRun_exact h).2, ?_⟩
  rcases Except.bind_eq_ok h with ⟨d1, h1, h2⟩
  rw [Devm.push_memory h2]
  exact (Devm.burn_of_chargeGas h1).memory.symm

theorem cost_pushItem {x : B256} {c : Nat} (h : pushItem x c d = .ok d') : adj d = adj d' + c := by
  rw [pushItem_def] at h
  obtain ⟨hg, hm⟩ := chargePush h
  exact adj_of hg hm

theorem cost_applyBinary {f : B256 → B256 → B256} {c : Nat} (h : applyBinary f c d = .ok d') :
    adj d = adj d' + c := by
  rw [applyBinary_def] at h
  rcases Except.bind_eq_ok h with ⟨⟨x, d1⟩, h1, h⟩
  rcases Except.bind_eq_ok h with ⟨⟨y, d2⟩, h2, h⟩
  have := cost_pushItem h
  have e1 := Devm.pop_of_pop h1
  have e2 := Devm.pop_of_pop h2
  unfold adj phi at *
  rw [e1.gasLeft, e1.memory, e2.gasLeft, e2.memory]
  exact this

theorem cost_applyUnary {f : B256 → B256} {c : Nat} (h : applyUnary f c d = .ok d') :
    adj d = adj d' + c := by
  rw [applyUnary_def] at h
  rcases Except.bind_eq_ok h with ⟨⟨x, d1⟩, h1, h⟩
  have := cost_pushItem h
  have e1 := Devm.pop_of_pop h1
  unfold adj phi at *
  rw [e1.gasLeft, e1.memory]
  exact this

/-- A register instruction whose step is `applyBinary f c` (possibly behind a fork flag). -/
theorem cost_bin {r : Rinst} {f : B256 → B256 → B256} {c : Nat}
    (h : Ninst.Run sevm d (.reg r) d')
    (hr : ∀ pc, Rinst.runCore pc d sevm r = .ok d' → applyBinary f c d = .ok d') :
    adj d = adj d' + c := by
  rcases of_run_reg h with ⟨pc, run⟩
  exact cost_applyBinary (hr pc run)

theorem cost_un {r : Rinst} {f : B256 → B256} {c : Nat}
    (h : Ninst.Run sevm d (.reg r) d')
    (hr : ∀ pc, Rinst.runCore pc d sevm r = .ok d' → applyUnary f c d = .ok d') :
    adj d = adj d' + c := by
  rcases of_run_reg h with ⟨pc, run⟩
  exact cost_applyUnary (hr pc run)

theorem cost_item {r : Rinst} {x : B256} {c : Nat}
    (h : Ninst.Run sevm d (.reg r) d')
    (hr : ∀ pc, Rinst.runCore pc d sevm r = .ok d' → pushItem x c d = .ok d') :
    adj d = adj d' + c := by
  rcases of_run_reg h with ⟨pc, run⟩
  exact cost_pushItem (hr pc run)

theorem cost_add (h : Ninst.Run sevm d (.reg .add) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_sub (h : Ninst.Run sevm d (.reg .sub) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_mul (h : Ninst.Run sevm d (.reg .mul) d') : adj d = adj d' + 5 :=
  cost_bin h fun _ r => r
theorem cost_div (h : Ninst.Run sevm d (.reg .div) d') : adj d = adj d' + 5 :=
  cost_bin h fun _ r => r
theorem cost_and (h : Ninst.Run sevm d (.reg .and) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_or (h : Ninst.Run sevm d (.reg .or) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_xor (h : Ninst.Run sevm d (.reg .xor) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_eq (h : Ninst.Run sevm d (.reg .eq) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_lt (h : Ninst.Run sevm d (.reg .lt) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_gt (h : Ninst.Run sevm d (.reg .gt) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_slt (h : Ninst.Run sevm d (.reg .slt) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r
theorem cost_shl (h : Ninst.Run sevm d (.reg .shl) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => by
    simp only [Rinst.runCore] at r
    split at r
    · exact r
    · cases r
theorem cost_shr (h : Ninst.Run sevm d (.reg .shr) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => by
    simp only [Rinst.runCore] at r
    split at r
    · exact r
    · cases r
theorem cost_iszero (h : Ninst.Run sevm d (.reg .iszero) d') : adj d = adj d' + 3 :=
  cost_un h fun _ r => r
theorem cost_not (h : Ninst.Run sevm d (.reg .not) d') : adj d = adj d' + 3 :=
  cost_un h fun _ r => r
theorem cost_calldatasize (h : Ninst.Run sevm d (.reg .calldatasize) d') : adj d = adj d' + 2 :=
  cost_item h fun _ r => r
theorem cost_callvalue (h : Ninst.Run sevm d (.reg .callvalue) d') : adj d = adj d' + 2 :=
  cost_item h fun _ r => r
theorem cost_returndatasize (h : Ninst.Run sevm d (.reg .returndatasize) d') :
    adj d = adj d' + 2 :=
  cost_item h fun _ r => r

theorem cost_pop (h : Ninst.Run sevm d (.reg .pop) d') : adj d = adj d' + 2 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨d1, h1, h2⟩
  have hg := Devm.gasLeft_of_chargeGas h2
  have hm := (Devm.burn_of_chargeGas h2).memory
  rcases hp : d.pop with _ | ⟨x, d0⟩ <;> rw [hp] at h1 <;> simp only [Functor.mapRev,
    Functor.map, Except.map, reduceCtorEq, Except.ok.injEq] at h1
  subst h1
  have e := Devm.pop_of_pop hp
  unfold adj phi
  rw [e.gasLeft, e.memory, hm, hg]
  simp only [gBase]; omega

theorem cost_dup {k : Fin 16} (h : Ninst.Run sevm d (.reg (.dup k)) d') : adj d = adj d' + 3 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨d1, h1, h2⟩
  have hg := Devm.gasLeft_of_chargeGas h1
  have hm := (Devm.burn_of_chargeGas h1).memory
  split at h2
  · cases h2
  · have := Devm.push_memory h2
    have hg2 := (Devm.push_of_push h2).gasLeft
    unfold adj phi
    rw [this, ← hm, hg, hg2]
    simp only [gVerylow]; omega

theorem cost_swap {k : Fin 16} (h : Ninst.Run sevm d (.reg (.swap k)) d') :
    adj d = adj d' + 3 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨d1, h1, h2⟩
  have hg := Devm.gasLeft_of_chargeGas h1
  have hm := (Devm.burn_of_chargeGas h1).memory
  split at h2
  · cases h2
  · cases h2
    unfold adj phi
    rw [hg, hm]
    show d1.gasLeft + 3 + calculateMemoryGasCost d1.memory.size =
      d1.gasLeft + calculateMemoryGasCost d1.memory.size + 3
    omega

theorem cost_push {xs : Bytes} {le : xs.length ≤ 32} (h : Ninst.Run sevm d (.push xs le) d') :
    adj d = adj d' + (if xs = [] then 2 else 3) := by
  rcases h with ⟨xl, _, pc, run⟩
  simp only [Ninst.StepRun, Ninst.step_push] at run
  split at run
  · simp only [Step.run_ofExecution, reduceCtorEq, and_false] at run
  · simp only [Step.run_ofExecution] at run
    obtain ⟨hg, hm⟩ := chargePush run.2.symm
    rw [adj_of hg hm]
    split <;> rfl

theorem cost_calldataload (h : Ninst.Run sevm d (.reg .calldataload) d') :
    adj d = adj d' + 3 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨⟨x, d1⟩, h1, h2⟩
  rcases Except.bind_eq_ok h2 with ⟨d2, h3, h4⟩
  have e := Devm.pop_of_pop h1
  obtain ⟨hg, hm⟩ := chargePush (show (chargeGas gVerylow d1 >>= Devm.push _) = .ok d' by
    rw [h3]; exact h4)
  unfold adj phi
  rw [e.gasLeft, e.memory, ← hm, hg]
  simp only [gVerylow]; omega

theorem cost_gas (h : Ninst.Run sevm d (.reg .gas) d') : adj d = adj d' + 2 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨d1, h1, h2⟩
  have hg := Devm.gasLeft_of_chargeGas h1
  have hm := (Devm.burn_of_chargeGas h1).memory
  have := Devm.push_memory h2
  have hg2 := (Devm.push_of_push h2).gasLeft
  unfold adj phi
  rw [this, ← hm, hg, hg2]
  simp only [gBase]; omega

/-! ## Charges of the memory instructions -/

theorem Array.length_sliceD_aux {ξ : Type} (xs : Array ξ) :
    ∀ (n : Nat) (acc : List ξ) (m : Nat) (x : ξ),
      (Array.sliceD.aux xs acc m n x).length = acc.length + n
  | 0, acc, m, x => rfl
  | n + 1, acc, m, x => by
    rw [Array.sliceD.aux, Array.length_sliceD_aux xs n]
    simp only [List.length_cons]; omega

theorem Array.length_sliceD' {ξ : Type} (xs : Array ξ) (m n : Nat) (x : ξ) :
    (xs.sliceD m n x).length = n := by
  unfold Array.sliceD
  rw [Array.length_sliceD_aux]; simp

/-- The accounting of a step that charges `c` plus the expansion to `e` and leaves memory priced
as `e`. -/
theorem adj_mem {c e : Nat}
    (hg : d.gasLeft = d'.gasLeft + (c + (calculateMemoryGasCost e -
      calculateMemoryGasCost d.memory.size)))
    (hle : d.memory.size ≤ e)
    (he : calculateMemoryGasCost d'.memory.size = calculateMemoryGasCost e) :
    adj d = adj d' + c := by
  have := calculateMemoryGasCost_mono hle
  unfold adj phi
  rw [he]
  omega

theorem popToNat_eq {i : Nat} {d1 : Devm} (h : d.popToNat = .ok (i, d1)) :
    d1.gasLeft = d.gasLeft ∧ d1.memory = d.memory := by
  obtain ⟨x, p⟩ := Devm.pop_of_popToNat h
  exact ⟨p.gasLeft.symm, p.memory.symm⟩

theorem cost_mload (h : Ninst.Run sevm d (.reg .mload) d') : adj d = adj d' + 3 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨⟨i, d1⟩, h1, h2⟩
  rcases Except.bind_eq_ok h2 with ⟨d3, h3, h4⟩
  dsimp only at h3 h4
  obtain ⟨g1, m1⟩ := popToNat_eq h1
  have hg := Devm.gasLeft_of_chargeGas h3
  have hm := (Devm.burn_of_chargeGas h3).memory
  have m4 := Devm.push_memory h4
  have g4 := (Devm.push_of_push h4).gasLeft
  apply adj_mem (e := memExtSize d.memory.size i 32) (c := 3)
  · rw [← g1, hg, ← g4]
    show _ + (gVerylow + d1.extCost [(i, 32)]) = _
    simp only [Devm.extCost, memExtsSize, m1, gVerylow]
    rfl
  · exact memExtSize_ge _ _ _
  · rw [m4]
    show calculateMemoryGasCost (memExtSize d3.memory.size i 32) = _
    rw [← hm, m1]

theorem cost_mstore (h : Ninst.Run sevm d (.reg .mstore) d') : adj d = adj d' + 3 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨⟨i, d1⟩, h1, h2⟩
  rcases Except.bind_eq_ok h2 with ⟨⟨v, d2⟩, h3, h4⟩
  rcases Except.bind_eq_ok h4 with ⟨d3, h5, h6⟩
  dsimp only at h3 h5 h6
  obtain ⟨g1, m1⟩ := popToNat_eq h1
  have p2 := Devm.pop_of_pop h3
  have em2 : d2.memory = d.memory := (show d1.memory = d2.memory from p2.memory).symm.trans m1
  have eg2 : d2.gasLeft = d.gasLeft := (show d1.gasLeft = d2.gasLeft from p2.gasLeft).symm.trans g1
  have hg := Devm.gasLeft_of_chargeGas h5
  have hm : d2.memory = d3.memory := (Devm.burn_of_chargeGas h5).memory
  cases h6
  apply adj_mem (e := memExtSize d.memory.size i 32) (c := 3)
  · rw [← eg2, hg]
    change d3.gasLeft + _ = d3.gasLeft + _
    simp only [Devm.extCost, memExtsSize, em2, gVerylow]
  · exact memExtSize_ge _ _ _
  · rw [Devm.memWrite_memory, calc_write _ _ _ (by
      intro e; have := congrArg List.length e; simp [B256.length_toBytes] at this),
      B256.length_toBytes, ← hm, em2]

theorem cost_mstore8 (h : Ninst.Run sevm d (.reg .mstore8) d') : adj d = adj d' + 3 := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  rcases Except.bind_eq_ok run with ⟨⟨i, d1⟩, h1, h2⟩
  rcases Except.bind_eq_ok h2 with ⟨⟨v, d2⟩, h3, h4⟩
  rcases Except.bind_eq_ok h4 with ⟨d3, h5, h6⟩
  dsimp only at h3 h5 h6
  obtain ⟨g1, m1⟩ := popToNat_eq h1
  have p2 := Devm.pop_of_pop h3
  have em2 : d2.memory = d.memory := (show d1.memory = d2.memory from p2.memory).symm.trans m1
  have eg2 : d2.gasLeft = d.gasLeft := (show d1.gasLeft = d2.gasLeft from p2.gasLeft).symm.trans g1
  have hg := Devm.gasLeft_of_chargeGas h5
  have hm : d2.memory = d3.memory := (Devm.burn_of_chargeGas h5).memory
  cases h6
  apply adj_mem (e := memExtSize d.memory.size i 1) (c := 3)
  · rw [← eg2, hg]
    change d3.gasLeft + _ = d3.gasLeft + _
    simp only [Devm.extCost, memExtsSize, em2, gVerylow]
  · exact memExtSize_ge _ _ _
  · rw [Devm.memWrite_memory, calc_write _ _ _ (List.cons_ne_nil _ _), ← hm, em2]
    rfl

/-- Any write, empty or not, leaves the memory priced as its expansion. -/
theorem calc_write' (M : Mem) (i : Nat) (xs : Bytes) :
    calculateMemoryGasCost (M.write i xs).size =
      calculateMemoryGasCost (memExtSize M.size i xs.length) := by
  cases xs with
  | nil => simp only [Mem.write, List.length_nil, memExtSize, ↓reduceIte]
  | cons x xs => exact calc_write _ _ _ (List.cons_ne_nil _ _)

theorem withStack_gasLeft (d : Devm) (S : List B256) : (d.withStack S).gasLeft = d.gasLeft := rfl
theorem withStack_memory (d : Devm) (S : List B256) : (d.withStack S).memory = d.memory := rfl

section Copies
variable {x y z : B256}

theorem cost_mcopy (h : Ninst.Run sevm d (.reg .mcopy) d') (hs : d.stack = x :: y :: z :: S) :
    adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at run
  split at run
  · split at run
    · cases run
    · rename_i d5 h7
      cases run
      have hg := Devm.gasLeft_of_chargeGas h7
      have hm : (d.withStack S).memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
      apply adj_mem (e := memExtsSize d.memory.size [(y.toNat, z.toNat), (x.toNat, z.toNat)])
      · rw [← withStack_gasLeft d S, hg]
        change d5.gasLeft + _ = d5.gasLeft + _
        simp only [Devm.extCost, withStack_memory, gVerylow, gasCopy]
      · exact memExtsSize_ge _ _
      · rw [Devm.memWrite_memory, calc_write', Devm.memRead]
        simp only [Mem.read, Mem.extend, Array.length_sliceD']
        rw [← hm, withStack_memory]
        rfl
  · cases run

theorem cost_calldatacopy (h : Ninst.Run sevm d (.reg .calldatacopy) d')
    (hs : d.stack = x :: y :: z :: S) : adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at run
  split at run
  · cases run
  · rename_i d5 h7
    cases run
    have hg := Devm.gasLeft_of_chargeGas h7
    have hm : (d.withStack S).memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
    apply adj_mem (e := memExtsSize d.memory.size [(x.toNat, z.toNat)])
    · rw [← withStack_gasLeft d S, hg]
      change d5.gasLeft + _ = d5.gasLeft + _
      simp only [Devm.extCost, withStack_memory, gVerylow, gasCopy]
    · exact memExtsSize_ge _ _
    · rw [Devm.memWrite_memory, calc_write', List.length_sliceD, ← hm, withStack_memory]
      rfl

theorem cost_codecopy (h : Ninst.Run sevm d (.reg .codecopy) d')
    (hs : d.stack = x :: y :: z :: S) : adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at run
  split at run
  · cases run
  · rename_i d5 h7
    cases run
    have hg := Devm.gasLeft_of_chargeGas h7
    have hm : (d.withStack S).memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
    apply adj_mem (e := memExtsSize d.memory.size [(x.toNat, z.toNat)])
    · rw [← withStack_gasLeft d S, hg]
      change d5.gasLeft + _ = d5.gasLeft + _
      simp only [Devm.extCost, withStack_memory, gVerylow, gasCopy]
    · exact memExtsSize_ge _ _
    · rw [Devm.memWrite_memory, calc_write', ByteArray.length_sliceD, ← hm, withStack_memory]
      rfl

theorem cost_returndatacopy (h : Ninst.Run sevm d (.reg .returndatacopy) d')
    (hs : d.stack = x :: y :: z :: S) : adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at run
  split at run
  · cases run
  · rename_i d5 h7
    split at run
    · cases run
    · cases run
      have hg := Devm.gasLeft_of_chargeGas h7
      have hm : (d.withStack S).memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
      apply adj_mem (e := memExtsSize d.memory.size [(x.toNat, z.toNat)])
      · rw [← withStack_gasLeft d S, hg]
        change d5.gasLeft + _ = d5.gasLeft + _
        simp only [Devm.extCost, withStack_memory, gVerylow, gReturnDataCopy]
      · exact memExtsSize_ge _ _
      · rw [Devm.memWrite_memory, calc_write', List.length_sliceD, ← hm, withStack_memory]
        rfl

end Copies

end Blanc.Lift.BrainChain.SlhGas
