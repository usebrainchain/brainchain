import Blanc.Lift.BrainChain.SlhAcct.Frame
import Blanc.StorageAccessGas

/-!
# What the account's other instructions charge

The account runs instructions the verifier never does: it reads its own address, the chain id
and the block time, hashes with `KECCAK256`, reads and writes storage, emits logs and reads
another account's code size and code hash.  As in `SlhGas.Cost`, each lemma reads a step's charge
off Jaune's step function in terms of `adj`, the gas left plus the memory price already paid, so
memory expansion stays out of the charge.  Storage and account reads are priced as Jaune prices
them, warm or cold; `SSTORE` by Blanc's `sstoreCost` (EIP-2929 access plus EIP-2200 value cost),
at most 22,100.

Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas

variable {sevm : Sevm} {d d' : Devm}

theorem cost_address (h : Ninst.Run sevm d (.reg .address) d') : adj d = adj d' + 2 :=
  cost_item h fun _ r => r

theorem cost_timestamp (h : Ninst.Run sevm d (.reg .timestamp) d') : adj d = adj d' + 2 :=
  cost_item h fun _ r => r

theorem cost_chainid (h : Ninst.Run sevm d (.reg .chainid) d') : adj d = adj d' + 2 :=
  cost_item h fun _ r => by
    simp only [Rinst.runCore] at r
    split at r
    · exact r
    · cases r

/-- `SLOAD` of `key` charges 100 for a warm slot and 2,100 for a cold one (`sloadCost`). -/
theorem cost_sload_St {b : Devm} {key : B256} {S : List B256} {M : Mem} {G : Nat}
    (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (key :: S) M G) (.reg .sload) d') :
    adj (St b (key :: S) M G) = adj d' + sloadCost sevm b key := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, hfork.rules_access] at run
  rw [show (St b (key :: S) M G).pop = .ok (key, St b S M G) from rfl] at run
  simp only [Except.bind_ok] at run
  unfold sloadCost
  have hk : (St b S M G).accessedStorageKeys = b.accessedStorageKeys := rfl
  rw [hk] at run
  split at run <;> rename_i hmem <;> simp only [hmem, ↓reduceIte]
  all_goals
    rcases Except.bind_eq_ok run with ⟨d2, h3, h4⟩
    have hg := Devm.gasLeft_of_chargeGas h3
    have hm : M = d2.memory := (Devm.burn_of_chargeGas h3).memory
    have m4 : d'.memory = (Devm.balReadStorage sevm.benvStat.rules sevm.currentTarget key d2).memory :=
      Devm.push_memory h4
    have g4 : (Devm.balReadStorage sevm.benvStat.rules sevm.currentTarget key d2).gasLeft =
      d'.gasLeft := (Devm.push_of_push h4).gasLeft
    change d'.memory = d2.memory at m4
    change d2.gasLeft = d'.gasLeft at g4
    unfold adj phi
    rw [m4, ← g4, ← hm]
    change G = d2.gasLeft + _ at hg
    change G + calculateMemoryGasCost M.size = _
    simp only [gasWarmAccess, gasColdSload] at hg ⊢
    omega

/-- `SSTORE` of `v` at `key` charges `sstoreCost`: 2,100 more for a cold slot, and 20,000 to set
a slot that was zero at the start of the transaction and is unchanged so far, 2,900 to change
one that was not, 100 otherwise. -/
theorem cost_sstore_St {b : Devm} {key v : B256} {S : List B256} {M : Mem} {G : Nat}
    (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (key :: v :: S) M G) (.reg .sstore) d') :
    adj (St b (key :: v :: S) M G) = adj d' + sstoreCost sevm b key v := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, hfork.rules_stateGas_none, hfork.rules_sstore,
    hfork.rules_access] at run
  rw [show (St b (key :: v :: S) M G).pop = .ok (key, St b (v :: S) M G) from rfl] at run
  simp only [Except.bind_ok] at run
  rw [show (St b (v :: S) M G).pop = .ok (v, St b S M G) from rfl] at run
  simp only [Except.bind_ok] at run
  simp only [Devm.balReadStorage_of_bal_none hfork.rules_bal_none,
    Devm.balReadAccount_of_bal_none hfork.rules_bal_none] at run
  have hO : (St b S M G).getOrigStorVal sevm sevm.currentTarget key =
    b.getOrigStorVal sevm sevm.currentTarget key := rfl
  have hC : (St b S M G).getStorVal sevm.currentTarget key =
    b.getStorVal sevm.currentTarget key := rfl
  have hK : (St b S M G).accessedStorageKeys = b.accessedStorageKeys := rfl
  rw [hO, hC, hK] at run
  unfold sstoreCost sstoreValueCost
  generalize b.getOrigStorVal sevm sevm.currentTarget key = O at run ⊢
  generalize b.getStorVal sevm.currentTarget key = C at run ⊢
  rcases Except.bind_eq_ok run with ⟨u, -, run⟩
  rcases Except.bind_eq_ok run with ⟨Y, hcharge, run⟩
  rcases Except.bind_eq_ok run with ⟨u2, -, run⟩
  injection run with hd'
  subst hd'
  have hg := Devm.gasLeft_of_chargeGas hcharge
  have hm := (Devm.burn_of_chargeGas hcharge).memory
  unfold adj phi
  by_cases hmem : (sevm.currentTarget, key) ∈ b.accessedStorageKeys <;>
    simp only [hmem, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hg hm ⊢ <;>
    change G = Y.gasLeft + _ at hg <;> change M = Y.memory at hm <;>
    change G + calculateMemoryGasCost M.size = Y.gasLeft + calculateMemoryGasCost Y.memory.size + _ <;>
    rw [← hm] <;> split_ifs at hg ⊢ <;>
    simp only [gasWarmAccess, gasColdSload, gasStorageSet, gasStorageUpdate] at hg ⊢ <;> omega

/-- An `SSTORE` charges at most 22,100. -/
theorem sstoreCost_le' (sevm : Sevm) (b : Devm) (key v : B256) : sstoreCost sevm b key v ≤ 22100 := by
  unfold sstoreCost sstoreValueCost
  split_ifs <;> simp only [gasWarmAccess, gasColdSload, gasStorageSet, gasStorageUpdate] <;> omega

/-- `KECCAK256` over `y` bytes at `x` charges `30 + 6 × ⌈y / 32⌉` and extends memory over the
window. -/
theorem cost_keccak {x y : B256} {S : List B256} (h : Ninst.Run sevm d (.reg .keccak256) d')
    (hs : d.stack = x :: y :: S) :
    adj d = adj d' + (30 + 6 * ceilDiv y.toNat 32) ∧
      d'.memory.size = memExtSize d.memory.size x.toNat y.toNat := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at run
  split at run
  · cases run
  rename_i d5 h7
  have hg := Devm.gasLeft_of_chargeGas h7
  have hm : (d.withStack S).memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
  have m4 := Devm.push_memory run
  have g4 := (Devm.push_of_push run).gasLeft
  change d'.memory = d5.memory.extend x.toNat y.toNat at m4
  change d5.gasLeft = d'.gasLeft at g4
  have hsz : d'.memory.size = memExtSize d.memory.size x.toNat y.toNat := by
    rw [m4, ← hm]
    rfl
  refine ⟨?_, hsz⟩
  apply adj_mem (e := memExtSize d.memory.size x.toNat y.toNat)
  · rw [← withStack_gasLeft d S, hg, g4]
    simp only [Devm.extCost, memExtsSize, withStack_memory, gKeccak256, gasKeccak256Word]
  · exact memExtSize_ge _ _ _
  · rw [hsz]

theorem Devm.popN_memory_gasLeft {n : Nat} : ∀ {a b : Devm} {xs : List B256},
    a.popN n = .ok (xs, b) → b.memory = a.memory ∧ b.gasLeft = a.gasLeft := by
  induction n with
  | zero =>
    intro a b xs h
    rw [Devm.popN_def] at h
    cases h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro a b xs h
    rw [Devm.popN_def] at h
    rcases Except.bind_eq_ok h with ⟨⟨x, d1⟩, h1, h2⟩
    rcases Except.bind_eq_ok h2 with ⟨⟨ys, d3⟩, h3, h4⟩
    injection h4 with h5
    cases h5
    have e := Devm.pop_of_pop h1
    obtain ⟨m, g⟩ := ih h3
    exact ⟨m.trans e.memory.symm, g.trans e.gasLeft.symm⟩

/-- `LOGn` over `y` bytes at `x` charges `375 + 8 × y + 375 × n` and extends memory over the
window. -/
theorem cost_log {n : Fin 5} {x y : B256} {S : List B256} (h : Ninst.Run sevm d (.reg (.log n)) d')
    (hs : d.stack = x :: y :: S) :
    adj d = adj d' + (375 + 8 * y.toNat + 375 * n.val) ∧
      d'.memory.size = memExtSize d.memory.size x.toNat y.toNat := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at run
  split at run
  · cases run
  rename_i v hpop
  split at run
  · cases run
  rename_i d5 h7
  split at run
  · cases run
  cases run
  have hp := Devm.popN_memory_gasLeft hpop
  have hg := Devm.gasLeft_of_chargeGas h7
  have hm : v.2.memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
  have hsz : ((d5.memRead x.toNat y.toNat).2.addLog
      { address := sevm.currentTarget, topics := v.1,
        data := (d5.memRead x.toNat y.toNat).1 }).memory.size =
      memExtSize d.memory.size x.toNat y.toNat := by
    rw [← withStack_memory d S, ← hp.1, hm]
    rfl
  refine ⟨?_, hsz⟩
  apply adj_mem (e := memExtSize d.memory.size x.toNat y.toNat)
  · rw [← withStack_gasLeft d S, ← hp.2, hg]
    change d5.gasLeft + _ = d5.gasLeft + _
    simp only [Devm.extCost, memExtsSize, gLog, gLogdata, gLogtopic, hp.1, withStack_memory]
  · exact memExtSize_ge _ _ _
  · rw [hsz]

/-- `EXTCODEHASH` of the account `A` charges its access: 100 warm, the schedule's cold charge
otherwise. -/
theorem cost_extcodehash_St {b : Devm} {V : B256} {A : Adr} {S : List B256} {M : Mem} {G : Nat}
    (hA : V.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (V :: S) M G) (.reg .extcodehash) d') :
    adj (St b (V :: S) M G) = adj d' + sevm.benvStat.rules.gas.accessCost A b.accessedAddresses := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, hfork.rules_access] at run
  split at run
  · rw [show (St b (V :: S) M G).popToAdr = .ok (A, St b S M G) from by rw [← hA]; rfl] at run
    simp only [Except.bind_ok] at run
    simp only [Devm.balReadAccount_of_bal_none hfork.rules_bal_none] at run
    have hk : (St b S M G).accessedAddresses = b.accessedAddresses := rfl
    rw [hk] at run
    unfold GasSchedule.accessCost
    split at run <;> rename_i hmem <;> simp only [hmem, ↓reduceIte]
    all_goals
      rcases Except.bind_eq_ok run with ⟨d2, h3, h4⟩
      have hg := Devm.gasLeft_of_chargeGas h3
      have hm : M = d2.memory := (Devm.burn_of_chargeGas h3).memory
      have m4 : d'.memory = d2.memory := Devm.push_memory h4
      have g4 : d2.gasLeft = d'.gasLeft := (Devm.push_of_push h4).gasLeft
      unfold adj phi
      rw [m4, ← g4, ← hm]
      change G = d2.gasLeft + _ at hg
      change G + calculateMemoryGasCost M.size = _
      try simp only [gasWarmAccess] at hg ⊢
      omega
  · cases run

/-- `EXTCODESIZE` of the account `A` charges its access plus the schedule's code-read surcharge. -/
theorem cost_extcodesize_St {b : Devm} {V : B256} {A : Adr} {S : List B256} {M : Mem} {G : Nat}
    (hA : V.toAdr = A) (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (V :: S) M G) (.reg .extcodesize) d') :
    adj (St b (V :: S) M G) = adj d' + (sevm.benvStat.rules.gas.accessCost A b.accessedAddresses +
      sevm.benvStat.rules.gas.codeReadSurcharge) := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore, hfork.rules_access] at run
  rw [show (St b (V :: S) M G).popToAdr = .ok (A, St b S M G) from by rw [← hA]; rfl] at run
  simp only [Except.bind_ok] at run
  simp only [Devm.balReadAccount_of_bal_none hfork.rules_bal_none] at run
  have hk : (St b S M G).accessedAddresses = b.accessedAddresses := rfl
  rw [hk] at run
  unfold GasSchedule.accessCost
  split at run <;> rename_i hmem <;> simp only [hmem, ↓reduceIte]
  all_goals
    rcases Except.bind_eq_ok run with ⟨d2, h3, h4⟩
    have hg := Devm.gasLeft_of_chargeGas h3
    have hm : M = d2.memory := (Devm.burn_of_chargeGas h3).memory
    have m4 : d'.memory = d2.memory := Devm.push_memory h4
    have g4 : d2.gasLeft = d'.gasLeft := (Devm.push_of_push h4).gasLeft
    unfold adj phi
    rw [m4, ← g4, ← hm]
    change G = d2.gasLeft + _ at hg
    change G + calculateMemoryGasCost M.size = _
    try simp only [gasWarmAccess] at hg ⊢
    omega


/-- No covered fork adds a code-read surcharge to `EXTCODESIZE`. -/
theorem codeReadSurcharge_zero (hfork : CoveredFork sevm.benvStat.fork) :
    sevm.benvStat.rules.gas.codeReadSurcharge = 0 :=
  hfork.cases (motive := fun f => (Fork.ruleSet f).gas.codeReadSurcharge = 0) rfl rfl rfl rfl

end Blanc.Lift.BrainChain.SlhAcct
