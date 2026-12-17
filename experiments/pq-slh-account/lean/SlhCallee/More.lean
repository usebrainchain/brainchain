import Blanc.Lift.BrainChain.SlhCallee.Ledger
import Blanc.Lift.CodeSizeWalk
import Blanc.Lift.RunPWalk
import Blanc.Lift.InvWalkOps

/-!
# More callee steps

The steps a contract that calls out needs beyond the token's: `ADDRESS`, `TIMESTAMP`, `GAS`,
`RETURNDATASIZE`, `CALLDATACOPY`, `RETURNDATACOPY` and `EXTCODESIZE`, each as a `RunE` step that
either stops for want of gas or charges its exact cost, and the walk tactics that use them.

Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

section Steps

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f : SFunc} {o : OutE}
  {img : Bytes} {W : Nat} {I : Devm → Prop}
  (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img) (ho : d.output = [])
include hIs hI hm ho

theorem es_address (run : RunE fs sevm d (.next (.reg .address) f) o) (hs : d.stack = S)
    (hS : S.length < 1024) : BinE fs sevm I W img d S f o 2 sevm.currentTarget.toB256 :=
  es_item2 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) ri_address

theorem es_timestamp (run : RunE fs sevm d (.next (.reg .timestamp) f) o) (hs : d.stack = S)
    (hS : S.length < 1024) : BinE fs sevm I W img d S f o 2 sevm.benvStat.time :=
  es_item2 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) ri_timestamp

theorem es_returndatasize (run : RunE fs sevm d (.next (.reg .returndatasize) f) o)
    (hs : d.stack = S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 2 d.returnData.length.toB256 :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_pushItem (r := .returndatasize)
      (x := d.returnData.length.toB256) (by decide) rfl hG (hs ▸ hS)⟩)
    fun h => by
      have hc := cost_returndatasize h
      rw [St.self hs rfl] at h
      exact ⟨hc, ri_returndatasize h⟩

/-- `GAS`: the word it pushes is the gas left, left unknown. -/
theorem es_gas (run : RunE fs sevm d (.next (.reg .gas) f) o) (hs : d.stack = S)
    (hS : S.length < 1024) :
    Stopped W 2 (adj d) o ∨ ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  rcases es_gen (c := 2)
      (P := fun d' => ∃ w G', d' = St d (w :: S) d.memory G' ∧ adj d = adj d' + 2)
      ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_gas (G := G) hG (hs ▸ hS)⟩)
      (fun h => by
        have hc := cost_gas h
        rw [St.self hs rfl] at h
        obtain ⟨w, G', hd⟩ := ri_gas h
        exact ⟨w, G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨w, G', rfl, hc⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he⟩
  · exact .inr ⟨_, w, rfl, hc, hIs _ _ (sameC_St _ _ _ _) hI, hm, ho, run'⟩

/-- `CALLDATACOPY` of `z` bytes of the data at `y` to `x`, within `32 * W` bytes. -/
theorem es_calldatacopy {x y z : B256} (run : RunE fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hz : x.toNat + z.toNat ≤ 32 * W) :
    Stopped W (3 + 3 * ceilDiv z.toNat 32) (adj d) o ∨ ∃ d', d'.stack = S ∧
      adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img x.toNat (sevm.data.sliceD y.toNat z.toNat 0)) ∧
      d'.output = [] ∧ RunE fs sevm d' f o := by
  have hx := extCost_add (d := d) (i := x.toNat) (z := z.toNat)
  have hW := memExt_le_W (s := d.memory.size) hm.2.2 hz
  rcases es_gen (c := 3 + 3 * ceilDiv z.toNat 32 + d.extCost [⟨x.toNat, z.toNat⟩])
      (P := fun d' => ∃ G', d' = St d S (d.memory.write x.toNat (sevm.data.sliceD y.toNat z.toNat 0))
        G' ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32))
      ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_calldatacopy_of hs rfl rfl hG⟩)
      (fun h => by
        have hc := cost_calldatacopy h hs
        rw [St.self hs rfl] at h
        obtain ⟨G', hd⟩ := ri_calldatacopy h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) hI, ⟨Mem.Reads.write hm.2.1 hm.1 _ _,
      Mem.Wf.write hm.2.1 _ _, Mem.size_write_W (n := x.toNat)
        (xs := sevm.data.sliceD y.toNat z.toNat 0) hm.2.2 (by rw [sliceD_length']; exact hz)⟩,
      ho, run'⟩

/-- `RETURNDATACOPY` of `z` bytes of the return data at `y` to `x`, the window inside the return
data. -/
theorem es_returndatacopy {x y z : B256} (run : RunE fs sevm d (.next (.reg .returndatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hb : y.toNat + z.toNat ≤ d.returnData.length)
    (hz : x.toNat + z.toNat ≤ 32 * W) :
    Stopped W (3 + 3 * ceilDiv z.toNat 32) (adj d) o ∨ ∃ d', d'.stack = S ∧
      adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img x.toNat (d.returnData.sliceD y.toNat z.toNat 0)) ∧
      d'.output = [] ∧ RunE fs sevm d' f o := by
  have hx := extCost_add (d := d) (i := x.toNat) (z := z.toNat)
  have hW := memExt_le_W (s := d.memory.size) hm.2.2 hz
  rcases es_gen (c := 3 + 3 * ceilDiv z.toNat 32 + d.extCost [⟨x.toNat, z.toNat⟩])
      (P := fun d' => ∃ G', d' = St d S
        (d.memory.write x.toNat (d.returnData.sliceD y.toNat z.toNat 0)) G' ∧
        adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32))
      ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_returndatacopy_of hs rfl hb rfl hG⟩)
      (fun h => by
        have hc := cost_returndatacopy h hs
        rw [St.self hs rfl] at h
        obtain ⟨-, G', hd⟩ := ri_returndatacopy h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) hI, ⟨Mem.Reads.write hm.2.1 hm.1 _ _,
      Mem.Wf.write hm.2.1 _ _, Mem.size_write_W (n := x.toNat)
        (xs := d.returnData.sliceD y.toNat z.toNat 0) hm.2.2
        (by rw [List.length_sliceD]; exact hz)⟩, ho, run'⟩

/-- `EXTCODESIZE` of `V`, its value left unknown, charged the access cost of `V`'s address. -/
theorem es_extcodesize {V : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hIa : ∀ b A, I b → I (temporalAccountAccessBase b A))
    (run : RunE fs sevm d (.next (.reg .extcodesize) f) o) (hs : d.stack = V :: S)
    (hS : S.length < 1024) :
    Stopped W 2600 (adj d) o ∨ ∃ d' w, d'.stack = w :: S ∧
      adj d = adj d' + sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧
      (∀ a, a ∈ d.accessedAddresses → a ∈ d'.accessedAddresses) ∧
      SameStor sevm d d' ∧ RunE fs sevm d' f o := by
  have hle := SlhAcct.accessCost_le hfork V.toAdr d.accessedAddresses
  have h0 := codeReadSurcharge_zero hfork
  have hcost : temporalAccountAccessCost d V.toAdr =
      sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses := by
    unfold temporalAccountAccessCost GasSchedule.accessCost
    rw [hfork.rules_coldAccountAccess]
  rcases es_gen (c := sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses)
      (P := fun d' => ∃ w G', d' = St (temporalAccountAccessBase d V.toAdr) (w :: S) d.memory G' ∧
        adj d = adj d' + sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses)
      ho run (fun _ h => h)
      (fun G hG => by
        have e : d = d.setMach ⟨V :: S, d.memory, G + temporalAccountAccessCost d V.toAdr,
            d.stateGas⟩ := by
          rw [hcost, ← hG]
          exact St.self hs rfl
        rw [e]
        exact ⟨_, temporal_extcodesize_runCompiled hfork rfl hS⟩)
      (fun h => by
        rw [St.self hs rfl] at h
        have hc := cost_extcodesize_St rfl hfork h
        rw [← St.self hs rfl, h0, Nat.add_zero] at hc
        obtain ⟨G', hd⟩ := ri_extcodesize hfork h
        exact ⟨_, G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨w, G', rfl, hc⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, w, rfl, hc, hIs _ _ (sameC_St _ _ _ _) (hIa _ _ hI), hm,
      (temporalAccountAccessBase_output _ _).trans ho, fun a ha => ?_, ?_, run'⟩
    · show a ∈ (temporalAccountAccessBase d V.toAdr).accessedAddresses
      unfold temporalAccountAccessBase
      split
      · exact ha
      · exact (addAccessedAddress_accGrow d V.toAdr) a ha
    · refine ⟨fun k => ?_, fun k => ?_⟩
      · show _ = (temporalAccountAccessBase d V.toAdr).getStorVal _ _
        unfold Devm.getStorVal Devm.getAcct
        rw [temporalAccountAccessBase_state]
      · show _ = (temporalAccountAccessBase d V.toAdr).getOrigStorVal _ _ _
        unfold temporalAccountAccessBase
        split <;> rfl

end Steps

/-! ## Tactics -/

set_option hygiene false in
/-- One step that keeps memory, the token's steps and the environment reads a caller makes. -/
macro "cstepB" : tactic => `(tactic| first
  | cstep
  | cnext es_address hIs hI hm ho run hs (by croom)
  | cnext es_timestamp hIs hI hm ho run hs (by croom)
  | cnext es_returndatasize hIs hI hm ho run hs (by croom))

/-- Walk steps that keep memory. -/
macro "cwalkB" : tactic => `(tactic| repeat cstepB)

/-- Walk steps, memory stores included. -/
macro "cwalkBm" : tactic => `(tactic| repeat (first | cstepB | cstore))

set_option hygiene false in
/-- `GAS`, its word named `wg`. -/
macro "cgas" : tactic => `(tactic| (
  have h' := es_gas hIs hI hm ho run hs (by croom)
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, wg, hs, hc, hI, hm, ho, run⟩
  · cstop
  cfin))

end Blanc.Lift.BrainChain.SlhCallee
