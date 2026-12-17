import Blanc.Lift.BrainChain.SlhAcct.RevokeAll

/-!
# `revoke`, charged and under 12M

The walk of `revoke(bytes32 id, Auth a)` in the pattern of `revokeAll`: the dispatcher, the ABI
checks, `nonReentrant`, the grant's reads, `_rootPrecheck`, the arguments' hash, the root intent
and its hash, `_verify`, `ownerNonce++`, the grant's revoked flag, `Revoked` and `STOP`.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

/-- `revoke`'s selector, `0xdd262793`. -/
def revokeSel : B256 := Bytes.toB256 [0xdd, 0x26, 0x27, 0x93]

section Walk

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The dispatcher, for a call whose selector is `revoke`'s: it sets the free pointer to 0x80 and
jumps to 0x1ba. -/
theorem rv_dispatch (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = [])
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeSel) (h60 : 0x60 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ d', d'.stack = [revokeSel] ∧ adj d = adj d' + 559 ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img 0x40 (Bytes.toB256 [0x80]).toBytes) ∧
      RunXQ Q accountProg sevm d' t_01ba_c84 o := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  astore
  awalk
  abranch
  · adead
  awalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = revokeSel :=
    hsel
  rw [e] at hs
  clear e
  iterate 23 (awalk; first
    | (abranch <;> try exact absurd hw (by decide))
    | (abranchTo <;> try exact absurd hw (by decide)))
  rw [lit40] at hm
  exact ⟨d, hs, hg, hI, hm, run⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- `revoke` from 0x1ba to the return of `_hashIntent`: the ABI checks, `nonReentrant`, the
grant's key hash and revoked flag, `_rootPrecheck`, `abi.encode(id)` and its hash, the zeroed
`Intent`, the root intent's fields and its hash. The free pointer ends at 0x720. -/
theorem rv_head (hfork : CoveredFork sevm.benvStat.fork) (hI : VReady verifierAdr d)
    (hm : AMem W d.memory img) (hs : d.stack = [revokeSel])
    (hfp : ImgWord img 0x40 (Bytes.toB256 [0x80])) (hW : 32 * W < 2 ^ 64) (hroom : 0x720 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_01ba_c84 o) :
    ∃ (d' : Devm) (hh t0 s4 i a : B256) (img' : Bytes) (q : B256),
      d'.stack = [hh, t0, s4, i, a, revokeSel] ∧ adj d ≤ adj d' + 34686 ∧
      VReady verifierAdr d' ∧ AMem W d'.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = 0x720 ∧
      (authLen sevm a (Bytes.toB256 [128])).toNat = 48 ∧
      (authLen sevm a (Bytes.toB256 [160])).toNat = 16224 ∧
      RunXQ Q accountProg sevm d' t_037d_c84 o := by
  have hIs := inv_vready verifierAdr
  have hIl := vready_sload (sevm := sevm) verifierAdr
  have hIt := vready_sstore (sevm := sevm) verifierAdr
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  abz
  awalk
  abz
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => guard_gas hfork hIs hIl hIt hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalkS
  akeccak
  awalk
  asload
  awalk
  abz
  awalk
  asload
  awalk
  abz
  awalk
  obtain ⟨imgZ, hm, hZ⟩ := amem_name hm
  have hfpZ : ImgWord imgZ 0x40 (Bytes.toB256 [0x80]) := by rw [hZ]; aword; try exact hfp
  clear hZ
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rootPre_gas hfork hIs hIl hI hm hs hfpZ
      (by simp only [litToNat]; omega) hW (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, q1, hs, hc, hI, hm, hq1w, hq1, hkl, hsl⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq1
  awalk
  aread [ImgWord.read hq1w]
  awalkS
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q2, hs, hc, hI, hm, hq2, hq2_64⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq2
  awalk
  aread
  akeccak
  awalk
  aread
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ialloc_gas hIs hI hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q3, hs, hc, hI, hm, hq3, hq3_64⟩, run⟩ := h'
  xcall
  awalkS
  obtain ⟨imgA, hm, hA⟩ := amem_name hm
  have hq3w : ImgWord imgA 0x40 q3 := by rw [hA]; aword
  clear hA
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hq3w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img4, q4, hs, hc, hI, hm, hq4w, hq4, hsl4, hk4⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hsl4]
  akeccak
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ctx_gas hIs hI hm hs hq4w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img5, q5, hs, hc, hI, hm, hq5w, hq5, hcl5, hk5⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hcl5]
  akeccak
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hq5w]
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ialloc_gas hIs hI hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q6, hs, hc, hI, hm, hq6, hq6_64⟩, run⟩ := h'
  xcall
  awalkS
  obtain ⟨imgB, hm, hB⟩ := amem_name hm
  have hq6w : ImgWord imgB 0x40 q6 := by rw [hB]; aword
  clear hB
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => hashIntent_gas hIs hI hm hs hq6w (by omega) (by omega) (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hh, img7, q7, hs, hc, hI, hm, hq7w, hq7, hk7⟩, run⟩ := h'
  xcall
  simp only [litToNat, show ceilDiv 17 32 = 1 by decide, show ceilDiv 37 32 = 2 by decide,
    show ceilDiv 32 32 = 1 by decide, show ceilDiv 64 32 = 2 by decide] at hg
  exact ⟨d, hh, _, _, _, _, img7, q7, hs, by omega, hI, hm, hq7w, by omega, hkl, hsl, run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `revoke` from the return of `_hashIntent` to `STOP`: `_verify`, `ownerNonce++` (checked), the
packed store of slot 1, the grant's revoked flag, `Revoked` and the release of the guard. -/
theorem rv_tail {hh t0 s4 i a fp : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hI : VReady verifierAdr d) (hm : AMem W d.memory img)
    (hs : d.stack = [hh, t0, s4, i, a, revokeSel])
    (hfp : ImgWord img 0x40 fp) (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_037d_c84 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (verifyW + gasMax + 72204) ∧
      D.memory.size ≤ 32 * W := by
  have hIs := inv_vready verifierAdr
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => verify_gasQ hfork hpre hVnp hs hI.1 hI.2 hm hfp hroom hW hkl hsl run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, img8, hm⟩, run⟩ := h'
  xcall
  have hIs := inv_true
  have hI : True := trivial
  have hIl : ∀ b k, True → (fun _ => True) (afterSload sevm b k) := fun _ _ _ => trivial
  have hIt : ∀ b k v, True → (fun _ => True) (afterSstore sevm b k v) := fun _ _ _ _ => trivial
  have hIg : ∀ (b : Devm) g, True → (fun _ => True) (b.addLog g) := fun _ _ _ => trivial
  awalk
  asload
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => incr_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v1, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  asstore
  awalk
  asload
  awalk
  asstore
  awalk
  alog3
  awalk
  asstore
  have ho := an_stop run
  simp only [← Nat.add_assoc, litToNat, Nat.reduceAdd, Nat.reduceMul] at hg
  refine ⟨d, ho, ?_, hm.2.2⟩
  clear run hs
  generalize verifyW = V at hg ⊢
  generalize gasMax = G at hg ⊢
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `revoke` from the return of `_hashIntent` into `_verify`, up to its `STATICCALL`. -/
theorem rv_tail_pre {hh t0 s4 i a fp : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hI : VReady verifierAdr d) (hm : AMem W d.memory img)
    (hs : d.stack = [hh, t0, s4, i, a, revokeSel])
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hroom : fp.toNat + verifyMem ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_037d_c84 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ 32 * W ∧ oi.toNat + os.toNat ≤ 32 * W ∧ dV.memory.size ≤ 32 * W ∧
      adj d ≤ adj dV + (18 + verifyPreW) ∧ Q dV (.exec .staticcall) := by
  have hIs := inv_vready verifierAdr
  have hg : adj d = adj d + 0 := rfl
  awalk
  obtain ⟨d₁, o', hs₁, h8, hI₁, hm₁, run₁⟩ := an_callIn rfl run hs hIs hI hm
  clear run hs hI hm
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    verify_pre hfork hs₁ hI₁.1 hI₁.2 hm₁ hfp h60 hroom hW hkl hsl run₁
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  generalize verifyPreW = P at hcV ⊢
  omega

end Walk

/-- `revoke`'s own work outside `_verify` and the verifier: the dispatcher (559), the head up to
the intent's hash (34,686, with `nonReentrant`'s cold `SSTORE`, the grant's two reads and
`_rootPrecheck`) and the tail after `_verify` (72,204, with three `SSTORE`s and `Revoked`). -/
def rvW : Nat := 559 + 34686 + 72204

theorem rvW_eq : rvW = 107449 := rfl

/-- The memory `revoke` can end with: 573 words. The verifier call's windows end at 0x4784. -/
def rvMem : Nat := 32 * 573

/-- What `revoke` spends from the dispatcher to the verifier's `STATICCALL`. -/
def rvPreW : Nat := 559 + 34686 + 18 + verifyPreW

theorem rvPreW_eq : rvPreW = 40132 := rfl

section Whole

variable {d : Devm} {o : Outcome}

set_option maxHeartbeats 4000000 in
/-- `revoke`, from the dispatcher to `STOP`, over a run that keeps `Q`. -/
theorem revoke_gasQ (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeSel)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (rvW + verifyW + gasMax) ∧ D.memory.size ≤ rvMem := by
  have hW : 32 * 573 < 2 ^ 64 := by decide
  have hm : AMem 573 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    rv_dispatch (inv_vready verifierAdr) ⟨hr, hV⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, t0, s4, i, a, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, hkl, hsl, run⟩ :=
    rv_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨D, rfl, hcD, hsz⟩ :=
    rv_tail hfork hpre hVnp hI2 hm2 hs2 hq2w (by unfold verifyMem; omega) hW hkl hsl run
  refine ⟨D, rfl, ?_, hsz⟩
  unfold rvW
  generalize gasMax = G at hcD ⊢
  generalize verifyW = V at hcD ⊢
  omega

/-- `revoke_gasQ` over a plain `RunX`. -/
theorem revoke_gas (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeSel)
    (run : RunX accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (rvW + verifyW + gasMax) ∧ D.memory.size ≤ rvMem :=
  revoke_gasQ hfork hpre hVnp hs hr h0 hV hsel run.toQ

set_option maxHeartbeats 4000000 in
/-- **`revoke` up to the verifier call**, over a run that keeps `Q`. -/
theorem revoke_prefixQ (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = [])
    (hr : Ready d) (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeSel)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ rvMem ∧ oi.toNat + os.toNat ≤ rvMem ∧ dV.memory.size ≤ rvMem ∧
      adj d ≤ adj dV + rvPreW ∧ Q dV (.exec .staticcall) := by
  have hW : 32 * 573 < 2 ^ 64 := by decide
  have hm : AMem 573 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    rv_dispatch (inv_vready verifierAdr) ⟨hr, hV⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, t0, s4, i, a, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, hkl, hsl, run⟩ :=
    rv_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    rv_tail_pre hfork hI2 hm2 hs2 hq2w (by omega) (by unfold verifyMem; omega) hW hkl hsl run
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  unfold rvPreW
  generalize verifyPreW = P at hcV ⊢
  omega

end Whole

/-- **`revoke_prefix`.** Every successful execution of the account's bytes from pc 0 with
`revoke`'s selector, on a covered fork, from an empty frame where address 2 is warm and
undelegated and the verifier's bytes sit at `verifier`, passes the verifier call at a state of the
execution itself, having spent at most `rvPreW` = 40,132, with at most `rvMem` bytes of memory. -/
theorem revoke_prefix {sevm : Sevm} {d post : Devm} (hcode : sevm.code = SlhAcct.code)
    (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = []) (hr : Ready d)
    (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeSel)
    (exc : Exec 0 sevm d (.ok post)) : AtVerifier exc rvMem rvPreW := by
  have run : RunXQ (OnPath ⟨0, sevm, d, .ok post, exc⟩ post sevm) accountProg sevm d
      SlhAcctLift.t_0000_c0 (.halted post) :=
    runXQ_of_exec SlhAcctLift.cert_check hcode hfork.rules_stateGas_none exc
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    revoke_prefixQ hfork hs hr h0 hV hsel run
  obtain ⟨pc, e, hle, hat⟩ := hq
  exact ⟨pc, dV, e, gV, V, ii, is, oi, os, S', hle, hat, hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV⟩

/-- What a successful `revoke` uses: `revoke_gas`'s bound plus the price of its final memory. -/
def rvC : Nat := rvW + verifyW + gasMax + calculateMemoryGasCost rvMem

/-- What the frame needs before the verifier call besides `⌈64/63 × gasMax⌉`. -/
def rvP : Nat := rvPreW + 100 + calculateMemoryGasCost rvMem

/-- **Downward gas independence of `revoke` (stated, not proved).** As `RevokeAllGasDown`, for
`revoke`'s selector and profile. -/
def RevokeGasDown : Prop :=
  ∀ {sevm : Sevm} {d post : Devm} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeSel →
    -- the run's profile, as `revoke_gas` and `revoke_prefix` prove it
    d.gasLeft ≤ post.gasLeft + rvC →
    AtVerifier exc rvMem rvPreW →
    rvC ≤ g →
    rvP + (64 * gasMax + 62) / 63 ≤ g →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g

/-- The two terms for `revoke` at its canonical 16,612 bytes of calldata, all charged at the
nonzero price: 11,464,975 and 11,568,060. The second binds, 431,940 under 12M. -/
theorem rv_fit :
    21000 + 16 * 16612 + rvC = 11464975 ∧
      21000 + 16 * 16612 + rvP + (64 * gasMax + 62) / 63 = 11568060 := by
  constructor <;> decide

/-- **`revoke` fits 12M**, given `RevokeGasDown`, for calldata of at most 16,612 bytes (its
canonical encoding) and intrinsic gas at most 21,000 + 16 per calldata byte. -/
theorem revoke_fits (hGD : RevokeGasDown) {sevm : Sevm} {d post : Devm} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeSel)
    (hn : sevm.data.length ≤ 16612) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  obtain ⟨D, hD, hc, hmem⟩ := revoke_gas hfork hpre hVnp hs hr h0 hV hsel
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + rvC := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost rvMem := calculateMemoryGasCost_mono hmem
    unfold rvC
    omega
  have hP := revoke_prefix hcode hfork hs hr h0 hV hsel exc
  obtain ⟨h1, h2⟩ := rv_fit
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hused hP ?_ ?_
  · generalize rvC = C at h1 ⊢
    omega
  · generalize rvP = P at h2 ⊢
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    omega

end Blanc.Lift.BrainChain.SlhAcct
