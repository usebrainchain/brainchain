import Blanc.Lift.BrainChain.SlhAcct.Revoke

/-!
# `authorize`, charged and under 12M

The walk of `authorize(Grant g, Auth a)` in the pattern of `revokeAll`: the dispatcher, the ABI
checks, `nonReentrant`, the grant's checks (its suite, then the `||` chain of `BadGrant`, where a
set flag skips every later check and reverts), `_rootPrecheck`, `abi.encode(grant)` and its hash,
the root intent and its hash, the grant's absence, `_verify`, `ownerNonce++`, the `Delegation`'s
stores, `Authorized` and `RETURN`.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

/-- `authorize`'s selector, `0x2b8559a1`. -/
def authorizeSel : B256 := Bytes.toB256 [0x2b, 0x85, 0x59, 0xa1]

theorem ne_of_eqCheck {v : B256} (h : B256.eqCheck v 0 = 0) : v ≠ 0 := by
  intro h0
  subst h0
  exact absurd h (by decide)

set_option hygiene false in
/-- A path on which a `BadGrant` flag is already set: every later check is skipped, and the
flag's test reverts. -/
macro "askip" : tactic => `(tactic| (
  repeat (awalk; abranch; on_goal 2 => exact (hw ‹_›).elim)
  awalk
  abranch
  on_goal 2 => adead
  exact absurd hw (ne_of_eqCheck ‹_›)))

section Helpers

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1c36, the ABI check of the grant's word at 0x44, `perPostCap` (a `uint128`). -/
theorem gpc_gas {t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (run : RunXQ Q accountProg sevm d t_1c36_c56 o) :
    ∃ D, o = .returned D ∧ ∃ v, D.stack = v :: S ∧ adj d = adj D + 58 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  aret
  exact ⟨D, rfl, _, hD, hg, hI, hm⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1c4c, the ABI check of the grant's word at 0x64, `totalCap` (a `uint128`). -/
theorem gtc_gas {t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (run : RunXQ Q accountProg sevm d t_1c4c_c57 o) :
    ∃ D, o = .returned D ∧ ∃ v, D.stack = v :: S ∧ adj d = adj D + 58 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  aret
  exact ⟨D, rfl, _, hD, hg, hI, hm⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1c76, the ABI check of the grant's word at 0xa4, `validUntil` (a `uint64`). -/
theorem gvu_gas {t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (run : RunXQ Q accountProg sevm d t_1c76_c58 o) :
    ∃ D, o = .returned D ∧ ∃ v, D.stack = v :: S ∧ adj d = adj D + 58 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  aret
  exact ⟨D, rfl, _, hD, hg, hI, hm⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1c8c, the ABI check of the grant's word at 0x84, `validAfter` (a `uint64`). -/
theorem gva_gas {t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (run : RunXQ Q accountProg sevm d t_1c8c_c59 o) :
    ∃ D, o = .returned D ∧ ∃ v, D.stack = v :: S ∧ adj d = adj D + 58 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  aret
  exact ⟨D, rfl, _, hD, hg, hI, hm⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1c20, the ABI check of the grant's word at 0x84, `validAfter` (a `uint64`), as the grant's encoding reads it. -/
theorem gva2_gas {t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (run : RunXQ Q accountProg sevm d t_1c20_c37 o) :
    ∃ D, o = .returned D ∧ ∃ v, D.stack = v :: S ∧ adj d = adj D + 58 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  aret
  exact ⟨D, rfl, _, hD, hg, hI, hm⟩

end Helpers

section Walk

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The dispatcher, for a call whose selector is `authorize`'s: it sets the free pointer to 0x80
and jumps to 0x1528. -/
theorem au_dispatch (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = [])
    (hsel : Sevm.dataWord sevm 0 >>> 224 = authorizeSel) (h60 : 0x60 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ d', d'.stack = [authorizeSel] ∧ adj d = adj d' + 119 ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img 0x40 (Bytes.toB256 [0x80]).toBytes) ∧
      RunXQ Q accountProg sevm d' t_1528_c64 o := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  astore
  awalk
  abranch
  · adead
  awalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = authorizeSel :=
    hsel
  rw [e] at hs
  clear e
  iterate 3 (awalk; first
    | (abranch <;> try exact absurd hw (by decide))
    | (abranchTo <;> try exact absurd hw (by decide)))
  rw [lit40] at hm
  exact ⟨d, hs, hg, hI, hm, run⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- `authorize` from 0x1528 to the return of `_hashIntent`: the ABI checks, `nonReentrant`, the
grant's checks, `_rootPrecheck`, `abi.encode(grant)` and its hash, the zeroed `Intent`, the root
intent's fields and its hash. The free pointer ends at 0x800. -/
theorem au_head (hfork : CoveredFork sevm.benvStat.fork) (hI : VReady verifierAdr d)
    (hm : AMem W d.memory img) (hs : d.stack = [authorizeSel])
    (hfp : ImgWord img 0x40 (Bytes.toB256 [0x80])) (hW : 32 * W < 2 ^ 64) (hroom : 0x800 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_1528_c64 o) :
    ∃ (d' : Devm) (hh kh a gs : B256) (img' : Bytes) (q : B256),
      d'.stack = [hh, kh, a, gs, authorizeSel] ∧ adj d ≤ adj d' + 31710 ∧
      VReady verifierAdr d' ∧ AMem W d'.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = 0x800 ∧
      (authLen sevm a (Bytes.toB256 [128])).toNat = 48 ∧
      (authLen sevm a (Bytes.toB256 [160])).toNat = 16224 ∧
      RunXQ Q accountProg sevm d' t_176d_c23 o := by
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
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => guard_gas hfork hIs hIl hIt hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hfp (by simp only [litToNat]; omega) hW
      (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, q1, hs, hc, hI, hm, hq1w, hq1, hsl1, hk1⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq1 hsl1 hk1
  awalk
  aread [ImgWord.read hsl1]
  akeccak
  awalk
  abz
  awalk
  abranch
  · askip
  awalk
  ajump
  -- c19: `grant.keyHash == ownerKeyHash`, then `perPostCap == 0`
  awalk
  abranch
  · askip
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gpc_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  ajump
  -- c20: `totalCap < perPostCap`
  awalk
  abranch
  · askip
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gtc_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gpc_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  ajump
  -- c21: `validUntil <= validAfter`
  awalk
  abranch
  · askip
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gvu_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gva_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  ajump
  -- c22: `validUntil < block.timestamp`
  awalk
  abranch
  · askip
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gvu_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  ajump
  -- c23: `BadGrant` unless every flag is clear
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rootPre_gas hfork hIs hIl hI hm hs hq1w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img2, q2, hs, hc, hI, hm, hq2w, hq2, hkl, hsl⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hq2w]
  awalkS
  abz
  awalkS
  abz
  awalkS
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gva2_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalkS
  abz
  awalkS
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q3, hs, hc, hI, hm, hq3, hq3_64⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq3
  awalk
  aread
  akeccak
  awalk
  aread
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ialloc_gas hIs hI hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q4, hs, hc, hI, hm, hq4, hq4_64⟩, run⟩ := h'
  xcall
  awalkS
  obtain ⟨imgA, hm, hA⟩ := amem_name hm
  have hq4w : ImgWord imgA 0x40 q4 := by rw [hA]; aword
  clear hA
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hq4w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img4, q5, hs, hc, hI, hm, hq5w, hq5, hsl5, hk5⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hsl5]
  akeccak
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ctx_gas hIs hI hm hs hq5w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img5, q6, hs, hc, hI, hm, hq6w, hq6, hcl6, hk6⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hcl6]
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
  aread [ImgWord.read hq6w]
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ialloc_gas hIs hI hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q7, hs, hc, hI, hm, hq7, hq7_64⟩, run⟩ := h'
  xcall
  awalkS
  obtain ⟨imgB, hm, hB⟩ := amem_name hm
  have hq7w : ImgWord imgB 0x40 q7 := by rw [hB]; aword
  clear hB
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => hashIntent_gas hIs hI hm hs hq7w (by omega) (by omega) (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hh, img8, q8, hs, hc, hI, hm, hq8w, hq8, hk8⟩, run⟩ := h'
  xcall
  simp only [litToNat, show ceilDiv 17 32 = 1 by decide, show ceilDiv 37 32 = 2 by decide,
    show ceilDiv 192 32 = 6 by decide] at hg
  exact ⟨d, hh, _, _, _, img8, q8, hs, by omega, hI, hm, hq8w, by omega, hkl, hsl, run⟩

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
/-- `authorize` from the return of `_hashIntent` to `RETURN`: the grant's absence, `_verify`,
`ownerNonce++`, the `Delegation`'s stores, `Authorized` and the release of the guard. -/
theorem au_tail {hh kh a gs fp : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hI : VReady verifierAdr d) (hm : AMem W d.memory img)
    (hs : d.stack = [hh, kh, a, gs, authorizeSel])
    (hfp : ImgWord img 0x40 fp) (hfp0 : fp.toNat = 0x800) (hroom : 0x4864 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_176d_c23 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (verifyW + gasMax + 266921) ∧
      D.memory.size ≤ 32 * W := by
  have hIs := inv_vready verifierAdr
  have hIl := vready_sload (sevm := sevm) verifierAdr
  have hg : adj d = adj d + 0 := rfl
  awalkS
  akeccak
  awalk
  asload
  awalk
  abz
  awalk
  obtain ⟨imgZ, hm, hZ⟩ := amem_name hm
  have hfpZ : ImgWord imgZ 0x40 fp := by rw [hZ]; aword; try exact hfp
  clear hZ
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => verify_gasK (K := []) hfork hpre hVnp hs hI.1 hI.2 (fun _ h => by cases h)
      (fun _ h => by cases h) hm hfpZ (by omega) (by unfold verifyMem; omega) hW hkl hsl run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, ⟨img9, q9, hm, hq9w, hq9a, hq9b, -⟩, -⟩, run⟩ := h'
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
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gpc_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gtc_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gva_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gvu_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hq9w]
  abz
  repeat (first | astep0 | astore | akeccak | asload | asstore)
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gpc_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gtc_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gva_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => gvu_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  aread
  repeat (first | astep0 | astore)
  alog3
  awalk
  asstore
  awalk
  aread
  repeat astore
  obtain ⟨D, rfl, hD, hsz⟩ := an_return run hs hm (by rtac)
  simp only [← Nat.add_assoc, litToNat, show ceilDiv 64 32 = 2 by decide, Nat.reduceAdd,
    Nat.reduceMul] at hg
  refine ⟨D, rfl, ?_, hsz⟩
  clear hs
  generalize verifyW = V at hg ⊢
  generalize gasMax = G at hg ⊢
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `authorize` from the return of `_hashIntent` into `_verify`, up to its `STATICCALL`: the
grant's absence first. -/
theorem au_tail_pre {hh kh a gs fp : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hI : VReady verifierAdr d) (hm : AMem W d.memory img)
    (hs : d.stack = [hh, kh, a, gs, authorizeSel])
    (hfp : ImgWord img 0x40 fp) (hfp0 : fp.toNat = 0x800) (hroom : 0x4864 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_176d_c23 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ 32 * W ∧ oi.toNat + os.toNat ≤ 32 * W ∧ dV.memory.size ≤ 32 * W ∧
      adj d ≤ adj dV + (2207 + verifyPreW) ∧ Q dV (.exec .staticcall) := by
  have hIs := inv_vready verifierAdr
  have hIl := vready_sload (sevm := sevm) verifierAdr
  have hg : adj d = adj d + 0 := rfl
  awalkS
  akeccak
  awalk
  asload
  awalk
  abz
  awalk
  obtain ⟨imgZ, hm, hZ⟩ := amem_name hm
  have hfpZ : ImgWord imgZ 0x40 fp := by rw [hZ]; aword; try exact hfp
  clear hZ
  obtain ⟨d₁, o', hs₁, h8, hI₁, hm₁, run₁⟩ := an_callIn rfl run hs hIs hI hm
  clear run hs hI hm
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    verify_pre hfork hs₁ hI₁.1 hI₁.2 hm₁ hfpZ (by omega) (by unfold verifyMem; omega) hW hkl hsl run₁
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  simp only [litToNat, show ceilDiv 64 32 = 2 by decide, Nat.reduceAdd,
    Nat.reduceMul] at hg
  generalize verifyPreW = P at hcV ⊢
  omega

end Walk

/-- `authorize`'s own work outside `_verify` and the verifier: the dispatcher (119), the head up
to the intent's hash (31,710, with `nonReentrant`'s cold `SSTORE`, the grant's checks and
`_rootPrecheck`) and the tail after `_verify` (266,921, with the grant's absence, `ownerNonce++`,
the `Delegation`'s stores, `Authorized` and the guard's release). -/
def auW : Nat := 119 + 31710 + 266921

theorem auW_eq : auW = 298750 := rfl

/-- The memory `authorize` can end with: 580 words. The verifier call's windows end at 0x4864. -/
def auMem : Nat := 32 * 580

/-- What `authorize` spends from the dispatcher to the verifier's `STATICCALL`. -/
def auPreW : Nat := 119 + 31710 + 2207 + verifyPreW

theorem auPreW_eq : auPreW = 38905 := rfl

section Whole

variable {d : Devm} {o : Outcome}

set_option maxHeartbeats 4000000 in
/-- `authorize`, from the dispatcher to `RETURN`, over a run that keeps `Q`. -/
theorem authorize_gasQ (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = authorizeSel)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (auW + verifyW + gasMax) ∧ D.memory.size ≤ auMem := by
  have hW : 32 * 580 < 2 ^ 64 := by decide
  have hm : AMem 580 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    au_dispatch (inv_vready verifierAdr) ⟨hr, hV⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, kh, a, gs, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, hkl, hsl, run⟩ :=
    au_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨D, rfl, hcD, hsz⟩ :=
    au_tail hfork hpre hVnp hI2 hm2 hs2 hq2w hq2 (by decide) hW hkl hsl run
  refine ⟨D, rfl, ?_, hsz⟩
  unfold auW
  generalize gasMax = G at hcD ⊢
  generalize verifyW = V at hcD ⊢
  omega

/-- `authorize_gasQ` over a plain `RunX`. -/
theorem authorize_gas (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = authorizeSel)
    (run : RunX accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (auW + verifyW + gasMax) ∧ D.memory.size ≤ auMem :=
  authorize_gasQ hfork hpre hVnp hs hr h0 hV hsel run.toQ

set_option maxHeartbeats 4000000 in
/-- **`authorize` up to the verifier call**, over a run that keeps `Q`. -/
theorem authorize_prefixQ (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = [])
    (hr : Ready d) (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = authorizeSel)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ auMem ∧ oi.toNat + os.toNat ≤ auMem ∧ dV.memory.size ≤ auMem ∧
      adj d ≤ adj dV + auPreW ∧ Q dV (.exec .staticcall) := by
  have hW : 32 * 580 < 2 ^ 64 := by decide
  have hm : AMem 580 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    au_dispatch (inv_vready verifierAdr) ⟨hr, hV⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, kh, a, gs, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, hkl, hsl, run⟩ :=
    au_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    au_tail_pre hfork hI2 hm2 hs2 hq2w hq2 (by decide) hW hkl hsl run
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  unfold auPreW
  generalize verifyPreW = P at hcV ⊢
  omega

end Whole

/-- **`authorize_prefix`.** Every successful execution of the account's bytes from pc 0 with
`authorize`'s selector, on a covered fork, from an empty frame where address 2 is warm and
undelegated and the verifier's bytes sit at `verifier`, passes the verifier call at a state of the
execution itself, having spent at most `auPreW` = 38,905, with at most `auMem` bytes of memory. -/
theorem authorize_prefix {sevm : Sevm} {d post : Devm} (hcode : sevm.code = SlhAcct.code)
    (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = []) (hr : Ready d)
    (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = authorizeSel)
    (exc : Exec 0 sevm d (.ok post)) : AtVerifier exc auMem auPreW := by
  have run : RunXQ (OnPath ⟨0, sevm, d, .ok post, exc⟩ post sevm) accountProg sevm d
      SlhAcctLift.t_0000_c0 (.halted post) :=
    runXQ_of_exec SlhAcctLift.cert_check hcode hfork.rules_stateGas_none exc
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    authorize_prefixQ hfork hs hr h0 hV hsel run
  obtain ⟨pc, e, hle, hat⟩ := hq
  exact ⟨pc, dV, e, gV, V, ii, is, oi, os, S', hle, hat, hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV⟩

/-- What a successful `authorize` uses: `authorize_gas`'s bound plus the price of its final
memory. -/
def auC : Nat := auW + verifyW + gasMax + calculateMemoryGasCost auMem

/-- What the frame needs before the verifier call besides `⌈64/63 × gasMax⌉`. -/
def auP : Nat := auPreW + 100 + calculateMemoryGasCost auMem

/-- **Downward gas independence of `authorize` (stated, not proved).** As `RevokeAllGasDown`, for
`authorize`'s selector and profile. -/
def AuthorizeGasDown : Prop :=
  ∀ {sevm : Sevm} {d post : Devm} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = authorizeSel →
    -- the run's profile, as `authorize_gas` and `authorize_prefix` prove it
    d.gasLeft ≤ post.gasLeft + auC →
    AtVerifier exc auMem auPreW →
    auC ≤ g →
    auP + (64 * gasMax + 62) / 63 ≤ g →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g

/-- The two terms for `authorize` at its canonical 16,772 bytes of calldata, all charged at the
nonzero price: 11,658,873 and 11,569,430. The first binds, 341,127 under 12M. -/
theorem au_fit :
    21000 + 16 * 16772 + auC = 11658873 ∧
      21000 + 16 * 16772 + auP + (64 * gasMax + 62) / 63 = 11569430 := by
  constructor <;> decide

/-- **`authorize` fits 12M**, given `AuthorizeGasDown`, for calldata of at most 16,772 bytes (its
canonical encoding) and intrinsic gas at most 21,000 + 16 per calldata byte. -/
theorem authorize_fits (hGD : AuthorizeGasDown) {sevm : Sevm} {d post : Devm} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = authorizeSel)
    (hn : sevm.data.length ≤ 16772) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  obtain ⟨D, hD, hc, hmem⟩ := authorize_gas hfork hpre hVnp hs hr h0 hV hsel
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + auC := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost auMem := calculateMemoryGasCost_mono hmem
    unfold auC
    omega
  have hP := authorize_prefix hcode hfork hs hr h0 hV hsel exc
  obtain ⟨h1, h2⟩ := au_fit
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hused hP ?_ ?_
  · generalize auC = C at h1 ⊢
    omega
  · generalize auP = P at h2 ⊢
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    omega

end Blanc.Lift.BrainChain.SlhAcct
