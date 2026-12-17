import Blanc.Lift.BrainChain.SlhAcct.PostFit

/-!
# `revokeAll`, charged and under 12M

The walk of `revokeAll(Auth a)` through the account's certificate, in the pattern of the post:
the dispatcher, the ABI checks, `nonReentrant`, `_rootPrecheck`, the root intent and its hash,
`_verify`, the two checked increments, the packed store, `EpochAdvanced` and `STOP`.

* `revokeAll_gas`: every successful `revokeAll` lowers `adj` by at most `raW + verifyW + gasMax`
  and ends with at most `raMem` bytes of memory;
* `revokeAll_prefix`: at the verifier's `STATICCALL` the frame has lowered `adj` by at most
  `raPreW`, with at most `raMem` bytes of memory (`AtVerifier`);
* `revokeAll_fits`: given `RevokeAllGasDown` (stated, not proved, as `PostGasDown` is for the
  post), a `revokeAll` that succeeds at any gas runs the same way in the frame a 12,000,000 gas
  limit leaves.

`revokeAll` sends no message but the verifier call, so the 12M inequality has no reserve term:
`intrinsic + max(C, P + ⌈64/63 × gasMax⌉)`.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

/-- `revokeAll`'s selector, `0xc528b3c2`. -/
def revokeAllSel : B256 := Bytes.toB256 [0xc5, 0x28, 0xb3, 0xc2]

section Steps

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}
  {W : Nat} {I : Devm → Prop}

/-- `LOG3` over `y` bytes at `x`. -/
theorem as_log3 {x y t1 t2 t3 : B256} (run : RunXQ Q fs sevm d (.next (.reg (.log 3)) f) o)
    (hs : d.stack = x :: y :: t1 :: t2 :: t3 :: S) (hIs : Inv I)
    (hIg : ∀ b g, I b → I (b.addLog g)) (hI : I d) (hm : AMem W d.memory img)
    (hz : x.toNat + y.toNat ≤ 32 * W := by awtac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (375 + 8 * y.toNat + 375 * 3) ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := (cost_log (n := 3) h hs)
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_log3 h
  exact ⟨_, rfl, hc.1, hIs _ _ (same_St _ _ _ _) (hIg _ _ hI), ⟨Mem.Reads.extend hm.1 _ _,
    Mem.Wf.extend hm.2.1 _ _, memExtSize_W (i := x.toNat) (n := y.toNat) hm.2.2 hz⟩, run'⟩

/-- `STOP` halts at the state it stops in. -/
theorem an_stop (run : RunXQ Q fs sevm d (.last .stop) o) : o = .halted d := by
  cases run with
  | last h =>
    simp only [Linst.Run, Linst.run] at h
    cases h
    rfl

end Steps

set_option hygiene false in
macro "alog3" : tactic => `(tactic| (
  have h' := as_log3 run hs hIs hIg hI hm
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

section Helpers

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1cb6, the checked increment of a `uint64`: it reverts at 2^64 - 1. -/
theorem incr_gas {x t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = x :: t :: S) (run : RunXQ Q accountProg sevm d t_1cb6_c42 o) :
    ∃ D, o = .returned D ∧ ∃ v, D.stack = v :: S ∧ adj d = adj D + 70 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  aret
  exact ⟨D, rfl, _, hD, hg, hI, hm⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x1e41, `_rootPrecheck`: `_checkChain`, the suite (its string's hash and `SUITE_ID`), the
epoch, the expiry, the owner's nonce and `_checkProofShape` with the owner's key hash, for the
`Auth` at calldata `a`. The suite string takes 0x40 bytes at the free pointer `fp` and the key
0x60 more. -/
theorem rootPre_gas {a t fp : B256} (hfork : CoveredFork sevm.benvStat.fork) (hIs : Inv I)
    (hIl : ∀ b k, I b → I (afterSload sevm b k)) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = a :: t :: S) (hfp : ImgWord img 0x40 fp) (hroom : fp.toNat + 0xb0 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (h60 : 0x60 ≤ fp.toNat)
    (run : RunXQ Q accountProg sevm d t_1e41_c39 o) :
    ∃ D, o = .returned D ∧ ∃ img' q, D.stack = S ∧ adj d ≤ adj D + 3772 ∧ I D ∧
      AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = fp.toNat + 0xa0 ∧
      (authLen sevm a (Bytes.toB256 [128])).toNat = 48 ∧
      (authLen sevm a (Bytes.toB256 [160])).toNat = 16224 := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => chain_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hfp (by omega) hW h60 run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, q1, hs, hc, hI, hm, hq1w, hq1, hsl1, hk1⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hsl1]
  akeccak
  awalk
  abz
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  asload
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => key_gas hIs hI hm hs hq1w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img2, q2, hs, hc, hI, hm, hq2w, hq2, hk2, hkl, hsl⟩, run⟩ := h'
  xcall
  awalk
  aret
  simp only [litToNat, show ceilDiv 17 32 = 1 by decide] at hg
  refine ⟨D, rfl, img2, q2, hD, by omega, hI, hm, hq2w, by omega, hkl, hsl⟩

end Helpers

section Walk

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The dispatcher, for a call whose selector is `revokeAll`'s: it sets the free pointer to 0x80
and jumps to 0xc98. -/
theorem ra_dispatch (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = [])
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeAllSel) (h60 : 0x60 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ d', d'.stack = [revokeAllSel] ∧ adj d = adj d' + 471 ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img 0x40 (Bytes.toB256 [0x80]).toBytes) ∧
      RunXQ Q accountProg sevm d' t_0c98_c80 o := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  astore
  awalk
  abranch
  · adead
  awalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = revokeAllSel :=
    hsel
  rw [e] at hs
  clear e
  iterate 19 (awalk; first
    | (abranch <;> try exact absurd hw (by decide))
    | (abranchTo <;> try exact absurd hw (by decide)))
  rw [lit40] at hm
  exact ⟨d, hs, hg, hI, hm, run⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- `revokeAll` from 0xc98 to the return of `_hashIntent`: the ABI checks, `nonReentrant`,
`_rootPrecheck`, the zeroed `Intent`, the root intent's fields and its hash. The free pointer
ends at 0x6e0. -/
theorem ra_head (hfork : CoveredFork sevm.benvStat.fork) (hI : VReady verifierAdr d)
    (hm : AMem W d.memory img) (hs : d.stack = [revokeAllSel])
    (hfp : ImgWord img 0x40 (Bytes.toB256 [0x80])) (hW : 32 * W < 2 ^ 64) (hroom : 0x6e0 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0c98_c80 o) :
    ∃ (d' : Devm) (hh t0 a : B256) (img' : Bytes) (q : B256),
      d'.stack = [hh, t0, a, revokeAllSel] ∧ adj d ≤ adj d' + 30194 ∧ VReady verifierAdr d' ∧
      AMem W d'.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = 0x6e0 ∧
      (authLen sevm a (Bytes.toB256 [128])).toNat = 48 ∧
      (authLen sevm a (Bytes.toB256 [160])).toNat = 16224 ∧
      RunXQ Q accountProg sevm d' t_0e2f_c80 o := by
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
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rootPre_gas hfork hIs hIl hI hm hs hfp
      (by simp only [litToNat]; omega) hW (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, q1, hs, hc, hI, hm, hq1w, hq1, hkl, hsl⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq1
  awalk
  aread [ImgWord.read hq1w]
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ialloc_gas hIs hI hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q2, hs, hc, hI, hm, hq2, hq2_64⟩, run⟩ := h'
  xcall
  awalkS
  obtain ⟨imgA, hm, hA⟩ := amem_name hm
  have hq2w : ImgWord imgA 0x40 q2 := by rw [hA]; aword
  clear hA
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hq2w (by omega) hW (by omega) run)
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
  simp only [litToNat, show ceilDiv 17 32 = 1 by decide, show ceilDiv 37 32 = 2 by decide] at hg
  exact ⟨d, hh, _, _, img7, q7, hs, by omega, hI, hm, hq7w, by omega, hkl, hsl, run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `revokeAll` from the return of `_hashIntent` to `STOP`: `_verify`, `ownerNonce++`,
`++authorizationEpoch` (both checked), the packed store of slot 1, `EpochAdvanced` and the
release of the guard. -/
theorem ra_tail {hh t0 a fp : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hI : VReady verifierAdr d) (hm : AMem W d.memory img) (hs : d.stack = [hh, t0, a, revokeAllSel])
    (hfp : ImgWord img 0x40 fp) (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_0e2f_c80 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (verifyW + gasMax + 48128) ∧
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
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => incr_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v2, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  asstore
  awalk
  alog3
  awalk
  asstore
  have ho := an_stop run
  simp only [litToNat] at hg
  exact ⟨d, ho, by omega, hm.2.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `revokeAll` from the return of `_hashIntent` into `_verify`, up to its `STATICCALL`. -/
theorem ra_tail_pre {hh t0 a fp : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hI : VReady verifierAdr d) (hm : AMem W d.memory img) (hs : d.stack = [hh, t0, a, revokeAllSel])
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hroom : fp.toNat + verifyMem ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_0e2f_c80 o) :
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

/-- `revokeAll`'s own work outside `_verify` and the verifier: the dispatcher (471), the head up to
the intent's hash (30,194, with `nonReentrant`'s cold `SSTORE` and `_rootPrecheck`) and the tail
after `_verify` (48,128, with two `SSTORE`s and `EpochAdvanced`). -/
def raW : Nat := 471 + 30194 + 48128

theorem raW_eq : raW = 78793 := rfl

/-- The memory `revokeAll` can end with: 571 words. The verifier call's windows end at 0x4744. -/
def raMem : Nat := 32 * 571

/-- What `revokeAll` spends from the dispatcher to the verifier's `STATICCALL`. -/
def raPreW : Nat := 471 + 30194 + 18 + verifyPreW

theorem raPreW_eq : raPreW = 35552 := rfl

section Whole

variable {d : Devm} {o : Outcome}

set_option maxHeartbeats 4000000 in
/-- `revokeAll`, from the dispatcher to `STOP`, over a run that keeps `Q`: a successful
`revokeAll` lowers `adj` by at most its own work, `_verify`'s charges and the verifier's `gasMax`,
and ends with at most `raMem` bytes of memory. -/
theorem revokeAll_gasQ (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeAllSel)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (raW + verifyW + gasMax) ∧ D.memory.size ≤ raMem := by
  have hW : 32 * 571 < 2 ^ 64 := by decide
  have hm : AMem 571 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    ra_dispatch (inv_vready verifierAdr) ⟨hr, hV⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, t0, a, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, hkl, hsl, run⟩ :=
    ra_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨D, rfl, hcD, hsz⟩ :=
    ra_tail hfork hpre hVnp hI2 hm2 hs2 hq2w (by unfold verifyMem; omega) hW hkl hsl run
  refine ⟨D, rfl, ?_, hsz⟩
  unfold raW
  generalize gasMax = G at hcD ⊢
  generalize verifyW = V at hcD ⊢
  omega

/-- `revokeAll_gasQ` over a plain `RunX`. -/
theorem revokeAll_gas (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeAllSel)
    (run : RunX accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (raW + verifyW + gasMax) ∧ D.memory.size ≤ raMem :=
  revokeAll_gasQ hfork hpre hVnp hs hr h0 hV hsel run.toQ

set_option maxHeartbeats 4000000 in
/-- **`revokeAll` up to the verifier call**, over a run that keeps `Q`. -/
theorem revokeAll_prefixQ (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = [])
    (hr : Ready d) (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeAllSel)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ raMem ∧ oi.toNat + os.toNat ≤ raMem ∧ dV.memory.size ≤ raMem ∧
      adj d ≤ adj dV + raPreW ∧ Q dV (.exec .staticcall) := by
  have hW : 32 * 571 < 2 ^ 64 := by decide
  have hm : AMem 571 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    ra_dispatch (inv_vready verifierAdr) ⟨hr, hV⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, t0, a, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, hkl, hsl, run⟩ :=
    ra_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    ra_tail_pre hfork hI2 hm2 hs2 hq2w (by omega) (by unfold verifyMem; omega) hW hkl hsl run
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  unfold raPreW
  generalize verifyPreW = P at hcV ⊢
  omega

end Whole

/-- The state of an execution at the verifier call: a sub-derivation of `exc` at a pc holding
`STATICCALL`, whose stack calls the verifier (warm, with its bytes in place, address 2 warm and
undelegated) with both windows and the memory inside `M` bytes, after the frame lowered `adj` by
at most `P`. `PostAtVerifier exc L` is `AtVerifier exc (32 × (565 + ⌈L / 32⌉)) (postPreW L)`. -/
def AtVerifier {sevm : Sevm} {d post : Devm} (exc : Exec 0 sevm d (.ok post)) (M P : Nat) : Prop :=
  ∃ (pc : Nat) (V : Devm) (e : Exec pc sevm V (.ok post)) (gV A ii is oi os : B256) (S : List B256),
    Exec.Deriv.le ⟨pc, sevm, V, .ok post, e⟩ ⟨0, sevm, d, .ok post, exc⟩ ∧
    Ninst.At sevm.code pc (.exec .staticcall) ∧
    V.stack = gV :: A :: ii :: is :: oi :: os :: S ∧ A.toAdr = verifierAdr ∧
    verifierAdr ∈ V.accessedAddresses ∧ VReady verifierAdr V ∧
    ii.toNat + is.toNat ≤ M ∧ oi.toNat + os.toNat ≤ M ∧ V.memory.size ≤ M ∧ adj d ≤ adj V + P

/-- **`revokeAll_prefix`.** Every successful execution of the account's bytes from pc 0 with
`revokeAll`'s selector, on a covered fork, from an empty frame where address 2 is warm and
undelegated and the verifier's bytes sit at `verifier`, passes the verifier call at a state of the
execution itself, having spent at most `raPreW` = 35,552, with at most `raMem` bytes of memory. -/
theorem revokeAll_prefix {sevm : Sevm} {d post : Devm} (hcode : sevm.code = SlhAcct.code)
    (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = []) (hr : Ready d)
    (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeAllSel)
    (exc : Exec 0 sevm d (.ok post)) : AtVerifier exc raMem raPreW := by
  have run : RunXQ (OnPath ⟨0, sevm, d, .ok post, exc⟩ post sevm) accountProg sevm d
      SlhAcctLift.t_0000_c0 (.halted post) :=
    runXQ_of_exec SlhAcctLift.cert_check hcode hfork.rules_stateGas_none exc
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    revokeAll_prefixQ hfork hs hr h0 hV hsel run
  obtain ⟨pc, e, hle, hat⟩ := hq
  exact ⟨pc, dV, e, gV, V, ii, is, oi, os, S', hle, hat, hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV⟩

/-- What a successful `revokeAll` uses: `revokeAll_gas`'s bound plus the price of its final
memory. -/
def raC : Nat := raW + verifyW + gasMax + calculateMemoryGasCost raMem

/-- What the frame needs before the verifier call besides `⌈64/63 × gasMax⌉`: `raPreW`, the
call's warm access (100) and the price of the memory window. -/
def raP : Nat := raPreW + 100 + calculateMemoryGasCost raMem

/-- **Downward gas independence of `revokeAll` (stated, not proved).** A `revokeAll` that
succeeds with the frame's gas `d.gasLeft`, and whose run has the profile the walks prove, succeeds
the same way with any gas `g` that covers `raC` and `raP + ⌈64/63 × gasMax⌉`. `revokeAll` sends no
message but the verifier call, so no callee hypothesis is needed. -/
def RevokeAllGasDown : Prop :=
  ∀ {sevm : Sevm} {d post : Devm} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = revokeAllSel →
    -- the run's profile, as `revokeAll_gas` and `revokeAll_prefix` prove it
    d.gasLeft ≤ post.gasLeft + raC →
    AtVerifier exc raMem raPreW →
    raC ≤ g →
    raP + (64 * gasMax + 62) / 63 ≤ g →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g

/-- The two terms for `revokeAll` at its canonical 16,580 bytes of calldata, all charged at the
nonzero price: `intrinsic + C` = 11,435,796 and `intrinsic + P + ⌈64/63 × gasMax⌉` = 11,562,957.
The second binds, 407,329 under 12M. -/
theorem ra_fit :
    21000 + 16 * 16580 + raC = 11435796 ∧
      21000 + 16 * 16580 + raP + (64 * gasMax + 62) / 63 = 11562957 := by
  constructor <;> decide

/-- **`revokeAll` fits 12M**, given `RevokeAllGasDown`. A `revokeAll` that succeeds at any gas,
with calldata of at most 16,580 bytes (its canonical encoding) and intrinsic gas `I` at most
21,000 + 16 per calldata byte, runs the same way in the frame a 12,000,000 gas limit leaves:
`12,000,000 - I`. -/
theorem revokeAll_fits (hGD : RevokeAllGasDown) {sevm : Sevm} {d post : Devm} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeAllSel)
    (hn : sevm.data.length ≤ 16580) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  obtain ⟨D, hD, hc, hmem⟩ := revokeAll_gas hfork hpre hVnp hs hr h0 hV hsel
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + raC := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost raMem := calculateMemoryGasCost_mono hmem
    unfold raC
    omega
  have hP := revokeAll_prefix hcode hfork hs hr h0 hV hsel exc
  obtain ⟨h1, h2⟩ := ra_fit
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hused hP ?_ ?_
  · generalize raC = C at h1 ⊢
    omega
  · generalize raP = P at h2 ⊢
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    omega

end Blanc.Lift.BrainChain.SlhAcct
