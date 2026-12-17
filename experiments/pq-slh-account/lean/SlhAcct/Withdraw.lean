import Blanc.Lift.BrainChain.SlhAcct.Authorize

/-!
# `withdraw`, charged and under 12M

The walk of `withdraw(to, amount, Auth a)` in the pattern of the post: the dispatcher, the ABI
checks, `nonReentrant`, the recipient and amount checks, `_rootPrecheck`, the `transfer` call's
encoding and its argument hash, the root intent and its hash, `_verify`, `ownerNonce++`, the token's
`balanceOf`, the `transfer` through `functionCall`, the answer's check, `_checkOutflow`, `Withdrawn`
and `STOP`. The `transfer` data is built before `_verify` and read after it, so the walk carries its
length word and selector across every write above them.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

/-- `withdraw`'s selector, `0x81fd5e51`. -/
def withdrawSel : B256 := Bytes.toB256 [0x81, 0xfd, 0x5e, 0x51]

/-- The token's `transfer(address,uint256)`. -/
def transferSel : Bytes := [0xa9, 0x05, 0x9c, 0xbb]

/-- **What `withdraw` assumes of the token.** The world's code at `tokenAdr` is `Ct` (in `K`, not a
delegation), and each message `withdraw` sends it, by its selector, spends at most its budget and
returns at most 1,024 bytes: `balanceOf` (static) `Bbal`, `transfer` `Btr`, each a function of the
input size. -/
structure WCallees (K : List (Adr × ByteArray)) (Ct : ByteArray) (Bbal Btr : Nat → Nat) : Prop where
  nonempty : NonEmptyK K
  token : (tokenAdr, Ct) ∈ K
  tokenNd : getDelegatedCodeAddress Ct = none
  balGas : CalleeGasK K tokenAdr Ct true (SelIs balanceOfSel) Bbal
  balOut : CalleeOutK K tokenAdr Ct true (SelIs balanceOfSel) 1024
  trGas : CalleeGasK K tokenAdr Ct false (SelIs transferSel) Btr
  trOut : CalleeOutK K tokenAdr Ct false (SelIs transferSel) 1024

section Out

variable {d : Devm} {o : Outcome} {img : Bytes} {W : Nat}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x20b3, the outflow check, as `outflow_gas` but under `WCallees`. -/
theorem wd_outflow {x y t fp : B256} {S : List B256} {K : List (Adr × ByteArray)} {Ct : ByteArray}
    {Bbal Btr : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : WCallees K Ct Bbal Btr)
    (hK : CodesAt K d.state) (hm : AMem W d.memory img) (hs : d.stack = x :: y :: t :: S)
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 64 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_20b3_c53 o) :
    ∃ D, o = .returned D ∧ ∃ (q : B256) (img' : Bytes), D.stack = S ∧
      adj d ≤ adj D + (3400 + Bbal 36) ∧ AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧
      fp.toNat ≤ q.toNat ∧ q.toNat ≤ fp.toNat + 32 ∧ Keep 0x60 fp.toNat img img' ∧
      CodesAt K D.state := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hg : adj d = adj d + 0 := rfl
  awalk
  aread [ImgWord.read hfp]
  awalkS
  obtain ⟨imgP, hm, hP⟩ := amem_name hm
  have hfpP : ImgWord imgP 0x40 fp := by rw [hP]; aword; exact hfp
  have hkP : Keep 0x60 fp.toNat img imgP := by rw [hP]; akeep
  have hselP : imgP.sliceD fp.toNat 4 0 = balanceOfSel := by rw [hP]; asel
  clear hP
  have h' := vn_staticRK token_mask' hfork hCe.balGas hCe.balOut hI (hI _ hCe.token) hCe.tokenNd
    run hs hm (sel_at (by rtac) (by rtac) hselP) (by simp only [litToNat]; omega)
    (by simp only [litToNat]; omega)
  clear run hs hm
  obtain ⟨d, w, img1, hs, hc, hrd, hkeep, hm, hk1, hk2, run⟩ := h'
  have hK1 := codesAt_keep hCe.nonempty hI hkeep
  clear hkeep hI hselP
  xextK tokenAdr
  have hfp1 : ImgWord img1 0x40 fp := hk1.imgWord hfpP (by omega) (by omega)
  have hk1' : Keep 0x60 fp.toNat img img1 := hkP.trans (hk1.mono (by omega) (le_refl _))
  clear hk1 hk2 hfpP hkP hfp
  obtain ⟨rd, hI⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  clear hIs
  have hIs := inv_and (inv_rd rd) (inv_codes K)
  rw [hI] at hrd
  replace hI : d.returnData = rd ∧ CodesAt K d.state := ⟨hI, hK1⟩
  clear hK1
  simp only [litToNat] at hg
  awalkRJ
  abz
  awalkRJ
  abranch
  · obtain ⟨D, rfl, hD, hc, hID, hm⟩ := outflow_tail hIs hI hm hs run
    exact ⟨D, rfl, fp, img1, hD, by acharge, hm, hfp1, le_refl _, by omega, hk1', hID.2⟩
  · awalkRJ
    abranch
    · obtain ⟨D, rfl, q1, hD, hc, hID, hm, hq1⟩ := outflow_c28 hIs hI hm hs
        (by simp only [litToNat]; omega) h60 (by omega) hW run
      simp only [litToNat] at hq1
      exact ⟨D, rfl, q1, _, hD, by acharge, hm, by aword, by omega, by omega,
        by refine hk1'.trans ?_; akeep, hID.2⟩
    · awalkRJ
      ajump
      have h32 := gt_ne_zero hw
      simp only [litToNat] at h32
      obtain ⟨D, rfl, q1, hD, hc, hID, hm, hq1⟩ := outflow_c28 hIs hI hm hs
        (by omega) h60 (by omega) hW run
      exact ⟨D, rfl, q1, _, hD, by acharge, hm, by aword, by omega, by omega,
        by refine hk1'.trans ?_; akeep, hID.2⟩

end Out

section Walk

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The dispatcher, for a call whose selector is `withdraw`'s: it sets the free pointer to 0x80
and jumps to 0x1014. -/
theorem wd_dispatch (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = [])
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel) (h60 : 0x60 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ d', d'.stack = [withdrawSel] ∧ adj d = adj d' + 295 ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img 0x40 (Bytes.toB256 [0x80]).toBytes) ∧
      RunXQ Q accountProg sevm d' t_1014_c72 o := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  astore
  awalk
  abranch
  · adead
  awalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = withdrawSel :=
    hsel
  rw [e] at hs
  clear e
  iterate 11 (awalk; first
    | (abranch <;> try exact absurd hw (by decide))
    | (abranchTo <;> try exact absurd hw (by decide)))
  rw [lit40] at hm
  exact ⟨d, hs, hg, hI, hm, run⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- `withdraw` from 0x1014 to the return of `_hashIntent`: the ABI checks, `nonReentrant`, the
recipient and amount checks, `_rootPrecheck`, `transfer(to, amount)` encoded at 0x120 (its length
word 68, its selector at 0x140) and hashed, the zeroed `Intent`, the root intent's fields and its
hash. The free pointer ends at 0x760, with the `transfer` data's length word and selector in place. -/
theorem wd_head {K : List (Adr × ByteArray)} (hfork : CoveredFork sevm.benvStat.fork)
    (hI : VK K d) (hm : AMem W d.memory img) (hs : d.stack = [withdrawSel])
    (hfp : ImgWord img 0x40 (Bytes.toB256 [0x80])) (hW : 32 * W < 2 ^ 64) (hroom : 0x800 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_1014_c72 o) :
    ∃ (d' : Devm) (hh dp tk am tw a lw : B256) (img' : Bytes) (q : B256),
      d'.stack = [hh, Bytes.toB256 [18, 39], dp, tk, am, tw, a, withdrawSel] ∧
      adj d ≤ adj d' + 30638 ∧ VK K d' ∧ AMem W d'.memory img' ∧ ImgWord img' 0x40 q ∧
      q.toNat = 0x760 ∧ tk.toAdr = tokenAdr ∧ dp.toNat = 0x120 ∧ ImgWord img' 0x120 lw ∧
      lw.toNat = 68 ∧ img'.sliceD 0x140 4 0 = transferSel ∧
      (authLen sevm a (Bytes.toB256 [128])).toNat = 48 ∧
      (authLen sevm a (Bytes.toB256 [160])).toNat = 16224 ∧
      RunXQ Q accountProg sevm d' t_1220_c55 o := by
  have hIs := inv_vk K
  have hIl := vk_sload (sevm := sevm) K
  have hIt := vk_sstore (sevm := sevm) K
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
  abranch
  · awalk
    abranch
    · exact absurd hw (ne_of_eqCheck ‹_›)
    · adead
  awalk
  ajump
  awalk
  abz
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rootPre_gas hfork hIs hIl hI hm hs hfp (by simp only [litToNat]; omega) hW
      (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img2, q2, hs, hc, hI, hm, hq2w, hq2, hkl, hsl⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq2
  awalk
  aread [ImgWord.read hq2w]
  awalkS
  ajump
  awalkS
  have h100 : q2 + Bytes.toB256 [100] - q2 = Bytes.toB256 [100] := by
    apply B256.toNat_inj
    have hq := B256.toNat_lt q2
    simp only [B256.toNat_sub, B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow]
    omega
  rw [h100] at hs
  obtain ⟨imgP, hm, hP⟩ := amem_name hm
  have hlq := (show ImgWord imgP q2.toNat _ from by rw [hP]; aword)
  have hselP : imgP.sliceD (q2.toNat + 32) 4 0 = transferSel := by rw [hP]; asel
  clear hP
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q3, hs, hc, hI, hm, hq3, hq3_64⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq3
  rw [h100] at hlq
  have h68 : (Bytes.toB256 [100] + ~~~Bytes.toB256 [31]).toNat = 68 := by decide
  have hkD : Keep 0x60 0x1a0 imgP (Bytes.writeAt imgP 0x40 q3.toBytes) := by akeep
  have hlq' := hkD.imgWord hlq (by omega) (by omega)
  awalk
  aread [ImgWord.read hlq']
  simp only [ImgWord.read hlq] at hs
  have h64 : Bytes.toB256 [100] + ~~~Bytes.toB256 [31] + ~~~Bytes.toB256 [3] = Bytes.toB256 [64] := by
    decide
  rw [h64] at hs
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
  have hkA : Keep 0x60 0x1a0 imgP imgA := by rw [hA]; akeep
  clear hA
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hq4w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img4, q5, hs, hc, hI, hm, hq5w, hq5, hsl5, hk5⟩, run⟩ := h'
  xcall
  replace hkA := hkA.trans (hk5.mono (le_refl _) (by omega))
  clear hk5
  awalk
  aread [ImgWord.read hsl5]
  akeccak
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ctx_gas hIs hI hm hs hq5w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img5, q6, hs, hc, hI, hm, hq6w, hq6, hcl6, hk6⟩, run⟩ := h'
  xcall
  replace hkA := hkA.trans (hk6.mono (le_refl _) (by omega))
  clear hk6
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
  have hkB : Keep 0x60 0x1a0 img5 imgB := by rw [hB]; akeep
  clear hB
  replace hkA := hkA.trans hkB
  clear hkB
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => hashIntent_gas hIs hI hm hs hq7w (by omega) (by omega) (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hh, img8, q8, hs, hc, hI, hm, hq8w, hq8, hk8⟩, run⟩ := h'
  xcall
  replace hkA := hkA.trans (hk8.mono (le_refl _) (by omega))
  clear hk8
  simp only [litToNat, show ceilDiv 17 32 = 1 by decide, show ceilDiv 37 32 = 2 by decide,
    show ceilDiv 64 32 = 2 by decide] at hg
  have hkF : Keep 0x60 0x1a0 imgP img8 := hkA
  have hq2' : q2.toNat = 0x120 := by omega
  rw [hq2'] at hlq hselP
  refine ⟨d, hh, q2, _, _, _, _, _, img8, q8, hs, by omega, hI, hm, hq8w, by omega,
    by decide +kernel, hq2', hkF.imgWord hlq (by omega) (by omega), h68,
    (Keep.sliceD hkF (by omega) (by omega)).trans hselP, hkl, hsl, run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x129a, after the answer's check: `_checkOutflow`, `Withdrawn`, the guard's release and
`STOP`. -/
theorem wd_c16 {b am tw hh fp : B256} {K : List (Adr × ByteArray)} {Ct : ByteArray}
    {Bbal Btr : Nat → Nat} (hfork : CoveredFork sevm.benvStat.fork) (hCe : WCallees K Ct Bbal Btr)
    (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = [b, am, tw, hh, withdrawSel])
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hroom : fp.toNat + 0x80 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (run : RunXQ Q accountProg sevm d t_129a_c16 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (27306 + Bbal 36) ∧ D.memory.size ≤ 32 * W := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => wd_outflow hfork hCe hI hm hs hfp h60 (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q2, img2, hs, hc, hm, hq2w, hq2a, hq2b, hk2, hK2⟩, run⟩ := h'
  xcall
  clear hIs hK2
  have hIs := inv_true
  have hI : True := trivial
  have hIl : ∀ b k, True → (fun _ => True) (afterSload sevm b k) := fun _ _ _ => trivial
  have hIt : ∀ b k v, True → (fun _ => True) (afterSstore sevm b k v) := fun _ _ _ _ => trivial
  have hIg : ∀ (b : Devm) g, True → (fun _ => True) (b.addLog g) := fun _ _ _ => trivial
  awalk
  aread [ImgWord.read hq2w]
  awalkS
  alog3
  awalk
  asstore
  have ho := an_stop run
  simp only [litToNat] at hg
  refine ⟨d, ho, ?_, hm.2.2⟩
  clear hs
  generalize Bbal 36 = B at hg ⊢
  simp only [← Nat.add_assoc, Nat.reduceAdd] at hg
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
/-- 0x127b, the `transfer` through `functionCall`, its answer's check (empty, or one word equal to
1) and the rest of the action. -/
theorem wd_c15 {x dp bal tk am tw hh lw fp : B256} {K : List (Adr × ByteArray)} {Ct : ByteArray}
    {Bbal Btr : Nat → Nat} (hfork : CoveredFork sevm.benvStat.fork) (hCe : WCallees K Ct Bbal Btr)
    (hst : sevm.isStatic = false) (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = [x, dp, bal, tk, am, tw, hh, withdrawSel])
    (hfp : ImgWord img 0x40 fp) (hfp0 : 0x760 ≤ fp.toNat) (hfp1 : fp.toNat ≤ 0x7c0)
    (htk : tk.toAdr = tokenAdr) (hdp : dp.toNat = 0x120) (hlw : ImgWord img 0x120 lw)
    (hlw0 : lw.toNat = 68) (hsel : img.sliceD 0x140 4 0 = transferSel) (hroom : 0x1000 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (run : RunXQ Q accountProg sevm d t_127b_c15 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (30621 + Btr 68 + Bbal 36) ∧
      D.memory.size ≤ 32 * W := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hIl := codes_sload (sevm := sevm) K
  have hIt := codes_sstore (sevm := sevm) K
  have hg : adj d = adj d + 0 := rfl
  have hD : SelIs transferSel (img.sliceD (dp.toNat + 32) lw.toNat 0) :=
    selIs_of (by omega) (by rw [hdp]; exact hsel)
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => fcall_gas hfork hCe.trGas hCe.trOut hCe.nonempty hCe.token
      hCe.tokenNd hst hI htk hm hs hfp (by omega) (by rw [hdp]; exact hlw)
      (by omega) hD (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨r, q1, img1, hs, hc, hm, hq1w, hq1a, hq1b, hr, hk1, hK1⟩, run⟩ := h'
  have hI := hK1
  clear hK1 hD
  xcall
  rw [hlw0] at hg
  simp only [show (1055 : Nat) / 32 = 32 by decide] at hg
  awalk
  abranch
  · awalk
    abranch
    · obtain ⟨D, rfl, hD, hsz⟩ := wd_c16 hfork hCe hI hm hs hq1w (by omega) (by omega) hW run
      refine ⟨D, rfl, ?_, hsz⟩
      clear hs
      generalize Bbal 36 = B at hD ⊢
      generalize Btr 68 = T at hg ⊢
      simp only [← Nat.add_assoc, Nat.reduceAdd] at hg
      omega
    · adead
  · awalk
    abranch
    · awalk
      ajump
      awalk
      abranch
      · exact absurd ‹_› (ne_of_eqCheck hw)
      · adead
    · awalk
      abz
      awalk
      ajump
      awalk
      ajump
      awalk
      abranch
      · obtain ⟨D, rfl, hD, hsz⟩ := wd_c16 hfork hCe hI hm hs hq1w (by omega) (by omega) hW run
        refine ⟨D, rfl, ?_, hsz⟩
        clear hs
        generalize Bbal 36 = B at hD ⊢
        generalize Btr 68 = T at hg ⊢
        simp only [← Nat.add_assoc, Nat.reduceAdd] at hg
        omega
      · adead

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
/-- `withdraw` from the return of `_hashIntent` to `STOP`: `_verify`, `ownerNonce++`, the
`balanceOf` read and its decoding (none, a full word, or a short answer), then `wd_c15`. -/
theorem wd_tail {hh dp tk am tw a lw fp : B256} {K : List (Adr × ByteArray)} {Ct : ByteArray}
    {Bbal Btr : Nat → Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hCe : WCallees K Ct Bbal Btr) (hI : VK K d) (hm : AMem W d.memory img)
    (hs : d.stack = [hh, Bytes.toB256 [18, 39], dp, tk, am, tw, a, withdrawSel])
    (hfp : ImgWord img 0x40 fp) (hfp0 : fp.toNat = 0x760) (htk : tk.toAdr = tokenAdr)
    (hdp : dp.toNat = 0x120) (hlw : ImgWord img 0x120 lw) (hlw0 : lw.toNat = 68)
    (hsel : img.sliceD 0x140 4 0 = transferSel) (hroom : 0x47e0 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_1220_c55 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (verifyW + gasMax + 57890 + Btr 68 + 2 * Bbal 36) ∧
      D.memory.size ≤ 32 * W := by
  have hIs := inv_vk K
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => verify_gasK hfork hpre hVnp hs hI.1.1 hI.1.2 hCe.nonempty hI.2 hm hfp
      (by omega) (by unfold verifyMem; omega) hW hkl hsl run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, ⟨img9, q9, hm, hq9w, hq9a, hq9b, hk9⟩, hK⟩, run⟩ := h'
  xcall
  clear hIs
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hIl := codes_sload (sevm := sevm) K
  have hIt := codes_sstore (sevm := sevm) K
  have hlw9 := hk9.imgWord hlw (by omega) (by omega)
  have hsel9 := (Keep.sliceD hk9 (by omega) (by omega)).trans hsel
  clear hk9 hlw hsel
  awalk
  asload
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => incr_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v1, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  asstoreS
  awalk
  aread [ImgWord.read hq9w]
  awalkS
  obtain ⟨imgP2, hm, hP2⟩ := amem_name hm
  have hfpP2 : ImgWord imgP2 0x40 q9 := by rw [hP2]; aword; exact hq9w
  have hkP2 : Keep 0x60 q9.toNat img9 imgP2 := by rw [hP2]; akeep
  have hselP2 : imgP2.sliceD q9.toNat 4 0 = balanceOfSel := by rw [hP2]; asel
  clear hP2
  have h' := vn_staticRK htk hfork hCe.balGas hCe.balOut hI (hI _ hCe.token) hCe.tokenNd
    run hs hm (sel_at (by rtac) (by rtac) hselP2) (by simp only [litToNat]; omega)
    (by simp only [litToNat]; omega)
  clear run hs hm
  obtain ⟨d, w, img1, hs, hc, hrd, hkeep, hm, hk1, hk2, run⟩ := h'
  have hK1 := codesAt_keep hCe.nonempty hI hkeep
  clear hkeep hI hselP2
  xextK tokenAdr
  have hfp1 : ImgWord img1 0x40 q9 := hk1.imgWord hfpP2 (by omega) (by omega)
  have hk1' : Keep 0x60 q9.toNat img9 img1 := hkP2.trans (hk1.mono (by omega) (le_refl _))
  clear hk1 hk2 hfpP2 hkP2
  have hlw1 := hk1'.imgWord hlw9 (by omega) (by omega)
  have hsel1 := (Keep.sliceD hk1' (by omega) (by omega)).trans hsel9
  clear hlw9 hsel9
  obtain ⟨rd, hI⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  clear hIs
  have hIs := inv_and (inv_rd rd) (inv_codes K)
  rw [hI] at hrd
  replace hI : d.returnData = rd ∧ CodesAt K d.state := ⟨hI, hK1⟩
  clear hK1
  simp only [litToNat] at hg
  awalk
  abz
  awalk
  abranch
  · obtain ⟨D, rfl, hD, hsz⟩ := wd_c15 hfork hCe hst hI.2 hm hs hfp1 (by omega) (by omega) htk hdp
      hlw1 hlw0 hsel1 (by omega) hW run
    refine ⟨D, rfl, ?_, hsz⟩
    clear hs
    generalize Bbal 36 = B at hD hg ⊢
    generalize Btr 68 = T at hD ⊢
    generalize verifyW = V at hg ⊢
    generalize gasMax = G at hg ⊢
    simp only [← Nat.add_assoc, Nat.reduceAdd] at hg
    omega
  · awalkRJ
    abranch
    · awalk
      have h' := an_call rfl run hs hIs hI hm
        (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
      clear run hs hI hm
      obtain ⟨d₁, d, h8, ⟨q1, hs, hc, hI, hm, hq1, hq1_64⟩, run⟩ := h'
      xcall
      simp only [litToNat] at hq1
      awalk
      abz
      awalk
      ajump
      have hkW : Keep 0x60 0x1a0 img1 (Bytes.writeAt img1 64 q1.toBytes) := by akeep
      obtain ⟨D, rfl, hD, hsz⟩ := wd_c15 hfork hCe hst hI.2 hm hs (by aword) (by omega) (by omega)
        htk hdp (hkW.imgWord hlw1 (by omega) (by omega)) hlw0
        ((Keep.sliceD hkW (by omega) (by omega)).trans hsel1) (by omega) hW run
      refine ⟨D, rfl, ?_, hsz⟩
      clear hs
      generalize Bbal 36 = B at hD hg ⊢
      generalize Btr 68 = T at hD ⊢
      generalize verifyW = V at hg ⊢
      generalize gasMax = G at hg ⊢
      simp only [← Nat.add_assoc, Nat.reduceAdd] at hg
      omega
    · awalkRJ
      ajump
      have h32 := gt_ne_zero hw
      simp only [litToNat] at h32
      awalk
      have h' := an_call rfl run hs hIs hI hm
        (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by omega) run)
      clear run hs hI hm
      obtain ⟨d₁, d, h8, ⟨q1, hs, hc, hI, hm, hq1, hq1_64⟩, run⟩ := h'
      xcall
      awalk
      abz
      awalk
      ajump
      have hkW : Keep 0x60 0x1a0 img1 (Bytes.writeAt img1 64 q1.toBytes) := by akeep
      obtain ⟨D, rfl, hD, hsz⟩ := wd_c15 hfork hCe hst hI.2 hm hs (by aword) (by omega) (by omega)
        htk hdp (hkW.imgWord hlw1 (by omega) (by omega)) hlw0
        ((Keep.sliceD hkW (by omega) (by omega)).trans hsel1) (by omega) hW run
      refine ⟨D, rfl, ?_, hsz⟩
      clear hs
      generalize Bbal 36 = B at hD hg ⊢
      generalize Btr 68 = T at hD ⊢
      generalize verifyW = V at hg ⊢
      generalize gasMax = G at hg ⊢
      simp only [← Nat.add_assoc, Nat.reduceAdd] at hg
      omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `withdraw` from the return of `_hashIntent` into `_verify`, up to its `STATICCALL`. -/
theorem wd_tail_pre {hh dp tk am tw a fp : B256} {K : List (Adr × ByteArray)}
    (hfork : CoveredFork sevm.benvStat.fork) (hI : VK K d) (hm : AMem W d.memory img)
    (hs : d.stack = [hh, Bytes.toB256 [18, 39], dp, tk, am, tw, a, withdrawSel])
    (hfp : ImgWord img 0x40 fp) (hfp0 : fp.toNat = 0x760) (hroom : 0x47e0 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm a (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm a (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_1220_c55 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ 32 * W ∧ oi.toNat + os.toNat ≤ 32 * W ∧ dV.memory.size ≤ 32 * W ∧
      adj d ≤ adj dV + (18 + verifyPreW) ∧ Q dV (.exec .staticcall) := by
  have hIs := inv_vk K
  have hg : adj d = adj d + 0 := rfl
  awalk
  obtain ⟨d₁, o', hs₁, h8, hI₁, hm₁, run₁⟩ := an_callIn rfl run hs hIs hI hm
  clear run hs hI hm
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    verify_pre hfork hs₁ hI₁.1.1 hI₁.1.2 hm₁ hfp (by omega) (by unfold verifyMem; omega) hW hkl hsl
      run₁
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  generalize verifyPreW = P at hcV ⊢
  omega

end Walk

/-- `withdraw`'s own work outside `_verify`, the verifier and the token: the dispatcher (295), the
head up to the intent's hash (30,638, with `nonReentrant`'s cold `SSTORE`, the recipient and
amount checks, `_rootPrecheck` and the `transfer` call's encoding) and the tail after `_verify`
(57,890, with `ownerNonce++`, both `balanceOf` reads' own code, the `transfer` call's own code,
the answer's check, `Withdrawn` and the guard's release). -/
def wdW : Nat := 295 + 30638 + 57890

theorem wdW_eq : wdW = 88823 := rfl

/-- The token's share of a `withdraw`: one `transfer` and two `balanceOf` reads at their budgets. -/
def wdB (Bbal Btr : Nat → Nat) : Nat := Btr 68 + 2 * Bbal 36

/-- The memory `withdraw` can end with: 575 words. The verifier call's windows end at 0x47c4. -/
def wdMem : Nat := 32 * 575

/-- What `withdraw` spends from the dispatcher to the verifier's `STATICCALL`. -/
def wdPreW : Nat := 295 + 30638 + 18 + verifyPreW

theorem wdPreW_eq : wdPreW = 35820 := rfl

section Whole

variable {d : Devm} {o : Outcome}

set_option maxHeartbeats 4000000 in
/-- `withdraw`, from the dispatcher to `STOP`, over a run that keeps `Q`, with the token as
`WCallees` says. -/
theorem withdraw_gasQ {K : List (Adr × ByteArray)} {Ct : ByteArray} {Bbal Btr : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel)
    (hCe : WCallees K Ct Bbal Btr) (hK : CodesAt K d.state)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (wdW + verifyW + gasMax + wdB Bbal Btr) ∧
      D.memory.size ≤ wdMem := by
  have hW : 32 * 575 < 2 ^ 64 := by decide
  have hm : AMem 575 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    wd_dispatch (inv_vk K) ⟨⟨hr, hV⟩, hK⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, dp, tk, am, tw, a, lw, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, htk, hdp, hlw,
    hlw0, hsel2, hkl, hsl, run⟩ := wd_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨D, rfl, hcD, hsz⟩ :=
    wd_tail hfork hpre hVnp hCe hI2 hm2 hs2 hq2w hq2 htk hdp hlw hlw0 hsel2 (by decide) hW hkl hsl
      run
  refine ⟨D, rfl, ?_, hsz⟩
  unfold wdW wdB
  generalize gasMax = G at hcD ⊢
  generalize verifyW = V at hcD ⊢
  generalize Btr 68 = T at hcD ⊢
  generalize Bbal 36 = B at hcD ⊢
  omega

/-- `withdraw_gasQ` over a plain `RunX`. -/
theorem withdraw_gas {K : List (Adr × ByteArray)} {Ct : ByteArray} {Bbal Btr : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel)
    (hCe : WCallees K Ct Bbal Btr) (hK : CodesAt K d.state)
    (run : RunX accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (wdW + verifyW + gasMax + wdB Bbal Btr) ∧
      D.memory.size ≤ wdMem :=
  withdraw_gasQ hfork hpre hVnp hs hr h0 hV hsel hCe hK run.toQ

set_option maxHeartbeats 4000000 in
/-- **`withdraw` up to the verifier call**, over a run that keeps `Q`. No token hypothesis: the
walk stops before the token's calls. -/
theorem withdraw_prefixQ (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = [])
    (hr : Ready d) (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ wdMem ∧ oi.toNat + os.toNat ≤ wdMem ∧ dV.memory.size ≤ wdMem ∧
      adj d ≤ adj dV + wdPreW ∧ Q dV (.exec .staticcall) := by
  have hW : 32 * 575 < 2 ^ 64 := by decide
  have hm : AMem 575 d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  have hK : CodesAt [] d.state := fun _ h => by cases h
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    wd_dispatch (inv_vk []) ⟨⟨hr, hV⟩, hK⟩ hm hs hsel (by decide) run
  obtain ⟨d2, hh, dp, tk, am, tw, a, lw, img2, q2, hs2, hc2, hI2, hm2, hq2w, hq2, htk, hdp, hlw,
    hlw0, hsel2, hkl, hsl, run⟩ := wd_head hfork hI1 hm1 hs1 (by aword) hW (by decide) run
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    wd_tail_pre hfork hI2 hm2 hs2 hq2w hq2 (by decide) hW hkl hsl run
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  unfold wdPreW
  generalize verifyPreW = P at hcV ⊢
  omega

end Whole

/-- **`withdraw_prefix`.** Every successful execution of the account's bytes from pc 0 with
`withdraw`'s selector, on a covered fork, from an empty frame where address 2 is warm and
undelegated and the verifier's bytes sit at `verifier`, passes the verifier call at a state of the
execution itself, having spent at most `wdPreW` = 35,820, with at most `wdMem` bytes of memory. -/
theorem withdraw_prefix {sevm : Sevm} {d post : Devm} (hcode : sevm.code = SlhAcct.code)
    (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = []) (hr : Ready d)
    (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel)
    (exc : Exec 0 sevm d (.ok post)) : AtVerifier exc wdMem wdPreW := by
  have run : RunXQ (OnPath ⟨0, sevm, d, .ok post, exc⟩ post sevm) accountProg sevm d
      SlhAcctLift.t_0000_c0 (.halted post) :=
    runXQ_of_exec SlhAcctLift.cert_check hcode hfork.rules_stateGas_none exc
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    withdraw_prefixQ hfork hs hr h0 hV hsel run
  obtain ⟨pc, e, hle, hat⟩ := hq
  exact ⟨pc, dV, e, gV, V, ii, is, oi, os, S', hle, hat, hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV⟩

/-- `CalleeDownK` for the two selectors `withdraw` sends the token. -/
structure WCalleesDown (K : List (Adr × ByteArray)) (Ct : ByteArray) (Bbal Btr : Nat → Nat) :
    Prop where
  bal : CalleeDownK K tokenAdr Ct true (SelIs balanceOfSel) Bbal
  tr : CalleeDownK K tokenAdr Ct false (SelIs transferSel) Btr

/-- What a successful `withdraw` uses: `withdraw_gas`'s bound plus the price of its final memory. -/
def wdC (Bbal Btr : Nat → Nat) : Nat :=
  wdW + verifyW + gasMax + wdB Bbal Btr + calculateMemoryGasCost wdMem

/-- The largest reserve a later call needs: `⌈B / 63⌉` of the larger token budget. -/
def wdR (Bbal Btr : Nat → Nat) : Nat := max ((Btr 68 + 62) / 63) ((Bbal 36 + 62) / 63)

/-- What the frame needs before the verifier call besides `⌈64/63 × gasMax⌉`. -/
def wdP : Nat := wdPreW + 100 + calculateMemoryGasCost wdMem

/-- **Downward gas independence of `withdraw` (stated, not proved).** As `PostGasDown`, for
`withdraw`'s selector and profile, with the token as `WCallees` and `WCalleesDown` say. -/
def WithdrawGasDown : Prop :=
  ∀ {sevm : Sevm} {d post : Devm} {K : List (Adr × ByteArray)} {Ct : ByteArray}
    {Bbal Btr : Nat → Nat} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = withdrawSel →
    WCallees K Ct Bbal Btr → WCalleesDown K Ct Bbal Btr → CodesAt K d.state →
    -- the run's profile, as `withdraw_gas` and `withdraw_prefix` prove it
    d.gasLeft ≤ post.gasLeft + wdC Bbal Btr →
    AtVerifier exc wdMem wdPreW →
    wdC Bbal Btr + wdR Bbal Btr ≤ g →
    wdP + (64 * gasMax + 62) / 63 ≤ g →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g

/-- The two terms for `withdraw` at its canonical 16,644 bytes of calldata, all charged at the
nonzero price, with the token's `transfer` at a budget of 100,000 and `balanceOf` at 2,537:
11,553,533 and 11,564,270. The second binds, 435,730 under 12M. -/
theorem wd_fit :
    21000 + 16 * 16644 + (wdW + verifyW + gasMax + (100000 + 2 * 2537) +
        calculateMemoryGasCost wdMem) + (100000 + 62) / 63 = 11553533 ∧
      21000 + 16 * 16644 + wdP + (64 * gasMax + 62) / 63 = 11564270 := by
  constructor <;> decide

/-- **`withdraw` fits 12M**, given `WithdrawGasDown`, for calldata of at most 16,644 bytes (its
canonical encoding), intrinsic gas at most 21,000 + 16 per calldata byte, and the token within its
budgets: `balanceOf` 2,537 (a cold slot, its dearest case) and `transfer` 100,000 (the second term
binds up to about 111,000). -/
theorem withdraw_fits (hGD : WithdrawGasDown) {sevm : Sevm} {d post : Devm}
    {K : List (Adr × ByteArray)} {Ct : ByteArray} {Bbal Btr : Nat → Nat} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel)
    (hCe : WCallees K Ct Bbal Btr) (hCd : WCalleesDown K Ct Bbal Btr) (hK : CodesAt K d.state)
    (hBal : Bbal 36 ≤ 2537) (hTr : Btr 68 ≤ 100000)
    (hn : sevm.data.length ≤ 16644) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  obtain ⟨D, hD, hc, hmem⟩ := withdraw_gas hfork hpre hVnp hs hr h0 hV hsel hCe hK
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + wdC Bbal Btr := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost wdMem := calculateMemoryGasCost_mono hmem
    unfold wdC
    omega
  have hP := withdraw_prefix hcode hfork hs hr h0 hV hsel exc
  have hR : wdR Bbal Btr ≤ (100000 + 62) / 63 := by
    unfold wdR
    exact max_le (by omega) (by omega)
  obtain ⟨h1, h2⟩ := wd_fit
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hCe hCd hK hused hP ?_ ?_
  · unfold wdC wdB
    generalize gasMax = G at h1 ⊢
    generalize verifyW = V at h1 ⊢
    generalize calculateMemoryGasCost wdMem = M at h1 ⊢
    generalize wdW = A at h1 ⊢
    omega
  · generalize wdP = P at h2 ⊢
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    omega

end Blanc.Lift.BrainChain.SlhAcct
