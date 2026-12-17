import Blanc.Lift.BrainChain.SlhAcct.Post

/-!
# `postTask`, charged after `_verify`

The post's walk from the return of `_verify` (0x705) to the final `RETURN`: the nonce and budget
writes, the `balanceOf` read, `forceApprove` of the bounty to the TaskBoard, the TaskBoard call, the
`approve` of 0, the outflow check, the `posted` write, the log and the guard's reset. The token and
the TaskBoard enter through `Callees`: the world's code at both addresses (neither a delegation),
and for each selector the post sends them a gas budget (`CalleeGasK`) and a 1,024-byte output
bound (`CalleeOutK`). The walk carries that code across every step and call (`CodesAt K`), the
frame's non-static flag from its first `SSTORE`, and each call's selector in memory.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm} {d : Devm} {o : Outcome} {img : Bytes} {W : Nat} {p : B256}

section Tail

set_option hygiene false in
/-- Closes a bound on the running charge: folds its literals first, which `omega` alone is slow
on once the walk has nested a few hundred of them. -/
macro "acharge" : tactic => `(tactic| (
  simp only [← Nat.add_assoc, litToNat, ceilDiv_eq, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv]
    at hg
  omega))

/-- The token's address, the immutable `postTask` pushes. -/
abbrev tokenLit : B256 := Bytes.toB256 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x49, 0xf7, 0x8d, 0xea,
    0x32, 0x31, 0x28, 0x11, 0x39, 0xf2, 0xfb, 0xd1, 0x31, 0x6f, 0x97, 0xc1, 0x7c, 0xd0, 0x99, 0x6f]

/-- The token's address word, as `postTask` masks it before each call. -/
abbrev tokenW : B256 := tokenLit &&& Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]

/-- The token the account pays bounties in. -/
def tokenAdr : Adr := tokenW.toAdr

/-- The token's address word as `_checkOutflow` masks it, mask first. -/
theorem token_mask' : (Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1] &&&
    tokenLit).toAdr = tokenAdr := by
  decide +kernel

/-- The token's address as `_callOptionalReturn` masks it. -/
theorem token_mask'' : (Bytes.toB256 [1] <<< (160 : Nat) - Bytes.toB256 [1] &&& tokenLit).toAdr =
    tokenAdr := by
  decide +kernel

/-- The task board the account posts to. -/
def boardAdr : Adr := boardW.toAdr

/-- `balanceOf(address)`. -/
def balanceOfSel : Bytes := [0x70, 0xa0, 0x82, 0x31]

/-- `approve(address,uint256)`. -/
def approveSel : Bytes := [0x09, 0x5e, 0xa7, 0xb3]

/-- The TaskBoard's `post(uint128,uint64,bytes32,string)`. -/
def boardPostSel : Bytes := [0xff, 0x6a, 0x51, 0xce]

/-- The TaskBoard `post` data the account sends: `post`'s selector, and the URI's offset word at
0x80, as `abi.encodeCall` lays it out. -/
def BoardPostData (data : Bytes) : Prop :=
  SelIs boardPostSel data ∧ data.sliceD 0x64 32 0 = (Bytes.toB256 [128]).toBytes

theorem sliceD_sliceD (img : Bytes) {o n o2 n2 : Nat} (h : o2 + n2 ≤ n) :
    (img.sliceD o n 0).sliceD o2 n2 0 = img.sliceD (o + o2) n2 0 :=
  Bytes.sliceD_sliceD_of_le img o n o2 n2 h

/-- **What the post assumes of the token and the TaskBoard.** The world's code at `tokenAdr` is
`Ct` and at `boardAdr` is `Cb` (both in `K`, neither a delegation), and each message the post sends
them, by its selector, spends at most its budget and returns at most 1,024 bytes: `balanceOf`
(static) `Bbal`, `approve` `Bappr`, the TaskBoard's `post` `Bb`, each a function of the input
size. -/
structure Callees (K : List (Adr × ByteArray)) (Ct Cb : ByteArray) (Bbal Bappr Bb : Nat → Nat) :
    Prop where
  nonempty : NonEmptyK K
  token : (tokenAdr, Ct) ∈ K
  board : (boardAdr, Cb) ∈ K
  tokenNd : getDelegatedCodeAddress Ct = none
  boardNd : getDelegatedCodeAddress Cb = none
  balGas : CalleeGasK K tokenAdr Ct true (SelIs balanceOfSel) Bbal
  balOut : CalleeOutK K tokenAdr Ct true (SelIs balanceOfSel) 1024
  apprGas : CalleeGasK K tokenAdr Ct false (SelIs approveSel) Bappr
  apprOut : CalleeOutK K tokenAdr Ct false (SelIs approveSel) 1024
  postGas : CalleeGasK K boardAdr Cb false BoardPostData Bb
  postOut : CalleeOutK K boardAdr Cb false BoardPostData 1024

theorem dp_at {Dp : Bytes → Prop} {img : Bytes} {ii is : B256} {o n : Nat} (hi : ii.toNat = o)
    (hn : is.toNat = n) (h : Dp (img.sliceD o n 0)) : Dp (img.sliceD ii.toNat is.toNat 0) := by
  rw [hi, hn]; exact h

theorem sel_at {img sel : Bytes} {ii is : B256} {o : Nat} (hi : ii.toNat = o) (hn : 4 ≤ is.toNat)
    (h : img.sliceD o 4 0 = sel) : SelIs sel (img.sliceD ii.toNat is.toNat 0) := by
  rw [hi]; exact selIs_of hn h

set_option hygiene false in
macro "ardcopy" : tactic => `(tactic| (
  have h' := as_returndatacopy run hs hIs hI hm
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x205c, the return data of the last call as `bytes`: 0x60 when there is none, else a fresh
copy at the free pointer `fp`, its length word first. -/
theorem rdata_gas {t fp : B256} {S : List B256} {rd : Bytes} {n : Nat} {J : Devm → Prop}
    (hJs : Inv J) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (hrd : d.returnData = rd ∧ J d) (hn : rd.length ≤ n)
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 64 + (n + 31) / 32 * 32 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_205c_c49 o) :
    ∃ D, o = .returned D ∧ ∃ (r q : B256) (img' : Bytes), D.stack = r :: S ∧
      adj d ≤ adj D + (300 + 3 * ((n + 31) / 32)) ∧ (D.returnData = rd ∧ J D) ∧ AMem W D.memory img' ∧
      ImgWord img' 0x40 q ∧ fp.toNat ≤ q.toNat ∧ q.toNat ≤ fp.toNat + 32 + (n + 31) / 32 * 32 ∧
      r.toNat ≤ fp.toNat ∧ Keep 0x60 fp.toNat img img' := by
  have hIs := inv_and (inv_rd rd) hJs
  have hI := hrd
  have hg : adj d = adj d + 0 := rfl
  awalkRJ
  abranch
  · awalkRJ
    have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => round_gas hIs hI hm hs run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨v, hs, hv, hv64, hc, hI, hm⟩, run⟩ := h'
    xcall
    have hlen : (Nat.toB256 rd.length).toNat = rd.length :=
      B256.toNat_toB256_of_lt (by omega)
    rw [hlen] at hv hv64
    awalk
    aread [ImgWord.read hfp]
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by omega) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
    xcall
    awalk
    astore
    awalkRJ
    ardcopy
    aret
    have hcd : ceilDiv rd.length 32 = (rd.length + 31) / 32 := ceilDiv_eq _
    simp only [litToNat, hlen, hcd] at hg
    refine ⟨D, rfl, fp, q, _, hD, ?_, hI, hm, by aword, by omega, ?_, le_refl _, by akeep⟩
    · have : (rd.length + 31) / 32 ≤ (n + 31) / 32 := Nat.div_le_div_right (by omega)
      omega
    · omega
  · awalk
    aret
    refine ⟨D, rfl, _, fp, img, hD, by omega, hI, hm, hfp, le_refl _, by omega,
      by simp only [litToNat]; omega, Keep.refl _ _ _⟩

set_option hygiene false in
macro "aextsize" : tactic => `(tactic| (
  have h' := as_extcodesize hfork run hs hIs hIa hI hm
  clear run hs hI hm; obtain ⟨d, w, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option hygiene false in
macro "alog4" : tactic => `(tactic| (
  have h' := as_log4 run hs hIs hIg hI hm
  clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x22b0, `verifyCallResultFromTarget`: reverts unless the call succeeded and, when it returned
nothing, the target has code. -/
theorem vcr_gas {x y z t : B256} {S : List B256} {I : Devm → Prop} (hIs : Inv I) (hI : I d)
    (hIa : ∀ b A, I b → I (temporalAccountAccessBase b A)) (hfork : CoveredFork sevm.benvStat.fork)
    (hm : AMem W d.memory img) (hs : d.stack = x :: y :: z :: t :: S)
    (hz : z.toNat + 32 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_22b0_c62 o) :
    ∃ D, o = .returned D ∧ D.stack = z :: S ∧ adj d ≤ adj D + 2700 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    abranch
    · awalk; adead
    · awalk; adead
  · awalk
    abranch
    · awalk
      abranch
      · awalk
        aret
        exact ⟨D, rfl, hD, by omega, hI, hm⟩
      · awalk; adead
    · awalk
      aextsize
      awalk
      ajump
      awalk
      abranch
      · awalk
        aret
        exact ⟨D, rfl, hD, by omega, hI, hm⟩
      · awalk; adead

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x2245, `_callOptionalReturn`: a value-free call of the token with the `bytes` at `dp`, reverting
unless it succeeds and returns nothing or `true`. -/
theorem optret_gas {tk dp t fp lw : B256} {S : List B256} {A : Adr} {K : List (Adr × ByteArray)}
    {C : ByteArray} {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C false Dp B)
    (hO : CalleeOutK K A C false Dp n) (hKn : NonEmptyK K) (hAC : (A, C) ∈ K)
    (hnd : getDelegatedCodeAddress C = none) (hst : sevm.isStatic = false) (hK : CodesAt K d.state)
    (hA : (Bytes.toB256 [1] <<< (160 : Nat) - Bytes.toB256 [1] &&& tk).toAdr = A)
    (hm : AMem W d.memory img) (hs : d.stack = tk :: dp :: t :: S)
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hdw : ImgWord img dp.toNat lw)
    (hdp : dp.toNat + 32 + lw.toNat ≤ fp.toNat) (hD : Dp (img.sliceD (dp.toNat + 32) lw.toNat 0))
    (hroom : fp.toNat + 64 + (n + 31) / 32 * 32 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_2245_c51 o) :
    ∃ D, o = .returned D ∧ ∃ (q : B256) (img' : Bytes), D.stack = S ∧
      adj d ≤ adj D + (6000 + B lw.toNat + 3 * ((n + 31) / 32)) ∧ AMem W D.memory img' ∧
      ImgWord img' 0x40 q ∧ fp.toNat ≤ q.toNat ∧ q.toNat ≤ fp.toNat + 32 + (n + 31) / 32 * 32 ∧
      Keep 0x60 fp.toNat img img' ∧ CodesAt K D.state := by
  have hIs := inv_codes K
  have hIa := codes_access (K := K)
  have hI := hK
  clear hK
  have hg : adj d = adj d + 0 := rfl
  awalk
  aread [ImgWord.read hdw]
  awalk
  have h' := vn_callK hA hfork hB hO hI (hI _ hAC) hnd hst run hs hm (dp_at (by rtac) rfl hD)
    (by rtac) (by simp only [litToNat]; omega)
  clear run hs hm
  obtain ⟨d, w, img1, hs, hc, hrd, hkeep, hm, hk1, hk2, run⟩ := h'
  have hK1 := codesAt_keep hKn hI hkeep
  clear hkeep hI
  xextK A
  simp only [litToNat, Nat.add_zero] at hk2
  have hfp1 : ImgWord img1 0x40 fp := (hk2 (2 ^ 64)).imgWord hfp (by omega) (by omega)
  clear hk1
  obtain ⟨rd, hrd'⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  rw [hrd'] at hrd
  clear hIs
  have hIs := inv_and (inv_rd rd) (inv_codes K)
  have hI : d.returnData = rd ∧ CodesAt K d.state := ⟨hrd', hK1⟩
  clear hrd' hK1
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rdata_gas (inv_codes K) hm hs hI hrd hfp1 h60 hroom hW run)
  clear run hs hI hm hIs
  obtain ⟨d₁, d, h8, ⟨r, q, img2, hs, hc, hrd2, hm, hq2w, hq2a, hq2b, hr, hk3⟩, run⟩ := h'
  have hIs := inv_codes K
  have hI := hrd2.2
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => vcr_gas hIs hI hIa hfork hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have hk : Keep 0x60 fp.toNat img img2 := ((hk2 fp.toNat).mono (by omega) (le_refl _)).trans hk3
  clear hk2 hk3
  abranch
  · awalk
    abranch
    · awalk
      aret
      exact ⟨D, rfl, q, img2, hD, by acharge, hm, hq2w, hq2a, hq2b, hk, hI⟩
    · awalk; adead
  · awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => decbool_gas hIs hI hm hs (by rtac) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
    xcall
    awalk
    ajump
    awalk
    abranch
    · awalk
      aret
      exact ⟨D, rfl, q, img2, hD, by acharge, hm, hq2w, hq2a, hq2b, hk, hI⟩
    · awalk; adead

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x208b, `functionCall`: a value-free call of `x` with the `bytes` at `dp`, reverting with the
callee's return data when it fails. -/
theorem fcall_gas {x dp t fp lw : B256} {S : List B256} {A : Adr} {K : List (Adr × ByteArray)}
    {C : ByteArray} {Dp : Bytes → Prop} {B : Nat → Nat} {n : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hB : CalleeGasK K A C false Dp B)
    (hO : CalleeOutK K A C false Dp n) (hKn : NonEmptyK K) (hAC : (A, C) ∈ K)
    (hnd : getDelegatedCodeAddress C = none) (hst : sevm.isStatic = false) (hK : CodesAt K d.state)
    (hA : x.toAdr = A) (hm : AMem W d.memory img) (hs : d.stack = x :: dp :: t :: S)
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hdw : ImgWord img dp.toNat lw)
    (hdp : dp.toNat + 32 + lw.toNat ≤ fp.toNat) (hD : Dp (img.sliceD (dp.toNat + 32) lw.toNat 0))
    (hroom : fp.toNat + 64 + (n + 31) / 32 * 32 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_208b_c52 o) :
    ∃ D, o = .returned D ∧ ∃ (r q : B256) (img' : Bytes), D.stack = r :: S ∧
      adj d ≤ adj D + (3000 + B lw.toNat + 3 * ((n + 31) / 32)) ∧ AMem W D.memory img' ∧
      ImgWord img' 0x40 q ∧ fp.toNat ≤ q.toNat ∧ q.toNat ≤ fp.toNat + 32 + (n + 31) / 32 * 32 ∧
      r.toNat ≤ fp.toNat ∧ Keep 0x60 fp.toNat img img' ∧ CodesAt K D.state := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hg : adj d = adj d + 0 := rfl
  awalk
  aread [ImgWord.read hdw]
  awalk
  have h' := vn_callK hA hfork hB hO hI (hI _ hAC) hnd hst run hs hm (dp_at (by rtac) rfl hD)
    (by rtac) (by simp only [litToNat]; omega)
  clear run hs hm
  obtain ⟨d, w, img1, hs, hc, hrd, hkeep, hm, hk1, hk2, run⟩ := h'
  have hK1 := codesAt_keep hKn hI hkeep
  clear hkeep hI
  xextK A
  simp only [litToNat, Nat.add_zero] at hk2
  have hfp1 : ImgWord img1 0x40 fp := (hk2 (2 ^ 64)).imgWord hfp (by omega) (by omega)
  clear hk1
  obtain ⟨rd, hrd'⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  rw [hrd'] at hrd
  clear hIs
  have hIs := inv_and (inv_rd rd) (inv_codes K)
  have hI : d.returnData = rd ∧ CodesAt K d.state := ⟨hrd', hK1⟩
  clear hrd' hK1
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rdata_gas (inv_codes K) hm hs hI hrd hfp1 h60 hroom hW run)
  clear run hs hI hm hIs
  obtain ⟨d₁, d, h8, ⟨r, q, img2, hs, hc, hrd2, hm, hq2w, hq2a, hq2b, hr, hk3⟩, run⟩ := h'
  have hIs := inv_codes K
  have hI := hrd2.2
  xcall
  have hk : Keep 0x60 fp.toNat img img2 := ((hk2 fp.toNat).mono (by omega) (le_refl _)).trans hk3
  clear hk2 hk3
  awalk
  abranch
  · awalk
    aret
    exact ⟨D, rfl, r, q, img2, hD, by acharge, hm, hq2w, hq2a, hq2b, hr, hk, hI⟩
  · awalk; adead

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x2108, the outflow check's comparison, from the balance read to the return. -/
theorem outflow_tail {e0 x y bal t : B256} {S : List B256} {I : Devm → Prop} (hIs : Inv I)
    (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = e0 :: x :: y :: bal :: t :: S)
    (run : RunXQ Q accountProg sevm d t_2108_c26 o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + 200 ∧ I D ∧ AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    abranch
    · awalk
      aret
      exact ⟨D, rfl, hD, by omega, hI, hm⟩
    · awalk; adead
  · awalk
    abranch
    · awalk
      ajump
      awalk
      abranch
      · awalk
        aret
        exact ⟨D, rfl, hD, by omega, hI, hm⟩
      · awalk; adead
    · awalk; adead

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x2150, decoding the second `balanceOf` answer, then the comparison. -/
theorem outflow_c28 {fp s y x t : B256} {S : List B256} {I : Devm → Prop} (hIs : Inv I)
    (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = fp :: s :: fp :: y :: x :: t :: S)
    (hs32 : s.toNat ≤ 32) (h60 : 0x60 ≤ fp.toNat) (hroom : fp.toNat + 32 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (run : RunXQ Q accountProg sevm d t_2150_c28 o) :
    ∃ D, o = .returned D ∧ ∃ q1 : B256, D.stack = S ∧ adj d ≤ adj D + 400 ∧ I D ∧
      AMem W D.memory (Bytes.writeAt img 0x40 q1.toBytes) ∧
      q1.toNat = fp.toNat + (s.toNat + 31) / 32 * 32 := by
  have hg : adj d = adj d + 0 := rfl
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
  have h' := outflow_tail hIs hI hm hs run
  obtain ⟨D, rfl, hD, hc, hI, hm⟩ := h'
  exact ⟨D, rfl, q1, hD, by omega, hI, hm, hq1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x20b3, the outflow check: the account's token balance after the TaskBoard call, against the
balance before it and the bounty. -/
theorem outflow_gas {x y t fp : B256} {S : List B256} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0xa7f, decoding the `balanceOf` answer: it allocates the `s` bytes of return data at the free
pointer `q`, checks there are 32 and reads the balance. -/
theorem post_c13 {q s a1 a2 a3 a4 a5 a6 : B256} {R : List B256} {I : Devm → Prop} (hIs : Inv I)
    (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = q :: s :: boardW :: p :: q :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: R)
    (hfp : ImgWord img 0x40 q) (hs32 : s.toNat ≤ 32) (h60 : 0x60 ≤ q.toNat)
    (hq : q.toNat + 32 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (run : RunXQ Q accountProg sevm d t_0a7f_c13 o) :
    ∃ (D : Devm) (bal q1 : B256), D.stack = Bytes.toB256 [8, 106] :: p :: boardW :: bal :: a6 :: a1 :: a2 ::
        a3 :: a4 :: a5 :: a6 :: R ∧ adj d = adj D + 173 ∧ I D ∧
      AMem W D.memory (Bytes.writeAt img 0x40 q1.toBytes) ∧
      q1.toNat = q.toNat + (s.toNat + 31) / 32 * 32 ∧ RunXQ Q accountProg sevm D t_07e2_c5 o := by
  have hg : adj d = adj d + 0 := rfl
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
  exact ⟨d, _, q1, hs, hg, hI, hm, hq1, run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem post_c4b {hh lw q k4 k3 : B256} {L : Nat} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
    (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = [Bytes.toB256 [68] + oaW sevm, k4, k3, p, boardW,
        Bytes.toB256 [4] + opW sevm, hh, Sevm.dataWord sevm (Bytes.toB256 [4]),
        Sevm.dataWord sevm (Bytes.toB256 [68]), postSel])
    (hfp : ImgWord img 0x40 q) (hq0 : 0x620 + (L + 31) / 32 * 32 ≤ q.toNat)
    (hq1 : q.toNat ≤ 0x640 + (L + 31) / 32 * 32) (hp : p.toNat = 0x120)
    (hlw : ImgWord img 0x120 lw) (hlw0 : lw.toNat = 0xa4 + (L + 31) / 32 * 32)
    (hW : 32 * W < 2 ^ 64) (hroom : 0x1000 + (L + 31) / 32 * 32 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0705_c4 o) :
    ∃ (D : Devm) (x bal q' : B256) (img' : Bytes), D.stack = x :: p :: boardW :: bal ::
        Sevm.dataWord sevm (Bytes.toB256 [68]) :: tokenW :: tokenLit :: (Bytes.toB256 [4] + opW sevm) ::
        hh :: Sevm.dataWord sevm (Bytes.toB256 [4]) :: Sevm.dataWord sevm (Bytes.toB256 [68]) ::
        [postSel] ∧
      adj d ≤ adj D + (54000 + Bbal 36) ∧ AMem W D.memory img' ∧ ImgWord img' 0x40 q' ∧
      q.toNat ≤ q'.toNat ∧ q'.toNat ≤ q.toNat + 32 ∧ Keep 0x60 q.toNat img img' ∧
      CodesAt K D.state ∧ sevm.isStatic = false ∧ RunXQ Q accountProg sevm D t_07e2_c5 o := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hIl := codes_sload (sevm := sevm) K
  have hIt := codes_sstore (sevm := sevm) K
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  repeat (first | astep0 | asload | asstoreS | abz)
  aread [ImgWord.read hfp]
  awalkS
  obtain ⟨imgP, hm, hP⟩ := amem_name hm
  have hfpP : ImgWord imgP 0x40 q := by rw [hP]; aword; exact hfp
  have hkP : Keep 0x60 q.toNat img imgP := by rw [hP]; akeep
  have hselP : imgP.sliceD q.toNat 4 0 = balanceOfSel := by rw [hP]; asel
  clear hP
  have h' := vn_staticRK rfl hfork hCe.balGas hCe.balOut hI (hI _ hCe.token) hCe.tokenNd
    run hs hm (sel_at (by rtac) (by rtac) hselP) (by simp only [litToNat]; omega)
    (by simp only [litToNat]; omega)
  clear run hs hm
  obtain ⟨d, w, img1, hs, hc, hrd, hkeep, hm, hk1, hk2, run⟩ := h'
  have hK1 := codesAt_keep hCe.nonempty hI hkeep
  clear hkeep hI hselP
  replace hg := acc_extK hg hc (accessCost_le hfork tokenAdr _)
  clear hc
  have hfp1 : ImgWord img1 0x40 q := hk1.imgWord hfpP (by omega) (by omega)
  have hk1' : Keep 0x60 q.toNat img img1 := hkP.trans (hk1.mono (by omega) (le_refl _))
  clear hk1 hk2 hfpP hkP hfp
  obtain ⟨rd, hI⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  have hIs := inv_and (inv_rd rd) (inv_codes K)
  rw [hI] at hrd
  replace hI : d.returnData = rd ∧ CodesAt K d.state := ⟨hI, hK1⟩
  clear hK1
  simp only [litToNat] at hg
  awalk
  abz
  awalk
  abranch
  · refine ⟨d, _, _, q, img1, hs, by acharge, hm, hfp1, le_refl _, by omega, hk1', hI.2, hst, run⟩
  · awalkRJ
    abranch
    · have h' := post_c13 hIs hI hm hs hfp1 (by simp only [litToNat]; omega) (by omega) (by omega)
        hW run
      obtain ⟨D, bal, q1, hs, hc, hI, hm, hq1, run⟩ := h'
      simp only [litToNat] at hq1
      refine ⟨D, _, bal, q1, _, hs, by acharge, hm, by aword, by omega, by omega,
        by refine hk1'.trans ?_; akeep, hI.2, hst, run⟩
    · awalkRJ
      ajump
      have h32 := gt_ne_zero hw
      simp only [litToNat] at h32
      have h' := post_c13 hIs hI hm hs hfp1 (by omega) (by omega) (by omega) hW run
      obtain ⟨D, bal, q1, hs, hc, hI, hm, hq1, run⟩ := h'
      refine ⟨D, _, bal, q1, _, hs, by acharge, hm, by aword, by omega, by omega,
        by refine hk1'.trans ?_; akeep, hI.2, hst, run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x85d, `forceApprove`'s retry when the first `approve` did not succeed: `approve(board, 0)`, then
the `approve` again, each through `_callOptionalReturn`. -/
theorem post_c7 {k q bal fp lw r1 r2 r4 r5 r6 r7 r8 : B256} {R : List B256} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
    (hst : sevm.isStatic = false) (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = k :: q :: p :: Bytes.toB256 [8, 106] :: tokenW :: boardW :: bal :: r1 :: r2 ::
      tokenLit :: r4 :: r5 :: r6 :: r7 :: r8 :: R)
    (hfp : ImgWord img 0x40 fp) (hqf : q.toNat + 0x80 ≤ fp.toNat) (h60 : 0x60 ≤ q.toNat)
    (hlw : ImgWord img q.toNat lw) (hlw0 : lw.toNat = 68)
    (hsq : img.sliceD (q.toNat + 32) 4 0 = approveSel)
    (hroom : fp.toNat + 0xa00 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_085d_c7 o) :
    ∃ (D : Devm) (y fp' : B256) (img' : Bytes), D.stack = y :: p :: Bytes.toB256 [8, 106] :: tokenW ::
        boardW :: bal :: r1 :: r2 :: tokenLit :: r4 :: r5 :: r6 :: r7 :: r8 :: R ∧
      adj d ≤ adj D + (12600 + 2 * Bappr 68) ∧ AMem W D.memory img' ∧ ImgWord img' 0x40 fp' ∧
      fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x900 ∧ Keep 0x60 fp.toNat img img' ∧
      CodesAt K D.state ∧ RunXQ Q accountProg sevm D t_0863_c8 o := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · exact ⟨d, _, fp, img, hs, by omega, hm, hfp, le_refl _, by omega, Keep.refl _ _ _, hI, run⟩
  · awalk
    aread [ImgWord.read hfp]
    awalkS
    obtain ⟨imgP, hm, hP⟩ := amem_name hm
    have hkP : Keep 0x60 fp.toNat img imgP := by rw [hP]; akeep
    have hlf := (show ImgWord imgP fp.toNat _ from by rw [hP]; aword)
    have hlq : ImgWord imgP q.toNat lw := by rw [hP]; aword; exact hlw
    have hself : imgP.sliceD (fp.toNat + 32) 4 0 = approveSel := by rw [hP]; asel
    have hsqP : imgP.sliceD (q.toNat + 32) 4 0 = approveSel := by rw [hP]; asel; exact hsq
    clear hP
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp1, hs, hc, hI, hm, hq1, hq1_64⟩, run⟩ := h'
    xcall
    simp only [litToNat] at hq1
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => optret_gas hfork hCe.apprGas hCe.apprOut hCe.nonempty hCe.token
        hCe.tokenNd hst hI token_mask'' hm hs (by aword) (by omega)
        (by aword; exact hlf) (by simp only [litToNat]; omega)
        (selIs_of (by rtac) (by rw [sel_afterW (by rtac)]; exact hself)) (by omega) hW run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp2, img2, hs, hc, hm, hf2w, hf2a, hf2b, hk2, hK2⟩, run⟩ := h'
    have hI := hK2
    clear hK2
    xcall
    have hlq2 : ImgWord img2 q.toNat lw := hk2.imgWord (by aword; exact hlq) (by omega) (by omega)
    have hsq2 : img2.sliceD (q.toNat + 32) 4 0 = approveSel := by
      rw [Keep.sliceD hk2 (by omega) (by omega), sel_afterW (by rtac)]; exact hsqP
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => optret_gas hfork hCe.apprGas hCe.apprOut hCe.nonempty hCe.token
        hCe.tokenNd hst hI token_mask'' hm hs hf2w (by omega)
        hlq2 (by omega) (selIs_of (by rtac) hsq2) (by omega) hW run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp3, img3, hs, hc, hm, hf3w, hf3a, hf3b, hk3, hK3⟩, run⟩ := h'
    have hI := hK3
    clear hK3
    xcall
    rw [hlw0] at hg
    awalk
    ajump
    refine ⟨d, _, fp3, img3, hs, by acharge, hm, hf3w, by omega, by omega, ?_, hI, run⟩
    refine hkP.trans ?_
    refine Keep.trans (show Keep 0x60 fp.toNat imgP (Bytes.writeAt imgP 64 fp1.toBytes) by akeep) ?_
    exact (hk2.mono (by omega) (by omega)).trans (hk3.mono (by omega) (by omega))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x856, `forceApprove`'s check of the first `approve` and its retry: `approve(board, 0)` and the
`approve` again, each through `_callOptionalReturn`. -/
theorem post_c6 {a b q bal fp lw r1 r2 r4 r5 r6 r7 r8 : B256} {R : List B256} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
    (hst : sevm.isStatic = false) (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = a :: b :: q :: p :: Bytes.toB256 [8, 106] :: tokenW :: boardW :: bal :: r1 :: r2 ::
      tokenLit :: r4 :: r5 :: r6 :: r7 :: r8 :: R)
    (hfp : ImgWord img 0x40 fp) (hqf : q.toNat + 0x80 ≤ fp.toNat) (h60 : 0x60 ≤ q.toNat)
    (hlw : ImgWord img q.toNat lw) (hlw0 : lw.toNat = 68)
    (hsq : img.sliceD (q.toNat + 32) 4 0 = approveSel)
    (hroom : fp.toNat + 0xa00 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_0856_c6 o) :
    ∃ (D : Devm) (y fp' : B256) (img' : Bytes), D.stack = y :: p :: Bytes.toB256 [8, 106] :: tokenW ::
        boardW :: bal :: r1 :: r2 :: tokenLit :: r4 :: r5 :: r6 :: r7 :: r8 :: R ∧
      adj d ≤ adj D + (15300 + 2 * Bappr 68) ∧ AMem W D.memory img' ∧ ImgWord img' 0x40 fp' ∧
      fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x900 ∧ Keep 0x60 fp.toNat img img' ∧
      CodesAt K D.state ∧ RunXQ Q accountProg sevm D t_0863_c8 o := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hIa := codes_access (K := K)
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · obtain ⟨D, y, fp', img', hD, hc, hm, hw, ha, hb, hk, hKD, run⟩ :=
      post_c7 hfork hCe hst hI hm hs hfp hqf h60 hlw hlw0 hsq hroom hW run
    exact ⟨D, y, fp', img', hD, by omega, hm, hw, ha, hb, hk, hKD, run⟩
  · awalk
    aextsize
    awalk
    ajump
    obtain ⟨D, y, fp', img', hD, hc, hm, hw, ha, hb, hk, hKD, run⟩ :=
      post_c7 hfork hCe hst hI hm hs hfp hqf h60 hlw hlw0 hsq hroom hW run
    exact ⟨D, y, fp', img', hD, by omega, hm, hw, ha, hb, hk, hKD, run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x7e2, `forceApprove` of the bounty to the TaskBoard. -/
theorem post_c5 {x bal q hh : B256} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hCe : Callees K Ct Cb Bbal Bappr Bb) (hst : sevm.isStatic = false) (hK : CodesAt K d.state)
    (hm : AMem W d.memory img)
    (hs : d.stack = x :: p :: boardW :: bal :: Sevm.dataWord sevm (Bytes.toB256 [68]) :: tokenW ::
      tokenLit :: (Bytes.toB256 [4] + opW sevm) :: hh :: Sevm.dataWord sevm (Bytes.toB256 [4]) ::
      Sevm.dataWord sevm (Bytes.toB256 [68]) :: [postSel])
    (hfp : ImgWord img 0x40 q) (h60 : 0x200 ≤ q.toNat) (hroom : q.toNat + 0x1000 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (run : RunXQ Q accountProg sevm d t_07e2_c5 o) :
    ∃ (D : Devm) (y fp' : B256) (img' : Bytes), D.stack = y :: p :: Bytes.toB256 [8, 106] :: tokenW ::
        boardW :: bal :: Sevm.dataWord sevm (Bytes.toB256 [68]) :: Bytes.toB256 [8, 198] :: tokenLit ::
        (Bytes.toB256 [4] + opW sevm) :: hh :: Sevm.dataWord sevm (Bytes.toB256 [4]) ::
        Sevm.dataWord sevm (Bytes.toB256 [68]) :: [postSel] ∧
      adj d ≤ adj D + (19200 + 3 * Bappr 68) ∧ AMem W D.memory img' ∧ ImgWord img' 0x40 fp' ∧
      q.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ q.toNat + 0xe00 ∧ Keep 0x60 q.toNat img img' ∧
      (∃ y, ImgWord img' q.toNat y ∧ y.toNat = 68 ∧
        img'.sliceD (q.toNat + 32) 4 0 = approveSel) ∧
      CodesAt K D.state ∧ RunXQ Q accountProg sevm D t_0863_c8 o := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hIa := codes_access (K := K)
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u128_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hfp]
  awalkS
  have h100 : q + Bytes.toB256 [100] - q = Bytes.toB256 [100] := by
    apply B256.toNat_inj
    have hq := B256.toNat_lt q
    simp only [B256.toNat_sub, B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow]
    omega
  rw [h100] at hs
  obtain ⟨imgP, hm, hP⟩ := amem_name hm
  have hkP : Keep 0x60 q.toNat img imgP := by rw [hP]; akeep
  have hlq := (show ImgWord imgP q.toNat _ from by rw [hP]; aword)
  have hselP : imgP.sliceD (q.toNat + 32) 4 0 = approveSel := by rw [hP]; asel
  clear hP
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q1, hs, hc, hI, hm, hq1, hq1_64⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq1
  rw [h100] at hlq
  have h68 : (Bytes.toB256 [100] + ~~~Bytes.toB256 [31]).toNat = 68 := by decide
  generalize Bytes.toB256 [100] + ~~~Bytes.toB256 [31] = lw at hlq h68
  have hselA : (Bytes.writeAt imgP 64 q1.toBytes).sliceD (q.toNat + 32) 4 0 = approveSel := by
    rw [sel_afterW (by omega)]; exact hselP
  awalk
  aread [ImgWord.read hlq]
  awalk
  have h' := vn_callK rfl hfork hCe.apprGas hCe.apprOut hI (hI _ hCe.token) hCe.tokenNd hst run hs hm
    (sel_at (by rtac) (by omega) hselA) (by rtac) (by simp only [litToNat]; omega)
  clear run hs hm
  obtain ⟨d, w, img1, hs, hc, hrd, hkeep, hm, hk1, hk2, run⟩ := h'
  have hK1 := codesAt_keep hCe.nonempty hI hkeep
  clear hkeep hI
  xextK tokenAdr
  simp only [litToNat, Nat.add_zero] at hk2
  have hfp1 : ImgWord img1 0x40 q1 := (hk2 (2 ^ 64)).imgWord (by aword) (by omega) (by omega)
  have hk1' : Keep 0x60 q.toNat img img1 :=
    hkP.trans ((show Keep 0x60 q.toNat imgP (Bytes.writeAt imgP 64 q1.toBytes) by akeep).trans
      ((hk2 q.toNat).mono (by omega) (le_refl _)))
  have hlw1 : ImgWord img1 q.toNat lw :=
    (hk2 (2 ^ 64)).imgWord (by aword; exact hlq) (by omega) (by omega)
  have hsel1 : img1.sliceD (q.toNat + 32) 4 0 = approveSel := by
    rw [Keep.sliceD (hk2 (2 ^ 64)) (by omega) (by omega)]; exact hselA
  clear hk1 hk2 hselA hselP
  obtain ⟨rd, hrd'⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  rw [hrd'] at hrd
  clear hIs
  have hIs := inv_and (inv_rd rd) (inv_codes K)
  have hI : d.returnData = rd ∧ CodesAt K d.state := ⟨hrd', hK1⟩
  clear hrd' hK1
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rdata_gas (inv_codes K) hm hs hI hrd hfp1 (by omega) (by omega) hW run)
  clear run hs hI hm hIs
  obtain ⟨d₁, d, h8, ⟨r, q2, img2, hs, hc, hrd2, hm, hq2w, hq2a, hq2b, hr, hk3⟩, run⟩ := h'
  have hIs := inv_codes K
  have hI := hrd2.2
  xcall
  rw [h68] at hg
  have hk : Keep 0x60 q.toNat img img2 := hk1'.trans (hk3.mono (le_refl _) (by omega))
  have hlw2 : ImgWord img2 q.toNat lw := hk3.imgWord hlw1 (by omega) (by omega)
  have hsel2 : img2.sliceD (q.toNat + 32) 4 0 = approveSel := by
    rw [Keep.sliceD hk3 (by omega) (by omega)]; exact hsel1
  clear hk1' hk3 hkP hsel1
  awalk
  abranch
  · obtain ⟨D, y, fp', img', hD, hc, hm, hw, ha, hb, hk', hKD, run⟩ :=
      post_c6 hfork hCe hst hI hm hs hq2w (by omega) (by omega) hlw2 h68 hsel2 (by omega) hW run
    exact ⟨D, y, fp', img', hD, by acharge, hm, hw, by omega, by omega,
      hk.trans (hk'.mono (le_refl _) (by omega)),
      ⟨lw, hk'.imgWord hlw2 (by omega) (by omega), h68,
        by rw [Keep.sliceD hk' (by omega) (by omega)]; exact hsel2⟩, hKD, run⟩
  · awalk
    abranch
    · awalk
      ajump
      obtain ⟨D, y, fp', img', hD, hc, hm, hw, ha, hb, hk', hKD, run⟩ :=
        post_c6 hfork hCe hst hI hm hs hq2w (by omega) (by omega) hlw2 h68 hsel2 (by omega) hW run
      exact ⟨D, y, fp', img', hD, by acharge, hm, hw, by omega, by omega,
        hk.trans (hk'.mono (le_refl _) (by omega)),
        ⟨lw, hk'.imgWord hlw2 (by omega) (by omega), h68,
          by rw [Keep.sliceD hk' (by omega) (by omega)]; exact hsel2⟩, hKD, run⟩
    · awalk
      have h' := an_call rfl run hs hIs hI hm
        (fun hs hI hm run => decbool_gas hIs hI hm hs (by rtac) run)
      clear run hs hI hm
      obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
      xcall
      awalk
      ajump
      awalk
      ajump
      obtain ⟨D, y, fp', img', hD, hc, hm, hw, ha, hb, hk', hKD, run⟩ :=
        post_c6 hfork hCe hst hI hm hs hq2w (by omega) (by omega) hlw2 h68 hsel2 (by omega) hW run
      exact ⟨D, y, fp', img', hD, by acharge, hm, hw, by omega, by omega,
        hk.trans (hk'.mono (le_refl _) (by omega)),
        ⟨lw, hk'.imgWord hlw2 (by omega) (by omega), h68,
          by rw [Keep.sliceD hk' (by omega) (by omega)]; exact hsel2⟩, hKD, run⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x8be as its own entry (c54): three pops, then the outflow check. -/
theorem c54_gas {a1 a2 a3 x y t fp : B256} {S : List B256} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
    (hK : CodesAt K d.state)
    (hm : AMem W d.memory img) (hs : d.stack = a1 :: a2 :: a3 :: x :: y :: t :: S)
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 64 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_08be_c54 o) :
    ∃ D, o = .returned D ∧ ∃ (q : B256) (img' : Bytes), D.stack = S ∧
      adj d ≤ adj D + (3500 + Bbal 36) ∧ AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧
      fp.toNat ≤ q.toNat ∧ q.toNat ≤ fp.toNat + 32 ∧ Keep 0x60 fp.toNat img img' ∧
      CodesAt K D.state := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hg : adj d = adj d + 0 := rfl
  awalk
  ajump
  obtain ⟨D, rfl, q, img', hD, hc, hm, hw, ha, hb, hk, hKD⟩ :=
    outflow_gas hfork hCe hI hm hs hfp h60 hroom hW run
  exact ⟨D, rfl, q, img', hD, by omega, hm, hw, ha, hb, hk, hKD⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x8b7, the second `forceApprove`'s check and retry, then the outflow check. -/
theorem post_c10 {k1 k2 q1 bal c r fp lw s1 s2 s3 s4 s5 : B256} {R : List B256} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
    (hst : sevm.isStatic = false) (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = k1 :: k2 :: tokenLit :: q1 :: boardW :: bal :: c :: Bytes.toB256 [8, 198] :: r ::
      s1 :: s2 :: s3 :: s4 :: s5 :: R)
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ q1.toNat) (hqf : q1.toNat + 0x80 ≤ fp.toNat)
    (hlq : ImgWord img q1.toNat lw) (hlw0 : lw.toNat = 68)
    (hsq : img.sliceD (q1.toNat + 32) 4 0 = approveSel)
    (hroom : fp.toNat + 0xa00 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_08b7_c10 o) :
    ∃ (D : Devm) (fp' : B256) (img' : Bytes), D.stack = r :: s1 :: s2 :: s3 :: s4 :: s5 :: R ∧
      adj d ≤ adj D + (16200 + 2 * Bappr 68 + Bbal 36) ∧ AMem W D.memory img' ∧
      ImgWord img' 0x40 fp' ∧
      fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x900 ∧ Keep 0x60 fp.toNat img img' ∧
      CodesAt K D.state ∧ RunXQ Q accountProg sevm D t_08c6_c10 o := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => outflow_gas hfork hCe hI hm hs hfp (by omega) (by omega) hW run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp1, img1, hs, hc, hm, hf1w, hf1a, hf1b, hk1, hK1⟩, run⟩ := h'
    have hI := hK1
    clear hK1
    xcall
    exact ⟨d, fp1, img1, hs, by acharge, hm, hf1w, hf1a, by omega, hk1, hI, run⟩
  · awalk
    aread [ImgWord.read hfp]
    awalkS
    obtain ⟨imgP, hm, hP⟩ := amem_name hm
    have hkP : Keep 0x60 fp.toNat img imgP := by rw [hP]; akeep
    have hlf := (show ImgWord imgP fp.toNat _ from by rw [hP]; aword)
    have hlqP : ImgWord imgP q1.toNat lw := by rw [hP]; aword; exact hlq
    have hself : imgP.sliceD (fp.toNat + 32) 4 0 = approveSel := by rw [hP]; asel
    have hsqP : imgP.sliceD (q1.toNat + 32) 4 0 = approveSel := by rw [hP]; asel; exact hsq
    clear hP
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp1, hs, hc, hI, hm, hq1, hq1_64⟩, run⟩ := h'
    xcall
    simp only [litToNat] at hq1
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => optret_gas hfork hCe.apprGas hCe.apprOut hCe.nonempty hCe.token
        hCe.tokenNd hst hI token_mask'' hm hs (by aword) (by omega)
        (by aword; exact hlf) (by simp only [litToNat]; omega)
        (selIs_of (by rtac) (by rw [sel_afterW (by rtac)]; exact hself)) (by omega) hW run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp2, img2, hs, hc, hm, hf2w, hf2a, hf2b, hk2, hK2⟩, run⟩ := h'
    have hI := hK2
    clear hK2
    xcall
    have hlq2 : ImgWord img2 q1.toNat lw := hk2.imgWord (by aword; exact hlqP) (by omega) (by omega)
    have hsq2 : img2.sliceD (q1.toNat + 32) 4 0 = approveSel := by
      rw [Keep.sliceD hk2 (by omega) (by omega), sel_afterW (by rtac)]; exact hsqP
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => optret_gas hfork hCe.apprGas hCe.apprOut hCe.nonempty hCe.token
        hCe.tokenNd hst hI token_mask'' hm hs hf2w (by omega)
        hlq2 (by omega) (selIs_of (by rtac) hsq2) (by omega) hW run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp3, img3, hs, hc, hm, hf3w, hf3a, hf3b, hk3, hK3⟩, run⟩ := h'
    have hI := hK3
    clear hK3
    xcall
    rw [hlw0] at hg
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => c54_gas hfork hCe hI hm hs hf3w (by omega) (by omega) hW run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨fp4, img4, hs, hc, hm, hf4w, hf4a, hf4b, hk4, hK4⟩, run⟩ := h'
    have hI := hK4
    clear hK4
    xcall
    refine ⟨d, fp4, img4, hs, by acharge, hm, hf4w, by omega, by omega, ?_, hI, run⟩
    refine hkP.trans ?_
    refine Keep.trans (show Keep 0x60 fp.toNat imgP (Bytes.writeAt imgP 64 fp1.toBytes) by akeep) ?_
    exact (hk2.mono (le_refl _) (by omega)).trans ((hk3.mono (le_refl _) (by omega)).trans
      (hk4.mono (le_refl _) (by omega)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x8b0, the second `forceApprove`'s result: the token's code check when `approve` returned
nothing, then 0x8b7. -/
theorem post_c9 {a b q1 bal c r fp lw s1 s2 s3 s4 s5 : B256} {R : List B256} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
    (hst : sevm.isStatic = false) (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = a :: tokenW :: b :: tokenLit :: q1 :: boardW :: bal :: c :: Bytes.toB256 [8, 198] ::
      r :: s1 :: s2 :: s3 :: s4 :: s5 :: R)
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ q1.toNat) (hqf : q1.toNat + 0x80 ≤ fp.toNat)
    (hlq : ImgWord img q1.toNat lw) (hlw0 : lw.toNat = 68)
    (hsq : img.sliceD (q1.toNat + 32) 4 0 = approveSel)
    (hroom : fp.toNat + 0xa00 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_08b0_c9 o) :
    ∃ (D : Devm) (fp' : B256) (img' : Bytes), D.stack = r :: s1 :: s2 :: s3 :: s4 :: s5 :: R ∧
      adj d ≤ adj D + (18900 + 2 * Bappr 68 + Bbal 36) ∧ AMem W D.memory img' ∧
      ImgWord img' 0x40 fp' ∧
      fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x900 ∧ Keep 0x60 fp.toNat img img' ∧
      CodesAt K D.state ∧ RunXQ Q accountProg sevm D t_08c6_c10 o := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hIa := codes_access (K := K)
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · obtain ⟨D, fp', img', hD, hc, hm, hw, ha, hb, hk, hKD, run⟩ :=
      post_c10 hfork hCe hst hI hm hs hfp h60 hqf hlq hlw0 hsq hroom hW run
    exact ⟨D, fp', img', hD, by omega, hm, hw, ha, hb, hk, hKD, run⟩
  · awalk
    aextsize
    awalk
    ajump
    obtain ⟨D, fp', img', hD, hc, hm, hw, ha, hb, hk, hKD, run⟩ :=
      post_c10 hfork hCe hst hI hm hs hfp h60 hqf hlq hlw0 hsq hroom hW run
    exact ⟨D, fp', img', hD, by omega, hm, hw, ha, hb, hk, hKD, run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x863, the TaskBoard call and the second `forceApprove`'s first `approve(board, 0)`. -/
theorem post_c8 {y bal q hh lw : B256} {L : Nat} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hCe : Callees K Ct Cb Bbal Bappr Bb)
    (hst : sevm.isStatic = false) (hK : CodesAt K d.state) (hm : AMem W d.memory img)
    (hs : d.stack = y :: p :: Bytes.toB256 [8, 106] :: tokenW :: boardW :: bal ::
      Sevm.dataWord sevm (Bytes.toB256 [68]) :: Bytes.toB256 [8, 198] :: tokenLit ::
      (Bytes.toB256 [4] + opW sevm) :: hh :: Sevm.dataWord sevm (Bytes.toB256 [4]) ::
      Sevm.dataWord sevm (Bytes.toB256 [68]) :: [postSel])
    (hfp : ImgWord img 0x40 q) (hp : p.toNat = 0x120) (hlw : ImgWord img 0x120 lw)
    (hlw0 : lw.toNat = 0xa4 + (L + 31) / 32 * 32) (hsb : img.sliceD 0x140 4 0 = boardPostSel)
    (hof : ImgWord img 0x1a4 (Bytes.toB256 [128]))
    (hq : 0x200 + (L + 31) / 32 * 32 ≤ q.toNat)
    (hroom : q.toNat + 0x2000 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_0863_c8 o) :
    ∃ (D : Devm) (r fp' : B256) (img' : Bytes), D.stack = [r, Bytes.toB256 [4] + opW sevm, hh,
        Sevm.dataWord sevm (Bytes.toB256 [4]), Sevm.dataWord sevm (Bytes.toB256 [68]), postSel] ∧
      adj d ≤ adj D + (27000 + 3 * Bappr 68 + Bbal 36 + Bb lw.toNat) ∧ AMem W D.memory img' ∧
      ImgWord img' 0x40 fp' ∧ q.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ q.toNat + 0x1200 ∧
      r.toNat ≤ q.toNat ∧ Keep 0x60 q.toNat img img' ∧ CodesAt K D.state ∧
      RunXQ Q accountProg sevm D t_08c6_c10 o := by
  have hIs := inv_codes K
  have hI := hK
  clear hK
  have hIa := codes_access (K := K)
  have hg : adj d = adj d + 0 := rfl
  have hDb : BoardPostData (img.sliceD (p.toNat + 32) lw.toNat 0) := by
    refine ⟨by rw [hp]; exact selIs_of (by omega) hsb, ?_⟩
    rw [hp, sliceD_sliceD _ (by omega)]
    exact hof
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => fcall_gas hfork hCe.postGas hCe.postOut hCe.nonempty hCe.board
      hCe.boardNd hst hI rfl hm hs hfp (by omega) (by rw [hp]; exact hlw)
      (by omega) hDb (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨r, q1, img1, hs, hc, hm, hq1w, hq1a, hq1b, hr, hk1, hK1⟩, run⟩ := h'
  have hI := hK1
  clear hK1 hDb
  xcall
  awalk
  aread [ImgWord.read hq1w]
  awalkS
  obtain ⟨imgP, hm, hP⟩ := amem_name hm
  have hkP : Keep 0x60 q1.toNat img1 imgP := by rw [hP]; akeep
  have hlq : ImgWord imgP q1.toNat (Bytes.toB256 [68]) := by rw [hP]; aword
  have hselP : imgP.sliceD (q1.toNat + 32) 4 0 = approveSel := by rw [hP]; asel
  clear hP
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q2, hs, hc, hI, hm, hq2, hq2_64⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq2
  have hselA : (Bytes.writeAt imgP 64 q2.toBytes).sliceD (q1.toNat + 32) 4 0 = approveSel := by
    rw [sel_afterW (by omega)]; exact hselP
  awalk
  aread [ImgWord.read hlq]
  awalk
  have h' := vn_callK rfl hfork hCe.apprGas hCe.apprOut hI (hI _ hCe.token) hCe.tokenNd hst run hs hm
    (sel_at (by rtac) (by rtac) hselA) (by rtac) (by simp only [litToNat]; omega)
  clear run hs hm
  obtain ⟨d, w, img2, hs, hc, hrd, hkeep, hm, hk2a, hk2, run⟩ := h'
  have hK2 := codesAt_keep hCe.nonempty hI hkeep
  clear hkeep hI
  xextK tokenAdr
  simp only [litToNat, Nat.add_zero] at hk2
  have hfp2 : ImgWord img2 0x40 q2 := (hk2 (2 ^ 64)).imgWord (by aword) (by omega) (by omega)
  have hk2' : Keep 0x60 q1.toNat img1 img2 :=
    hkP.trans ((show Keep 0x60 q1.toNat imgP (Bytes.writeAt imgP 64 q2.toBytes) by akeep).trans
      ((hk2 q1.toNat).mono (by omega) (le_refl _)))
  have hk2'' : ImgWord img2 q1.toNat (Bytes.toB256 [68]) :=
    (hk2 (2 ^ 64)).imgWord (by aword; exact hlq) (by omega) (by omega)
  have hsel2 : img2.sliceD (q1.toNat + 32) 4 0 = approveSel := by
    rw [Keep.sliceD (hk2 (2 ^ 64)) (by omega) (by omega)]; exact hselA
  clear hk2a hk2 hselA hselP
  obtain ⟨rd, hrd'⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  rw [hrd'] at hrd
  clear hIs
  have hIs := inv_and (inv_rd rd) (inv_codes K)
  have hI : d.returnData = rd ∧ CodesAt K d.state := ⟨hrd', hK2⟩
  clear hrd' hK2
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => rdata_gas (inv_codes K) hm hs hI hrd hfp2 (by omega) (by omega) hW run)
  clear run hs hI hm hIs
  obtain ⟨d₁, d, h8, ⟨r3, q3, img3, hs, hc, hrd3, hm, hq3w, hq3a, hq3b, hr3, hk3⟩, run⟩ := h'
  have hIs := inv_codes K
  have hI := hrd3.2
  xcall
  have hk : Keep 0x60 q1.toNat img1 img3 := hk2'.trans (hk3.mono (le_refl _) (by omega))
  have hlq3 : ImgWord img3 q1.toNat (Bytes.toB256 [68]) :=
    hk3.imgWord (hk2'' ) (by omega) (by omega)
  have hsel3 : img3.sliceD (q1.toNat + 32) 4 0 = approveSel := by
    rw [Keep.sliceD hk3 (by omega) (by omega)]; exact hsel2
  clear hk3 hk2' hsel2
  awalk
  abranch
  · obtain ⟨D, fp', img', hD, hc, hm, hw, ha, hb, hk', hKD, run⟩ :=
      post_c9 hfork hCe hst hI hm hs hq3w (by omega) (by omega) hlq3 (by simp only [litToNat])
        hsel3 (by omega) hW run
    exact ⟨D, r, fp', img', hD, by acharge, hm, hw, by omega, by omega, hr,
      hk1.trans ((hk.mono (le_refl _) (by omega)).trans (hk'.mono (le_refl _) (by omega))), hKD,
      run⟩
  · awalk
    abranch
    · awalk
      ajump
      obtain ⟨D, fp', img', hD, hc, hm, hw, ha, hb, hk', hKD, run⟩ :=
        post_c9 hfork hCe hst hI hm hs hq3w (by omega) (by omega) hlq3 (by simp only [litToNat])
          hsel3 (by omega) hW run
      exact ⟨D, r, fp', img', hD, by acharge, hm, hw, by omega, by omega, hr,
        hk1.trans ((hk.mono (le_refl _) (by omega)).trans (hk'.mono (le_refl _) (by omega))), hKD,
        run⟩
    · awalk
      have h' := an_call rfl run hs hIs hI hm
        (fun hs hI hm run => decbool_gas hIs hI hm hs (by rtac) run)
      clear run hs hI hm
      obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
      xcall
      awalk
      ajump
      awalk
      ajump
      obtain ⟨D, fp', img', hD, hc, hm, hw, ha, hb, hk', hKD, run⟩ :=
        post_c9 hfork hCe hst hI hm hs hq3w (by omega) (by omega) hlq3 (by simp only [litToNat])
          hsel3 (by omega) hW run
      exact ⟨D, r, fp', img', hD, by acharge, hm, hw, by omega, by omega, hr,
        hk1.trans ((hk.mono (le_refl _) (by omega)).trans (hk'.mono (le_refl _) (by omega))), hKD,
        run⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x8c6, the TaskBoard's answer, the `posted` write, the log, the guard's reset and the
`RETURN`. -/
theorem post_end {r fp hh : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hm : AMem W d.memory img)
    (hs : d.stack = [r, Bytes.toB256 [4] + opW sevm, hh, Sevm.dataWord sevm (Bytes.toB256 [4]),
      Sevm.dataWord sevm (Bytes.toB256 [68]), postSel])
    (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hr : r.toNat ≤ fp.toNat)
    (hroom : fp.toNat + 0x40 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_08c6_c10 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + 49300 ∧ D.memory.size ≤ 32 * W := by
  have hIs := inv_true
  have hI : True := trivial
  have hIl : ∀ b k, True → (fun _ => True) (afterSload sevm b k) := fun _ _ _ => trivial
  have hIt : ∀ b k v, True → (fun _ => True) (afterSstore sevm b k v) := fun _ _ _ _ => trivial
  have hIg : ∀ (b : Devm) g, True → (fun _ => True) (b.addLog g) := fun _ _ _ => trivial
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  abz
  repeat (first | astep0 | astore | asload | asstore | akeccak | abz)
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u128_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  apeel
  rw [show List.sliceD img 64 32 0 = fp.toBytes from hfp, B256.toB256_toBytes] at hs
  repeat (first | astep0 | astore)
  alog4
  awalk
  asstore
  awalk
  apeel
  rw [show List.sliceD img 64 32 0 = fp.toBytes from hfp, B256.toB256_toBytes] at hs
  awalk
  astore
  obtain ⟨D, rfl, hD, hsz⟩ := an_return run hs hm (by rtac)
  exact ⟨D, rfl, by acharge, hsz⟩

/-- The post's own work, outside `_verify` and the calls: a constant plus nine per 32-byte word of
the brief URI. Each of the nine external calls on the path is charged at most the cold access
(2,600); the callees are not delegations, so no delegation access is charged. -/
def postW (L : Nat) : Nat := 192045 + 9 * ((L + 31) / 32)

/-- The token's and TaskBoard's gas over the post's calls: two `balanceOf` (36 bytes of input),
two `forceApprove`, each up to three 68-byte `approve` messages, and the TaskBoard's `post`
(`4 + 0xa0` bytes plus the brief URI in whole words). -/
def postB (Bbal Bappr Bb : Nat → Nat) (L : Nat) : Nat :=
  6 * Bappr 68 + 2 * Bbal 36 + Bb (0xa4 + (L + 31) / 32 * 32)

/-- The post's memory window: 18,080 bytes plus the brief URI in whole words. -/
def postMem (L : Nat) : Nat := 0x46a0 + (L + 31) / 32 * 32

set_option maxHeartbeats 4000000 in
/-- `postTask`, from the dispatcher to `RETURN`: a successful post spends at most its own work,
`_verify`'s charges, the verifier's `gasMax` and the token's and TaskBoard's gas, and ends with at
most `postMem L` bytes of memory. The callees are pinned by `Callees`: the world's code at the
token and the TaskBoard, and a gas and output budget for each selector the post sends them. -/
theorem postTask_gasQ {L : Nat} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray}
    {Bbal Bappr Bb : Nat → Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hL32 : L < 2 ^ 32)
    (hCe : Callees K Ct Cb Bbal Bappr Bb) (hK : CodesAt K d.state)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (postW L + verifyW + gasMax + postB Bbal Bappr Bb L) ∧
      D.memory.size ≤ postMem L := by
  have hW : 32 * (565 + (L + 31) / 32) < 2 ^ 64 := by omega
  have hm : AMem (565 + (L + 31) / 32) d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    post_dispatch (inv_vk K) ⟨⟨hr, hV⟩, hK⟩ hm hs hsel (by omega) run
  obtain ⟨d2, fl, w2, w', k4, w3, e, img2, fp2, hs2, hc2, hI2, hm2, hf2, hf20, run⟩ :=
    post_head hfork hI1 hm1 hs1 (by aword) hW (by omega) run
  obtain ⟨d3, fl3, a, b, c, k3, hs3, hc3, hI3, hm3, run⟩ := post_c1 hfork hI2 hm2 hs2 run
  obtain ⟨d4, fl4, hs4, hc4, hI4, hm4, run⟩ := post_c2 hI3 hm3 hs3 run
  obtain ⟨d5, x1, x2, x3, hs5, hc5, hI5, hm5, run⟩ := post_c3 hfork hI4 hm4 hs4 run
  obtain ⟨d6, p, hh, lw, img6, q6, hs6, hc6, hm6, hf6, hq6a, hq6b, hp, hlw, hlw0, hsb6, hof6, hK6,
      run⟩ :=
    post_c4a hfork hpre hVnp hCe.nonempty hI5 hm5 hs5 hf2 hf20 hW hL hL32 (by omega) run
  obtain ⟨d7, x, bal, q7, img7, hs7, hc7, hm7, hf7, hq7a, hq7b, hk7, hK7, hst, run⟩ :=
    post_c4b hfork hCe hK6 hm6 hs6 hf6 hq6a hq6b hp hlw hlw0 hW (by omega) run
  obtain ⟨d8, y, q8, img8, hs8, hc8, hm8, hf8, hq8a, hq8b, hk8, -, hK8, run⟩ :=
    post_c5 hfork hCe hst hK7 hm7 hs7 hf7 (by omega) (by omega) hW run
  have hlw8 : ImgWord img8 0x120 lw :=
    hk8.imgWord (hk7.imgWord hlw (by omega) (by omega)) (by omega) (by omega)
  have hsb8 : img8.sliceD 0x140 4 0 = boardPostSel := by
    rw [Keep.sliceD hk8 (by omega) (by omega), Keep.sliceD hk7 (by omega) (by omega)]
    exact hsb6
  obtain ⟨d9, r, q9, img9, hs9, hc9, hm9, hf9, hq9a, hq9b, hr9, hk9, -, run⟩ :=
    post_c8 hfork hCe hst hK8 hm8 hs8 hf8 hp hlw8 hlw0 hsb8
      (hk8.imgWord (hk7.imgWord hof6 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega) hW run
  obtain ⟨D, rfl, hcD, hsz⟩ :=
    post_end hfork hm9 hs9 hf9 (by omega) (by omega) (by omega) hW run
  refine ⟨D, rfl, ?_, by unfold postMem; omega⟩
  rw [hlw0] at hc9
  unfold postW postB
  generalize gasMax = G at hc6 ⊢
  generalize verifyW = V at hc6 ⊢
  generalize Bappr 68 = t68 at hc7 hc8 hc9 ⊢
  generalize Bbal 36 = t36 at hc7 hc8 hc9 ⊢
  generalize Bb (0xa4 + (L + 31) / 32 * 32) = bb at hc9 ⊢
  omega

/-- `postTask_gasQ` over a plain `RunX`: the statement Claims.lean pins. -/
theorem postTask_gas {L : Nat} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray}
    {Bbal Bappr Bb : Nat → Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hL32 : L < 2 ^ 32)
    (hCe : Callees K Ct Cb Bbal Bappr Bb) (hK : CodesAt K d.state)
    (run : RunX accountProg sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (postW L + verifyW + gasMax + postB Bbal Bappr Bb L) ∧
      D.memory.size ≤ postMem L :=
  postTask_gasQ hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hK run.toQ

end Tail

end Blanc.Lift.BrainChain.SlhAcct
