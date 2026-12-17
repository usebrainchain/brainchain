import Blanc.Lift.BrainChain.SlhCallee.BrdCall

/-!
# The board's `safeTransferFrom` and event encoder

`post` pulls the reward from the caller with OpenZeppelin's `safeTransferFrom`: function 140 lays
`transferFrom(from, to, value)` at the free pointer, function 155 (`functionCall`) calls the token,
copies its return data and hands it to function 154 (`verifyCallResultFromTarget`) and the `bool`
decoder 153. Function 125 lays the brief's URI out for the `TaskPosted` event. Each is walked from its bytes; the token's own frame is priced by its proved budget,
100 for the access because the board's first `balanceOf` already warmed the token.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct
  Blanc.Lift.BrainChain.SlhBrdLift

variable {sevm : Sevm} {d : Devm} {o : OutE} {I : Devm → Prop} {img : Bytes}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x3f8d, the `bool` decoder: reads the word at `x`, reverts unless it is 0 or 1. -/
theorem brd_f153 {x t : B256} {X : List B256} {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = x :: t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (hx : x.toNat + 32 ≤ 32 * W) (ho : d.output = [])
    (run : RunE brdProg sevm d t_3f8d_c153 o) :
    Goal (adj d) (200 + memW W) 100 (fun D => D.stack = Bytes.toB256 (img.sliceD x.toNat 32 0) :: X ∧
      adj d ≤ adj D + 43 ∧ I D ∧ AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cbranch
  · have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · cstop
    · exact ⟨hs, by omega, hI, hm, ho⟩
  · cwalkm
    cout

set_option hygiene false in
/-- A function's `RET` to the return address `t` it was handed (`hj`). -/
macro "cretj" : tactic => `(tactic| (
  have h' := ec_ret hIs hI hm ho run hs hj
  clear run hs hI hm ho
  rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
  · cstop
  · exact ⟨hs, by omega, hI, hm, ho⟩))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x441e, `verifyCallResultFromTarget`: hands the return data `P` back after a call that
succeeded with data, or with none to an address that has code; reverts otherwise, bubbling a failed
call's data (at most 100 bytes). -/
theorem brd_f154 {T w P t len : B256} {X : List B256} {W : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hj : jumpable sevm.code t.toNat = true) (hX : X.length ≤ 1000)
    (hs : d.stack = T :: w :: P :: t :: X) (hIs : InvC I) (hI : I d)
    (hwarm : ∀ b, I b → T.toAdr ∈ b.accessedAddresses)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (hfp : ImgWord img P.toNat len) (hlen : len.toNat ≤ 100) (hPs : P.toNat ≤ 0x400)
    (hPW : P.toNat + 0x40 + len.toNat ≤ 32 * W) (hW : 2 ≤ W)
    (run : RunE brdProg sevm d t_441e_c154 o) :
    Goal (adj d) (3000 + memW W) 100 (fun D => D.stack = P :: X ∧ adj d ≤ adj D + 300 ∧ I D ∧
      AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalk
      cout
    · cwalkm
      cout
  · cwalk
    cbranch
    · cwalk
      cbranch
      · cwalk
        cretj
      · cwalkm
        cout
    · cwalk
      cextw
      cwalk
      cjump
      dsimp only at run
      cwalk
      cbranch
      · cwalk
        cretj
      · cwalkm
        cout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The end of `functionCall` from 0x43c1: `verifyCallResultFromTarget` on the return data `P`, then
the optional `bool` it carries. -/
theorem brd_t43c1 {w P TLm t len : B256} {X : List B256} {W : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hj : jumpable sevm.code t.toNat = true) (hX : X.length ≤ 990)
    (hs : d.stack = w :: P :: Bytes.toB256 [0x43, 0xc7] :: TLm :: t :: X)
    (hIs : InvC I) (hI : I d) (hwarm : ∀ b, I b → TLm.toAdr ∈ b.accessedAddresses)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (hP : ImgWord img P.toNat len) (hlen : len.toNat ≤ 100) (hPs : P.toNat ≤ 0x400)
    (hPW : P.toNat + 0x40 + len.toNat ≤ 32 * W) (hW : 2 ≤ W)
    (run : RunE brdProg sevm d t_43c1_c104 o) :
    Goal (adj d) (3500 + memW W) 100 (fun D => D.stack = X ∧ adj d ≤ adj D + 510 ∧ I D ∧
      AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  ccallp brd_f154 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hwarm hm ho hP hlen hPs
    hPW hW run
  have hfp := hP
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalk
      cretj
    · cwalkm
      cout
  · cwalk
    cbranch
    · cwalk
      ccallp brd_f153 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by awtac) ho run
      cwalk
      cjump
      dsimp only at run
      cwalk
      cbranch
      · cwalk
        cretj
      · cwalkm
        cout
    · cwalkm
      cout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x436d, `functionCall(target, data)` as `safeTransferFrom` uses it: calls the token with the
`transferFrom` the caller laid at 0x200 (warm: 100 plus the token's 35,037), copies the return data
(at most 100 bytes) after the free pointer, and checks it. -/
theorem brd_f155 {TL t : B256} {X : List B256} {W p : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hst : sevm.isStatic = false) (htgt : sevm.currentTarget = boardAdr)
    (hT : (TL &&& Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]).toAdr =
      tokenAdr)
    (hj : jumpable sevm.code t.toNat = true) (hX : X.length ≤ 990)
    (hs : d.stack = TL :: Bytes.toB256 [2, 0] :: t :: X)
    (hI : ((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses)
    (hm : AMem W d.memory img) (hW : 30 ≤ W) (ho : d.output = [])
    (hfp : ImgWord img 64 (Bytes.toB256 [2, 0xa0])) (hlen : ImgWord img 0x200 (Bytes.toB256 [0x64]))
    (hsel : img.sliceD 0x220 4 0 = transferFromSel) (hz6 : ImgWord img 96 0)
    (run : RunE brdProg sevm d t_436d_c155 o) :
    Goal (adj d) (40000 + memW W) 100 (fun D => D.stack = X ∧ adj d ≤ adj D + 35939 ∧
      (((AccS sevm brdK [0] D ∧ ValS sevm [] D) ∧ Psi sevm D ≤ p) ∧
        tokenAdr ∈ D.accessedAddresses) ∧
      (∃ img' F, AMem W D.memory img' ∧ ImgWord img' 64 F ∧ (0x2a0 ≤ F.toNat ∧ F.toNat ≤ 0x340) ∧
        ImgWord img' 96 0) ∧
      D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  have hIs : InvC fun d : Devm => ((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses :=
    invC_and (invC_and (invC_accS_valS [0]) (invC_le (fun x y h => potFn_psi.sameC x y h) p))
      (invC_warmA tokenAdr)
  cwalkB
  try simp only [ImgWord.read hlen] at hs
  cwalkB
  cgas
  have h' := bs_tf hT hfork hst htgt ⟨hI.1.1.1, hI.1.2⟩ hm ho run hs (by croom) (by decide +kernel)
    (by rw [show (Bytes.toB256 [32] + Bytes.toB256 [2, 0]).toNat = 0x220 by decide +kernel]
        exact hsel) (by awtac) (by awtac)
  have hac := accessCost_warm (sevm := sevm) hI.2
  clear run hs hm ho
  rcases h' with hx | hx | ⟨d, w, img1, hs, hc, hr, hI1, hwt, hm, ho, -, hk2, run⟩
  · cstop
  · exact goal_nonord hx
  rw [hac] at hc
  clear hac
  cfin
  have hfp1 := imgWord_keep (hk2 0x400) hfp (by omega)
  have hz61 := imgWord_keep (hk2 0x400) hz6 (by omega)
  clear hfp hz6 hk2 hlen hsel hI
  have hfp := hfp1
  have hz6 := hz61
  clear hfp1 hz61
  obtain ⟨R2, hR⟩ : ∃ R2, d.returnData = R2 := ⟨_, rfl⟩
  rw [hR] at hr
  have hI : (((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses) ∧ d.returnData = R2 := ⟨⟨⟨⟨hI1.1, valS_nil d⟩, hI1.2⟩, hwt⟩, hR⟩
  clear hI1 hwt hR
  have hIsJ := hIs
  have hIs := invC_and hIsJ (invC_rd R2)
  have hR1 : R2.length.toB256.toNat = R2.length := B256.toNat_toB256_of_lt (by omega)
  crds
  cwalkB
  cbranch
  · crds
    cwalkB
    cbranch
    · cwalkB
      ccallq brd_f142 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
      iterate 2 cstepB
      cstore
      crds
      cwalkB
      crdc
      have hT' := hT
      simp only [litToNat, mask160_and'] at hT'
      refine goal_cont hg (brd_t43c1 hfork hcode hj (by omega) hs hIs hI
        (fun b hb => by rw [hT']; exact hb.1.2) hm ho ?_ (by rw [hR1]; omega) (by decide +kernel)
        (by simp only [litToNat, hR1]; omega) (by omega) run) (by omega) ?_
      · unfold ImgWord
        simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self,
          B256.length_toBytes]
      · intro D hD
        refine ⟨hD.1, by omega, hD.2.2.1.1, ⟨_, _, hD.2.2.2.1, ?_, fp_rd hr, ?_⟩, hD.2.2.2.2⟩
        · unfold ImgWord
          simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self,
            B256.length_toBytes]
        · unfold ImgWord
          simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self,
            B256.length_toBytes]
          exact hz6
    · exact (gt_small hr (by decide +kernel) hw).elim
  · cwalkB
    cjump
    dsimp only at run
    refine goal_cont hg (brd_t43c1 (len := 0) hfork hcode hj (by omega) hs hIs hI
      (fun b hb => by rw [hT]; exact hb.1.2) hm ho
      (by rw [show (Bytes.toB256 [96]).toNat = 96 by decide +kernel]; exact hz6)
      (by decide +kernel) (by decide +kernel)
      (by have : (0 : B256).toNat = 0 := by decide +kernel
          simp only [litToNat]; omega) (by omega) run)
      (by omega) ?_
    intro D hD
    exact ⟨hD.1, by omega, hD.2.2.1.1, ⟨_, _, hD.2.2.2.1, hfp, by decide +kernel, hz6⟩,
      hD.2.2.2.2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x424a, `safeTransferFrom(token, from, to, value)`: encodes `transferFrom` at the free pointer
0x200, calls the token through `functionCall`. -/
theorem brd_f140 {TL cl th amt t : B256} {X : List B256} {W p : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hst : sevm.isStatic = false) (htgt : sevm.currentTarget = boardAdr)
    (hT : (TL &&& Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]).toAdr =
      tokenAdr)
    (hj : jumpable sevm.code t.toNat = true) (hX : X.length ≤ 980)
    (hs : d.stack = TL :: cl :: th :: amt :: t :: X)
    (hI : ((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses)
    (hm : AMem W d.memory img) (hW : 30 ≤ W) (ho : d.output = [])
    (hfp : ImgWord img 64 (Bytes.toB256 [2, 0])) (hz6 : ImgWord img 96 0)
    (run : RunE brdProg sevm d t_424a_c140 o) :
    Goal (adj d) (41000 + memW W) 100 (fun D => D.stack = X ∧ adj d ≤ adj D + 36195 ∧
      (((AccS sevm brdK [0] D ∧ ValS sevm [] D) ∧ Psi sevm D ≤ p) ∧
        tokenAdr ∈ D.accessedAddresses) ∧
      (∃ img' F, AMem W D.memory img' ∧ ImgWord img' 64 F ∧ (0x2a0 ≤ F.toNat ∧ F.toNat ≤ 0x340) ∧
        ImgWord img' 96 0) ∧
      D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  have hIs : InvC fun d : Devm => ((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses :=
    invC_and (invC_and (invC_accS_valS [0]) (invC_le (fun x y h => potFn_psi.sameC x y h) p))
      (invC_warmA tokenAdr)
  cwalkm
  ccallp brd_f142 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
  cwalk
  ccallp brd_f155 hfork hcode hst htgt hT (jt (by decide +kernel)) (by simp; omega) hs hI hm hW ho
    (by unfold ImgWord
        simp (disch := rtac) only [litToNat, rd_self]
        congr 1)
    (by unfold ImgWord
        simp (disch := rtac) only [litToNat, rd_afterW, rd_self])
    (by asel)
    (by unfold ImgWord
        simp (disch := rtac) only [litToNat, rd_before, rd_afterW]
        exact hz6) run
  obtain ⟨img2, F2, hm, hfp2, hF2, hz62⟩ := hm
  cwalk
  have h' := ec_ret hIs hI hm ho run hs hj
  clear run hs hI hm ho
  rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
  · cstop
  · exact ⟨hs, by omega, hI, ⟨img2, F2, hm, hfp2, hF2, hz62⟩, ho⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 0x301e, the `string calldata` encoder: writes the length `L` at `P`, the `L` bytes at `x` of the
call data after it, a zero word after those, and hands back the end rounded up to a word. -/
theorem brd_f125 {x L P t : B256} {X : List B256} {W : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hj : jumpable sevm.code t.toNat = true) (hX : X.length ≤ 1000)
    (hs : d.stack = x :: L :: P :: t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (hP : P.toNat ≤ 0x400) (hL : L.toNat ≤ 2 ^ 64) (hPW : P.toNat + L.toNat + 0x40 ≤ 32 * W)
    (run : RunE brdProg sevm d t_301e_c125 o) :
    Goal (adj d) (200 + 3 * ((L.toNat + 31) / 32) + memW W) 100 (fun D => ∃ e img',
      D.stack = e :: X ∧ e.toNat = P.toNat + 0x20 + (L.toNat + 31) / 32 * 32 ∧
      adj d ≤ adj D + (89 + 3 * ((L.toNat + 31) / 32)) ∧ I D ∧ AMem W D.memory img' ∧
      Keep 0 P.toNat img img' ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalkm
  have h' := es_calldatacopy hIs hI hm ho run hs (by awtac)
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, run⟩
  · exact goal_stop hg hx (by simp only [ceilDiv_eq] at *; omega)
  cfin
  cwalkm
  have h' := ec_ret hIs hI hm ho run hs hj
  clear run hs hI hm ho
  rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
  · cstop
  refine ⟨_, _, hs, ?_, by omega, hI, hm, ?_, ho⟩
  · simp (disch := omega) only [B256.toNat_add, not31_and_toNat, litToNat, Jaune.Nat.lo,
      Nat.reducePow, Nat.mod_eq_of_lt]
    omega
  · refine Keep.write (Keep.write (Keep.write (Keep.refl _ _ _) (.inl (le_refl _))) (.inl ?_))
      (.inl ?_)
    · simp (disch := omega) only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow,
        Nat.mod_eq_of_lt]
      omega
    · simp (disch := omega) only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow,
        Nat.mod_eq_of_lt]
      omega

end Blanc.Lift.BrainChain.SlhCallee
