import Blanc.Lift.BrainChain.SlhCallee.BrdTf

/-!
# The end of the board's `post`

From the first `balanceOf` to the frame's `RETURN`: the reward pulled in with `safeTransferFrom`
between two balance reads, then the balance check, the `TaskPosted` event with
the brief's URI, the guard's release and the returned task id. The free pointer `F` is whatever the
`safeTransferFrom` before left, between 0x2a0 and 0x340; the URI's length `L` prices the copy and the
log. The last store is the binding stop: a frame left with 2,300 gas or less at the guard's release
fails there and keeps everything it was given.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct
  Blanc.Lift.BrainChain.SlhBrdLift

variable {sevm : Sevm} {d : Devm} {o : OutE} {I : Devm → Prop} {img : Bytes}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The board from 0x059b to its return**: at most `K0 + 8,429 + 259` per word of the URI, plus
memory. -/
theorem brd_s6 {a B W p K0 : Nat} {TLa b1 sp x amt dl L c1 F : B256}
    (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hst : sevm.isStatic = false)
    (htgt : sevm.currentTarget = boardAdr) (hTa : TLa.toAdr = tokenAdr)
    (hW : 40 ≤ W) (hL : L.toNat ≤ 2 ^ 64) (hWL : 0x420 + L.toNat ≤ 32 * W)
    (hB : K0 + 8429 + 259 * ((L.toNat + 31) / 32) + memW W ≤ B)
    (hs : d.stack = [TLa, Bytes.toB256 [32], b1, Bytes.toB256 [36], sp, x, amt, dl, L, c1,
      Bytes.toB256 []])
    (hI : ((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses)
    (hm : AMem W d.memory img) (hfp : ImgWord img 64 F) (hF : 0x2a0 ≤ F.toNat ∧ F.toNat ≤ 0x340)
    (hz6 : ImgWord img 96 0)
    (ho : d.output = []) (hg : a + p ≤ adj d + K0)
    (run : RunE brdProg sevm d t_059b_c4 o) : Goal a B 100 (fun _ => False) o := by
  have hbit : True := trivial
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  have hIs : InvC fun d : Devm => ((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses :=
    invC_and (invC_and (invC_accS_valS [0]) (invC_le (fun x y h => potFn_psi.sameC x y h) p))
      (invC_warmA tokenAdr)
  cwalkBm
  cgas
  have h' := bs_bal hTa hfork htgt ⟨hI.1.1.1, hI.1.2⟩ hm ho run hs (by croom) (by decide +kernel)
    (by asel) (by awtac) (by awtac)
  have hac := accessCost_warm (sevm := sevm) hI.2
  clear run hs hm ho
  rcases h' with hx | hx | ⟨d, w, img1, hs, hc, hr, hI1, hwt, hm, ho, hk1, -, run⟩
  · cstop
  · exact goal_nonord hx
  rw [hac] at hc
  clear hac
  cfin
  have hfp1 : ImgWord img1 64 F := imgWord_keep hk1 (by
    unfold ImgWord
    simp (disch := rtac) only [litToNat, rd_before, B256.length_toBytes]
    exact hfp) (by omega)
  have hz61 : ImgWord img1 96 0 := imgWord_keep hk1 (by
    unfold ImgWord
    simp (disch := rtac) only [litToNat, rd_before, B256.length_toBytes]
    exact hz6) (by omega)
  clear hfp hk1 hI hz6
  have hfp := hfp1
  have hz6 := hz61
  clear hfp1 hz61
  obtain ⟨R1, hR⟩ : ∃ R1, d.returnData = R1 := ⟨_, rfl⟩
  rw [hR] at hr
  have hI : (((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses) ∧ d.returnData = R1 := ⟨⟨⟨⟨hI1.1, valS_nil d⟩, hI1.2⟩, hwt⟩, hR⟩
  clear hI1 hwt hR
  have hIsJ := hIs
  have hIs := invC_and hIsJ (invC_rd R1)
  have hR1 : R1.length.toB256.toNat = R1.length := B256.toNat_toB256_of_lt (by omega)
  cwalkB
  cbranchTo
  · have hw0 := B256.eqCheck_eq_zero_iff.mp hw
    clear hw
    cwalkB
    cbranch
    · exact absurd hw hw0
    iterate 7 cstepB
    crds
    cwalkB
    cbranch
    · cwalkB
      ccallq brd_f142 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
      cforgetZ (F + Bytes.toB256 [32])
      cwalkB
      cbranch
      · cwalkB
        cjump
        dsimp only at run
        clear hIs
        have hIs := hIsJ
        replace hI := hI.1
        clear hR1 hr
        cwalkB
        ccallq brd_f141 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
        cwalkB
        cbranch
        · cwalkBm
          have h' := ec_call hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
            (fun hs hI hm ho run => brd_f125 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs
              hI hm ho (by awtac) hL (by awtac) run)
          clear run hs hI hm ho
          rcases h' with hx | ⟨ex, rfl, hf⟩ | ⟨d₁, d, hc1, ⟨e, img3, hs, he, hc, hI, hm, hk3, ho⟩, run⟩
          · cstop
          · refine goal_fineP hg ⟨_, rfl, hf⟩ ?_
            omega
          replace hg := acc_call hg hc1 hc
          clear hc1 hc
          have hfp3 : ImgWord img3 64 (F + Bytes.toB256 [32]) := imgWord_keep hk3 (by
            unfold ImgWord
            simp (disch := rtac) only [litToNat, rd_before]
            exact hfp) (by awtac)
          clear hk3 hfp
          have hfp := hfp3
          clear hfp3
          iterate 3 cstepB
          have hsz : (e - (F + Bytes.toB256 [32])).toNat = 0xa0 + (L.toNat + 31) / 32 * 32 := by
            rw [toNat_sub_le] <;>
            · simp (disch := omega) only [he, B256.toNat_add, litToNat, Jaune.Nat.lo,
                Nat.reducePow, Nat.mod_eq_of_lt]
              omega
          have h' := es_log3 hIs hI hm ho hst (fun b g h => h) run hs (by rw [hsz]; awtac)
          clear run hs hI hm ho
          rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, run⟩
          · exact goal_stopP hg hx (Nat.le_add_right _ _) (by rw [hsz]; omega)
          rw [hsz] at hc
          cfin
          rw [toB256_nil] at hs
          have h' := es_sstoreR (c0 := 100) (Φ' := fun _ => 0) ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
            hI.1 hm ho hfork hst run hs (by
              have := sstore_psi0_warm (sevm := sevm) (d := d) (Bytes.toB256 [1])
                (hI.1.1.1.2 0 (by simp))
              simpa using this) hg
          clear run hs hI hm ho
          rcases h' with hx | ⟨d, p', hs, hg, -, -, hm, ho, run⟩
          · exact goal_stopP (q := 100 + 2301) hg hx (by omega) (by omega)
          clear hIs
          have hIs : InvC fun _ : Devm => True := invC_true
          have hI : True := trivial
          cwalkBm
          cout
        · cwalkBm
          cout
      · cwalkB
        cout
    · cstepB
      crds
      cwalkB
      have hlt := lt32_of_gt hw (by omega)
      clear hw
      cjump
      cwalkB
      ccallq brd_f142 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
      cwalkB
      cbranch
      · have := ge32_of_slt hw
        rw [toNat_add_sub_self (by omega)] at this
        omega
      · cwalkB
        cout
  · iterate 3 cstepB
    crds
    cwalkB
    crdc
    crds
    cwalkB
    crevR

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The board from 0x052d to its return**: the first `balanceOf`, its decoding, the
`safeTransferFrom` and the rest (`brd_s6`); at most `K0 + 50,148 + 259` per word of the URI, plus
memory. -/
theorem brd_s5 {a B W p K0 : Nat} {u v sp x amt dl L c1 : B256}
    (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hst : sevm.isStatic = false)
    (htgt : sevm.currentTarget = boardAdr)
    (hW : 40 ≤ W) (hL : L.toNat ≤ 2 ^ 64) (hWL : 0x420 + L.toNat ≤ 32 * W)
    (hB : K0 + 50148 + 259 * ((L.toNat + 31) / 32) + memW W ≤ B)
    (hs : d.stack = [u, v, sp, x, amt, dl, L, c1, Bytes.toB256 []])
    (hI : (AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p)
    (hm : AMem W d.memory img) (hfp : ImgWord img 64 (Bytes.toB256 [1, 224]))
    (hz6 : ImgWord img 96 0)
    (ho : d.output = []) (hg : a + p ≤ adj d + K0)
    (run : RunE brdProg sevm d t_052d_c3 o) : Goal a B 100 (fun _ => False) o := by
  have hbit : True := trivial
  have hP := potFn_psi (sevm := sevm)
  cpack
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  iterate 5 cstepB
  iterate 4 cstepB
  cstore
  iterate 4 cstepB
  cstore
  cstepB
  obtain ⟨TL, hTL, hs⟩ := stack_gen hs
  have hT : (TL &&& Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]).toAdr =
      tokenAdr := by
    rw [hTL]; decide +kernel
  clear hTL
  iterate 13 cstepB
  cgas
  have h' := bs_bal hT hfork htgt ⟨hI.1.1, hI.2⟩ hm ho run hs (by croom) (by decide +kernel)
    (by asel) (by simp only [litToNat]; omega) (by simp only [litToNat]; omega)
  clear run hs hm ho
  rcases h' with hx | hx | ⟨d, w, img1, hs, hc, hr, hI1, hwt, hm, ho, hk1, -, run⟩
  · cstop
  · exact goal_nonord hx
  replace hg := acc_tok hg hc (Nat.add_le_add_right (SlhAcct.accessCost_le hfork _ _) _)
  clear hc
  replace hg := acc_fold hg
  simp only [Nat.reduceAdd] at hg
  have hfp1 : ImgWord img1 64 (Bytes.toB256 [1, 224]) := by
    unfold ImgWord
    rw [Keep.sliceD hk1 (by omega) (by simp only [litToNat]; omega)]
    simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self,
      B256.length_toBytes]
    exact hfp
  have hz61 : ImgWord img1 96 0 := imgWord_keep hk1 (by
    unfold ImgWord
    simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, B256.length_toBytes]
    exact hz6) (by simp only [litToNat]; omega)
  clear hfp hk1 hI hz6
  have hfp := hfp1
  have hz6 := hz61
  clear hfp1 hz61
  obtain ⟨R1, hR⟩ : ∃ R1, d.returnData = R1 := ⟨_, rfl⟩
  rw [hR] at hr
  have hI : (((AccS sevm brdK [0] d ∧ ValS sevm [] d) ∧ Psi sevm d ≤ p) ∧
      tokenAdr ∈ d.accessedAddresses) ∧ d.returnData = R1 := ⟨⟨⟨⟨hI1.1, valS_nil d⟩, hI1.2⟩, hwt⟩, hR⟩
  clear hI1 hwt hR
  have hIsJ := invC_and hIs (invC_warmA tokenAdr)
  have hIs := invC_and hIsJ (invC_rd R1)
  have hR1 : R1.length.toB256.toNat = R1.length := B256.toNat_toB256_of_lt (by omega)
  cwalkB
  cbranch
  · have hw0 := B256.eqCheck_eq_zero_iff.mp hw
    clear hw
    cwalkB
    cbranch
    · exact absurd hw hw0
    iterate 7 cstepB
    crds
    cwalkB
    cbranch
    · cwalkB
      ccallq brd_f142 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
      cforgetZ (Bytes.toB256 [2, 0])
      cwalkB
      cbranch
      · cwalkB
        cjump
        dsimp only at run
        clear hIs
        have hIs := hIsJ
        replace hI := hI.1
        clear hR1 hr
        cwalkB
        ccallp brd_f140 hfork hcode hst htgt hT (jt (by decide +kernel)) (by simp) hs hI hm
          (by omega) ho hfp hz6 run
        obtain ⟨img2, F, hm, hfp2, hF, hz62⟩ := hm
        clear hfp hz6
        have hTa := hT
        simp only [litToNat, mask160_and'] at hTa
        exact brd_s6 hfork hcode hst htgt hTa hW hL hWL (by omega) hs hI hm hfp2 hF hz62 ho hg run
      · cwalkB
        cout
    · cstepB
      crds
      cwalkB
      have hlt := lt32_of_gt hw (by omega)
      clear hw
      cjump
      cwalkB
      ccallq brd_f142 hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm (by omega) ho run
      cwalkB
      cbranch
      · have := ge32_of_slt hw
        rw [toNat_add_sub_self (by simp only [litToNat]; omega)] at this
        omega
      · cwalkB
        cout
  · iterate 3 cstepB
    crds
    cwalkB
    crdc
    crds
    cwalkB
    crevR

end Blanc.Lift.BrainChain.SlhCallee
