import Blanc.Lift.BrainChain.SlhAcct.PostKit

/-!
# `postTask`, charged

The walk of `postTask(Post p, Auth a)` through the account's certificate, from the dispatcher to
the final `RETURN`.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

/-- `postTask`'s selector, `0xd5eaea87`. -/
def postSel : B256 := Bytes.toB256 [0xd5, 0xea, 0xea, 0x87]


section Helpers

theorem gt_ne_zero {a b : B256} (h : B256.gtCheck a b ≠ 0) : b.toNat < a.toNat := by
  unfold B256.gtCheck at h
  split_ifs at h with h1
  · rw [gt_iff_lt, B256.lt_iff_toNat_lt_toNat] at h1
    exact h1
  · exact absurd rfl h

theorem sub_zero_toNat {a b : B256} (h : a - b = 0) : a.toNat = b.toNat := by
  have h1 := congrArg B256.toNat h
  have ha := B256.toNat_lt a
  have hb := B256.toNat_lt b
  rw [B256.toNat_sub, B256.toNat_zero] at h1
  simp only [Jaune.Nat.lo, Nat.reducePow] at h1 ha hb
  omega

theorem gt_zero {a b : B256} (h : B256.gtCheck a b = 0) : a.toNat ≤ b.toNat := by
  unfold B256.gtCheck at h
  split_ifs at h with h1
  · exact absurd h (by decide)
  · rw [gt_iff_lt, B256.lt_iff_toNat_lt_toNat] at h1
    omega

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1e23, `nonReentrant`'s entry: it reads slot 0, reverts on 2 and writes 2. -/
theorem guard_gas {t : B256} (hfork : CoveredFork sevm.benvStat.fork) (hIs : Inv I)
    (hIl : ∀ b k, I b → I (afterSload sevm b k)) (hIt : ∀ b k v, I b → I (afterSstore sevm b k v))
    (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = t :: S)
    (run : RunXQ Q accountProg sevm d t_1e23_c32 o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + 24235 ∧ I D ∧ AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  asload
  awalk
  abranch
  · awalk
    asstore
    aret
    exact ⟨D, rfl, hD, hg, hI, hm⟩
  · adead

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x2175, `_checkChain`: it reverts unless the chain id is 31337. -/
theorem chain_gas {t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (run : RunXQ Q accountProg sevm d t_2175_c43 o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d = adj D + 30 ∧ I D ∧ AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  achainid
  awalk
  abranch
  · aret
    exact ⟨D, rfl, hD, hg, hI, hm⟩
  · adead

/-- The suite name's 17 bytes, `SLH-DSA-SHA2-192s`, left-aligned. -/
def suiteWord : B256 := Bytes.toB256 [0x53, 0x4c, 0x48, 0x2d, 0x44, 0x53, 0x41, 0x2d, 0x53, 0x48,
  0x41, 0x32, 0x2d, 0x31, 0x39, 0x32, 0x73] <<< 0x78

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1b7e, the `SUITE` string: it allocates 0x40 bytes at the free pointer `fp` and lays its
length, 0x11, and its bytes there. -/
theorem suite_gas {t fp : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (hfp : ImgWord img 0x40 fp) (hroom : fp.toNat + 0x40 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (h60 : 0x60 ≤ fp.toNat)
    (run : RunXQ Q accountProg sevm d t_1b7e_c33 o) :
    ∃ D, o = .returned D ∧ ∃ img' q, D.stack = fp :: S ∧ adj d = adj D + 157 ∧ I D ∧
      AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = fp.toNat + 0x40 ∧
      ImgWord img' fp.toNat (Bytes.toB256 [0x11]) ∧ Keep 0x60 fp.toNat img img' := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  aread [ImgWord.read hfp]
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by awtac) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
  xcall
  awalk
  astore
  awalk
  astore
  aret
  simp only [litToNat] at hq
  refine ⟨D, rfl, _, q, hD, hg, hI, hm, by aword, by omega, by aword, by akeep⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1bd7, the `CONTEXT` string: it allocates 0x60 bytes at the free pointer `fp` and lays its
length, 0x25, and its bytes there. -/
theorem ctx_gas {t fp : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = t :: S) (hfp : ImgWord img 0x40 fp) (hroom : fp.toNat + 0x60 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (h60 : 0x60 ≤ fp.toNat)
    (run : RunXQ Q accountProg sevm d t_1bd7_c35 o) :
    ∃ D, o = .returned D ∧ ∃ img' q, D.stack = fp :: S ∧ adj d = adj D + 172 ∧ I D ∧
      AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = fp.toNat + 0x60 ∧
      ImgWord img' fp.toNat (Bytes.toB256 [0x25]) ∧ Keep 0x60 fp.toNat img img' := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  aread [ImgWord.read hfp]
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by awtac) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
  xcall
  awalk
  astore
  awalk
  astore
  awalk
  astore
  aret
  simp only [litToNat] at hq
  refine ⟨D, rfl, _, q, hD, hg, hI, hm, by aword, by omega, by aword, by akeep⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1ca2, the ABI check of a `uint64` calldata word at `x`. -/
theorem u64_gas {x t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = x :: t :: S) (run : RunXQ Q accountProg sevm d t_1ca2_c40 o) :
    ∃ D, o = .returned D ∧ D.stack = Sevm.dataWord sevm x :: S ∧ adj d = adj D + 55 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    aret
    exact ⟨D, rfl, hD, hg, hI, hm⟩
  · adead

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1c62, the ABI check of a `uint128` calldata word at `x`. -/
theorem u128_gas {x t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = x :: t :: S) (run : RunXQ Q accountProg sevm d t_1c62_c45 o) :
    ∃ D, o = .returned D ∧ D.stack = Sevm.dataWord sevm x :: S ∧ adj d = adj D + 55 ∧ I D ∧
      AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    aret
    exact ⟨D, rfl, hD, hg, hI, hm⟩
  · adead

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1b63, the allocation size of a `bytes` of length `n`: a word for the length and `n`
rounded up to a word, after a check that `n` fits 64 bits. -/
theorem round_gas {n t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = n :: t :: S) (run : RunXQ Q accountProg sevm d t_1b63_c61 o) :
    ∃ D, o = .returned D ∧ ∃ v : B256, D.stack = v :: S ∧
      v.toNat = (n.toNat + 31) / 32 * 32 + 32 ∧ n.toNat < 2 ^ 64 ∧
      adj d = adj D + 67 ∧ I D ∧ AMem W D.memory img := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · awalk
    aret
    have hn := gt_zero hw
    simp only [SlhCount.b256_toNat_shl, B256.toNat_sub, litToNat, Nat.shiftLeft_eq,
      Nat.reducePow, Jaune.Nat.lo, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMul] at hn
    refine ⟨D, rfl, _, hD, ?_, by omega, hg, hI, hm⟩
    simp (disch := omega) only [B256.toNat_add, notmask_toNat, litToNat, Nat.reducePow,
      Jaune.Nat.lo, Nat.mod_eq_of_lt]
    omega
  · adead

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x21ad with 0x21ca, `_checkProofShape` and the key check: it reverts unless the `Auth` at
calldata `a` carries a 48-byte key whose hash is `kh` and a 16,224-byte signature; the key is
copied to a fresh 0x60 bytes at the free pointer to be hashed. -/
theorem key_gas {kh a t fp : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = kh :: a :: t :: S) (hfp : ImgWord img 0x40 fp) (hroom : fp.toNat + 0x70 ≤ 32 * W)
    (hW : 32 * W < 2 ^ 64) (h60 : 0x60 ≤ fp.toNat)
    (run : RunXQ Q accountProg sevm d t_21ad_c46 o) :
    ∃ D, o = .returned D ∧ ∃ img' q, D.stack = S ∧ adj d = adj D + 953 ∧ I D ∧
      AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = fp.toNat + 0x60 ∧
      Keep 0x60 fp.toNat img img' ∧ (authLen sevm a (Bytes.toB256 [128])).toNat = 48 ∧
      (authLen sevm a (Bytes.toB256 [160])).toNat = 16224 := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => cdbytes_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  abranch
  · have hw0 := hw
    awalk
    abranch
    · rw [hw0] at hw
      exact absurd hw (by decide)
    · adead
  · have hlen := SlhCount.eqCheck_ne_zero hw
    awalk
    have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => cdbytes_gas hIs hI hm hs run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨q2, hs, hc, hI, hm⟩, run⟩ := h'
    xcall
    awalk
    have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => round_gas hIs hI hm hs run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨v, hs, hv, hv64, hc, hI, hm⟩, run⟩ := h'
    xcall
    awalk
    aread [ImgWord.read hfp]
    rw [hlen] at hv hv64 hs
    simp only [litToNat] at hv
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by omega) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
    xcall
    rw [hv] at hq
    awalk
    astore
    awalk
    abz
    awalk
    astore
    awalk
    astore
    awalk
    aread
    awalk
    akeccak
    awalk
    ajump
    awalk
    abz
    awalk
    have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => cdbytes_gas hIs hI hm hs run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨q3, hs, hc, hI, hm⟩, run⟩ := h'
    xcall
    awalk
    abtz
    aret
    have hsig := sub_zero_toNat hw
    simp only [litToNat, show ceilDiv 48 32 = 2 by decide] at hg hq hsig
    simp only [Nat.reduceAdd, Nat.reduceMul] at hg
    refine ⟨D, rfl, _, q, hD, hg, hI, hm, by aword, by omega, by akeep, ?_, hsig⟩
    unfold authLen
    rw [hlen]
    rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `encbytes_gas`, keeping every byte below `pos`. -/
theorem encbytesK {src len pos t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = src :: len :: pos :: t :: S)
    (hroom : pos.toNat + len.toNat + 64 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_1e03_c48 o) :
    ∃ D, o = .returned D ∧ ∃ v img', D.stack = v :: S ∧
      v.toNat = pos.toNat + 32 + (len.toNat + 31) / 32 * 32 ∧
      adj d = adj D + (89 + 3 * ceilDiv len.toNat 32) ∧ I D ∧ AMem W D.memory img' ∧
      Keep 0 pos.toNat img img' := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  astore
  awalk
  astore
  awalk
  astore
  awalk
  aret
  refine ⟨D, rfl, _, _, hD, ?_, by omega, hI, hm, by akeep⟩
  simp (disch := omega) only [B256.toNat_add, notmask_toNat, litToNat, Jaune.Nat.lo,
    Nat.reducePow, Nat.mod_eq_of_lt]
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `tail60_gas` with the free pointer it stores. -/
theorem tail60K {n fp t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = n :: fp :: t :: S) (h60 : 0x60 ≤ 32 * W) (hp : fp.toNat + 32 ≤ 32 * W)
    (hn : n.toNat < 2 ^ 64) (run : RunXQ Q accountProg sevm d t_202e_c60 o) :
    ∃ D, o = .returned D ∧ ∃ (v q : B256), D.stack = v :: S ∧ adj d = adj D + 204 ∧ I D ∧
      AMem W D.memory (Bytes.writeAt img 0x40 q.toBytes) ∧
      q.toNat = fp.toNat + (n.toNat + 31) / 32 * 32 ∧ q.toNat < 2 ^ 64 := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => alloc_fp hIs hI hm hs h60 hn run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  awalk
  ajump
  obtain ⟨D, ho, v, hD, hc, hI, hm⟩ := decbool_gas hIs hI hm hs hp run
  replace hg := acc_step hg hc
  exact ⟨D, ho, v, q, hD, hg, hI, hm, hq, hq64⟩

/-- `vn_verifier`, also keeping every byte outside the output window. -/
theorem vn_verifierK {fs : List SFunc} {f : SFunc} {g V ii is oi os : B256} {A : Adr}
    (hA : V.toAdr = A)
    (hnp : decide (sevm.benvStat.rules.isPrecomp A) = false)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunXQ Q fs sevm d (.next (.exec .staticcall) f) o)
    (hs : d.stack = g :: V :: ii :: is :: oi :: os :: S) (hI : VReady A d)
    (hm : AMem W d.memory img)
    (hzi : ii.toNat + is.toNat ≤ 32 * W := by awtac) (hzo : oi.toNat + os.toNat ≤ 32 * W := by awtac) :
    ∃ d' w, d'.stack = w :: S ∧ CodeKeep d d' ∧
      (w ≠ 0 → adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost A d.accessedAddresses + gasMax) ∧
        ∃ img', AMem W d'.memory img' ∧ Keep 0 oi.toNat img img' ∧
          ∀ c, Keep (oi.toNat + os.toNat) c img img') ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  obtain ⟨w, hw⟩ := SlhCount.sk_staticcall (hfork.rules_stateGas_none) h hs
  refine ⟨d', w, hw, codeKeep_run h, fun hw0 => ?_, run'⟩
  rw [St.self hs rfl] at h ⊢
  obtain ⟨hc, out, hd, hlen⟩ := call_verifier_St hA hI.1.1 hI.1.2 hI.2 hnp hpre hfork h hw hw0
  refine ⟨hc, ?_⟩
  obtain ⟨img', hm', hk1, hk2⟩ := callMem_img hm hzi hzo (Or.inr ⟨out, hd, hlen⟩)
  exact ⟨img', hm', hk1, hk2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `verify_enc`, keeping every byte from 0x60 up to the free pointer. -/
theorem verify_encK {lenS qS x lenK qK V r fp : B256} (hIs : Inv I) (hI : I d)
    (hs : d.stack = lenS :: qS :: x :: lenK :: qK :: V :: Bytes.toB256 [31, 221] ::
      Bytes.toB256 [32] :: Bytes.toB256 [31, 239] :: r :: S)
    (hm : AMem W d.memory img) (hfpw : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : lenK.toNat = 48) (hsl : lenS.toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_1fb6_c41 o) :
    ∃ d' g is img', d'.stack = g :: V :: fp :: is :: fp :: Bytes.toB256 [32] :: fp :: r :: S ∧
      fp.toNat + is.toNat ≤ 32 * W ∧ fp.toNat + 32 ≤ 32 * W ∧
      adj d = adj d' + verifyEncW ∧ I d' ∧ AMem W d'.memory img' ∧ Keep 0x60 fp.toNat img img' ∧
      RunXQ Q accountProg sevm d' (.next (.exec .staticcall) verifyTail) o := by
  unfold verifyMem at hroom
  have hg : adj d = adj d + 0 := rfl
  awalk
  rw [lit40, ImgWord.read hfpw] at hs
  astore
  awalk
  astore
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => encbytesK hIs hI hm hs (by awtac) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v1, img1, hs, hv1, hc, hI, hm, hk1⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  rw [hkl] at hv1 hg
  simp (disch := omega) only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow,
    Nat.mod_eq_of_lt] at hv1
  awalk
  astore
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => encbytesK hIs hI hm hs (by awtac) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v2, img2, hs, hv2, hc, hI, hm, hk2⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  rw [hsl] at hv2 hg
  awalk
  astore
  awalk
  rw [show ceilDiv 16224 32 = 507 by decide, show ceilDiv 48 32 = 2 by decide] at hg
  refine ⟨d, _, _, _, hs, by awtac, by awtac, by unfold verifyEncW; omega, hI, hm, ?_, run⟩
  akeep
  akeepH hk2
  akeepH hk1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `verify_post` with the free pointer it leaves, within a word of the one it found. -/
theorem verify_postK {w fp r : B256} {J : Devm → Prop} (hJs : Inv J) (hJ : J d)
    (hs : d.stack = w :: fp :: r :: S) (hw0 : w ≠ 0)
    (hm : AMem W d.memory img) (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d verifyTail o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + verifyPostW ∧
      (∃ q : B256, AMem W D.memory (Bytes.writeAt img 0x40 q.toBytes) ∧ fp.toNat ≤ q.toNat ∧
        q.toNat ≤ fp.toNat + 32) ∧ J D := by
  unfold verifyMem at hroom
  obtain ⟨rd, hI⟩ : ∃ rd, d.returnData = rd := ⟨_, rfl⟩
  replace hI : d.returnData = rd ∧ J d := ⟨hI, hJ⟩
  clear hJ
  have hIs := inv_and (inv_rd rd) hJs
  have hg : adj d = adj d + 0 := rfl
  awalkRJ
  abranch
  swap
  · adead
  awalkRJ
  abranch
  · exact absurd hw hw0
  awalkRJ
  abranch
  · -- 32 bytes or more came back
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => alloc_fp hIs hI hm hs (by awtac) (by simp only [litToNat]; omega) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    awalk
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => decbool_gas hIs hI hm hs (by awtac) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨v, hs, hc, hI, hm⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    awalk
    ajump
    awalk
    abranchTo
    · aret
      simp only [litToNat] at hq
      exact ⟨D, rfl, hD, by unfold verifyPostW; omega, ⟨q, hm, by omega, by omega⟩, hI.2⟩
    · adead
  · -- fewer than 32 bytes came back
    have hrd := gt_ne_zero hw
    simp only [litToNat] at hrd
    awalkRJ
    have h' := an_call rfl run hs hIs hI hm
      (fun hs hI hm run => tail60K hIs hI hm hs (by awtac) (by awtac) (by omega) run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨v, q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    awalk
    ajump
    awalk
    abranchTo
    · aret
      exact ⟨D, rfl, hD, by unfold verifyPostW; omega, ⟨q, hm, by omega, by omega⟩, hI.2⟩
    · adead

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`_verify`, charged, with the memory it keeps**: `verify_gas`, which also keeps every byte
from 0x60 up to the free pointer `fp` and leaves a free pointer within a word above `fp`. -/
theorem verify_gasK {x y r fp : B256} {K : List (Adr × ByteArray)}
    (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hV : d.getCode verifierAdr = SlhCap.code)
    (hKn : NonEmptyK K) (hK : CodesAt K d.state)
    (hm : AMem W d.memory img) (hfpw : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm y (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm y (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_1f3a_c41 o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d ≤ adj D + (verifyW + gasMax) ∧
      (∃ img' q, AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧ fp.toNat ≤ q.toNat ∧
        q.toNat ≤ fp.toNat + 32 ∧ Keep 0x60 fp.toNat img img') ∧ CodesAt K D.state := by
  obtain ⟨d₀, V, qK, qS, hs₀, hA, hc₀, hI₀, hK₀, hwarm, hm₀, run₀⟩ :=
    verify_args hfork hs ⟨hr, hV⟩ (inv_codes K) (fun _ _ h => h) hK hm run
  have hIs : Inv fun d => (VReady verifierAdr d ∧ CodesAt K d.state) ∧
      verifierAdr ∈ d.accessedAddresses :=
    fun a b hab h => ⟨inv_and (inv_vready verifierAdr) (inv_codes K) a b hab h.1, hab.2.1 ▸ h.2⟩
  obtain ⟨d₁, g, is, img₁, hs₁, hzi, hzo, hc₁, ⟨⟨hI₁, hK₁⟩, hwarm⟩, hm₁, hk₁, run₁⟩ :=
    verify_encK hIs ⟨⟨hI₀, hK₀⟩, hwarm⟩ hs₀ hm₀ hfpw h60 hroom hW hkl hsl run₀
  obtain ⟨d₂, w, hs₂, hkeep, hok, run₂⟩ :=
    vn_verifierK hA hVnp hpre hfork run₁ hs₁ hI₁ hm₁ hzi hzo
  have hK₂ := codesAt_keep hKn hK₁ hkeep
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨d, hs, run⟩ := ks_swap run₂ hs₂ rfl
    obtain ⟨d, hs, run⟩ := ks_dup run hs rfl
    obtain ⟨d, hs, run⟩ := ks_iszero run hs
    obtain ⟨d, hs, run⟩ := ks_push run hs
    rcases kn_branch run hs with ⟨hw, -⟩ | ⟨-, _, run⟩
    · exact absurd hw (by decide)
    · adead
  obtain ⟨hcall, img₂, hm₂, hk₂, -⟩ := hok hw0
  have hwarm' : sevm.benvStat.rules.gas.accessCost verifierAdr d₁.accessedAddresses = 100 := by
    simp only [GasSchedule.accessCost, hwarm, ↓reduceIte, gasWarmAccess]
  rw [hwarm'] at hcall
  obtain ⟨D, ho, hD, hc₃, ⟨q, hm₃, hq1, hq2⟩, hKD⟩ :=
    verify_postK (inv_codes K) hK₂ hs₂ hw0 hm₂ hroom hW run₂
  have hb : adj d ≤ adj D + (verifyW + gasMax) := by
    clear hm₃ hk₁ hk₂ hm₂ hm₁ hm₀ hm hfpw
    unfold verifyW
    generalize gasMax = G at hcall ⊢
    omega
  refine ⟨D, ho, hD, hb, ⟨_, q, hm₃, by aword, hq1, hq2, ?_⟩, hKD⟩
  akeep
  akeepH hk₂
  akeepH hk₁

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x1b26, the `Intent` struct's allocation: 0x1a0 bytes at `p`. -/
theorem ialloc_gas {p t : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = p :: t :: S) (h60 : 0x60 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_1b26_c36 o) :
    ∃ D, o = .returned D ∧ ∃ q : B256, D.stack = S ∧ adj d = adj D + 70 ∧ I D ∧
      AMem W D.memory (Bytes.writeAt img 0x40 q.toBytes) ∧ q.toNat = p.toNat + 0x1a0 ∧
      q.toNat < 2 ^ 64 := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  abranch
  · obtain ⟨h1, h2⟩ := or_checks_zero hw
    awalk
    astore
    aret
    refine ⟨D, rfl, _, hD, hg, hI, hm, ?_, ?_⟩
    all_goals
      simp only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow, SlhCount.b256_toNat_shl,
        B256.toNat_sub, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceMul] at h1 h2 ⊢
      omega
  · adead

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x1cd3, `_hashIntent`: it encodes the `Intent` struct at `p` with its type hash in 0x1e0
fresh bytes at the free pointer `fp` and hashes them. -/
theorem hashIntent_gas {p t fp : B256} (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hs : d.stack = p :: t :: S) (hfp : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 0x1e0 ≤ 32 * W) (hp : p.toNat + 0x1a0 ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (run : RunXQ Q accountProg sevm d t_1cd3_c38 o) :
    ∃ D, o = .returned D ∧ ∃ (h : B256) (img' : Bytes) (q : B256), D.stack = h :: S ∧
      adj d = adj D + 682 ∧ I D ∧
      AMem W D.memory img' ∧ ImgWord img' 0x40 q ∧ q.toNat = fp.toNat + 0x1e0 ∧
      Keep 0x60 fp.toNat img img' := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  aread [ImgWord.read hfp]
  iterate 15 (astore; awalk)
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by simp only [litToNat]; omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q, hs, hc, hI, hm, hq, hq64⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq
  awalk
  apeel
  awalk
  akeccak
  awalk
  aret
  simp only [litToNat, show ceilDiv 448 32 = 14 by decide, Nat.reduceAdd, Nat.reduceMul] at hg
  refine ⟨D, rfl, _, _, q, hD, hg, hI, hm, by aword, by omega, by akeep⟩

end Helpers

/-- The 160-bit mask of the address constant `postTask` keeps on its stack across `_verify`. -/
abbrev boardW : B256 := Bytes.toB256 [1] <<< (160 : Nat) - Bytes.toB256 [1] &&&
  Bytes.toB256 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 250, 143, 246, 186, 14, 50, 139, 98, 130, 74,
    65, 86, 70, 248, 33, 1, 24, 141, 144]

section Walk

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The dispatcher, for a call whose selector is `postTask`'s: it sets the free pointer to 0x80
and jumps to 0x406. -/
theorem post_dispatch (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) (hs : d.stack = [])
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel) (h60 : 0x60 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ d', d'.stack = [postSel] ∧ adj d = adj d' + 537 ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img 0x40 (Bytes.toB256 [0x80]).toBytes) ∧
      RunXQ Q accountProg sevm d' t_0406_c83 o := by
  have hg : adj d = adj d + 0 := rfl
  awalk
  astore
  awalk
  abranch
  · adead
  awalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = postSel := hsel
  rw [e] at hs
  clear e
  iterate 22 (awalk; first
    | (abranch <;> try exact absurd hw (by decide))
    | (abranchTo <;> try exact absurd hw (by decide)))
  rw [lit40] at hm
  exact ⟨d, hs, hg, hI, hm, run⟩

theorem vready_sload (A : Adr) : ∀ b k, VReady A b → VReady A (afterSload sevm b k) := by
  intro b k ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [afterSload_getCode]; exact h1
  · rw [afterSload_accessedAddresses]; exact h2
  · rw [afterSload_getCode]; exact h3

theorem vready_sstore (A : Adr) : ∀ b k v, VReady A b → VReady A (afterSstore sevm b k v) := by
  intro b k v ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [afterSstore_getCode]; exact h1
  · rw [afterSstore_accessedAddresses]; exact h2
  · rw [afterSstore_getCode]; exact h3

/-- `VReady` together with the code at the addresses of `K`: the frame the post carries up to its
verifier call. -/
def VK (K : List (Adr × ByteArray)) (d : Devm) : Prop := VReady verifierAdr d ∧ CodesAt K d.state

theorem inv_vk (K : List (Adr × ByteArray)) : Inv (VK K) :=
  inv_and (inv_vready verifierAdr) (inv_codes K)

theorem vk_sload (K : List (Adr × ByteArray)) : ∀ b k, VK K b → VK K (afterSload sevm b k) :=
  fun b k h => ⟨vready_sload verifierAdr b k h.1, codes_sload K b k h.2⟩

theorem vk_sstore (K : List (Adr × ByteArray)) :
    ∀ b k v, VK K b → VK K (afterSstore sevm b k v) :=
  fun b k v h => ⟨vready_sstore verifierAdr b k v h.1, codes_sstore K b k v h.2⟩

/-- The `Post`'s calldata offset, `p` in `postTask(id, p, cap, a)`. -/
abbrev opW (sevm : Sevm) : B256 := Sevm.dataWord sevm (Bytes.toB256 [36])

/-- The `Auth`'s calldata offset. -/
abbrev oaW (sevm : Sevm) : B256 := Sevm.dataWord sevm (Bytes.toB256 [100])

/-- The stack below the flag at each of the session checks' join points. -/
abbrev headRest (sevm : Sevm) (w2 w' k4 w3 e : B256) : List B256 :=
  [w2, oaW sevm, w', k4, w3, opW sevm, e, Bytes.toB256 [4] + opW sevm,
    Bytes.toB256 [4] + oaW sevm, Sevm.dataWord sevm (Bytes.toB256 [4]),
    Sevm.dataWord sevm (Bytes.toB256 [68]), postSel]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `postTask` from 0x406 to its first join point (0x4e8): the ABI checks, `nonReentrant`,
`_checkChain`, the suite check and the session's reads. -/
theorem post_head {K : List (Adr × ByteArray)} (hfork : CoveredFork sevm.benvStat.fork) (hI : VK K d)
    (hm : AMem W d.memory img) (hs : d.stack = [postSel])
    (hfp : ImgWord img 0x40 (Bytes.toB256 [0x80])) (hW : 32 * W < 2 ^ 64) (hroom : 0x1000 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0406_c83 o) :
    ∃ d' fl w2 w' k4 w3 e img' fp, d'.stack = fl :: headRest sevm w2 w' k4 w3 e ∧
      adj d ≤ adj d' + 33551 ∧ VK K d' ∧ AMem W d'.memory img' ∧
      ImgWord img' 0x40 fp ∧ fp.toNat = 0xc0 ∧ RunXQ Q accountProg sevm d' t_04e8_c1 o := by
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
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => guard_gas hfork hIs hIl hIt hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => chain_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hfp (by awtac) hW (by awtac) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, q1, hs, hc, hI, hm, hq1w, hq1, hsl1, hk1⟩, run⟩ := h'
  xcall
  simp only [litToNat] at hq1 hsl1 hk1
  awalk
  aread [ImgWord.read hsl1]
  awalk
  akeccak
  awalk
  abz
  awalk
  astore
  awalk
  astore
  awalk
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
  asload
  awalk
  abz
  awalk
  asload
  awalk
  unfold ImgWord at hq1w
  simp only [litToNat, show ceilDiv 17 32 = 1 by decide, show ceilDiv 64 32 = 2 by decide] at hg
  abranch
  · refine ⟨d, _, _, _, _, _, _, _, q1, hs, by omega, hI, hm, by aword; exact hq1w, by omega, run⟩
  · awalk
    have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
    xcall
    awalk
    ajump
    refine ⟨d, _, _, _, _, _, _, _, q1, hs, by omega, hI, hm, by aword; exact hq1w, by omega, run⟩


/-- The stack below the flag at the second join point (0x50a). -/
abbrev c2Rest (sevm : Sevm) (a b c w' k4 k3 e : B256) : List B256 :=
  [a, b, c, oaW sevm, w', k4, k3, opW sevm, e, Bytes.toB256 [4] + opW sevm,
    Bytes.toB256 [4] + oaW sevm, Sevm.dataWord sevm (Bytes.toB256 [4]),
    Sevm.dataWord sevm (Bytes.toB256 [68]), postSel]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `postTask` from 0x4e8 to 0x50a: the session's expiry check. -/
theorem post_c1 {K : List (Adr × ByteArray)} {fl w2 w' k4 w3 e : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hI : VK K d) (hm : AMem W d.memory img)
    (hs : d.stack = fl :: headRest sevm w2 w' k4 w3 e)
    (run : RunXQ Q accountProg sevm d t_04e8_c1 o) :
    ∃ d' fl' a b c k3, d'.stack = fl' :: c2Rest sevm a b c w' k4 k3 e ∧ adj d ≤ adj d' + 2211 ∧
      VK K d' ∧ AMem W d'.memory img ∧ RunXQ Q accountProg sevm d' t_050a_c2 o := by
  have hIs := inv_vk K
  have hIl := vk_sload (sevm := sevm) K
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  asload
  awalk
  abranch
  · exact ⟨d, _, _, _, _, _, hs, by omega, hI, hm, run⟩
  · awalk
    ajump
    exact ⟨d, _, _, _, _, _, hs, by omega, hI, hm, run⟩

/-- The stack below the flag at the third join point (0x564). -/
abbrev c3Rest (sevm : Sevm) (a b c k4 k3 e : B256) : List B256 :=
  [a, b, c, oaW sevm + Bytes.toB256 [100], Bytes.toB256 [68] + oaW sevm, k4, k3, opW sevm, e,
    Bytes.toB256 [4] + opW sevm, Bytes.toB256 [4] + oaW sevm, Sevm.dataWord sevm (Bytes.toB256 [4]),
    Sevm.dataWord sevm (Bytes.toB256 [68]), postSel]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `postTask` from 0x50a to 0x564: the intent's nonce, expiry and bounty checks. -/
theorem post_c2 {K : List (Adr × ByteArray)} {fl a b c w' k4 k3 e : B256} (hI : VK K d)
    (hm : AMem W d.memory img) (hs : d.stack = fl :: c2Rest sevm a b c w' k4 k3 e)
    (run : RunXQ Q accountProg sevm d t_050a_c2 o) :
    ∃ d' fl', d'.stack = fl' :: c3Rest sevm a b c k4 k3 e ∧ adj d ≤ adj d' + 487 ∧
      VK K d' ∧ AMem W d'.memory img ∧ RunXQ Q accountProg sevm d' t_0564_c3 o := by
  have hIs := inv_vk K
  have hg : adj d = adj d + 0 := rfl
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
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u128_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  abranch
  · exact ⟨d, _, hs, by omega, hI, hm, run⟩
  · awalk
    have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u128_gas hIs hI hm hs run)
    clear run hs hI hm
    obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
    xcall
    awalk
    ajump
    exact ⟨d, _, hs, by omega, hI, hm, run⟩

/-- The brief URI's length in `postTask`'s calldata. -/
def uriLen (sevm : Sevm) : B256 :=
  Sevm.dataWord sevm (Bytes.toB256 [4] + opW sevm + Sevm.dataWord sevm (opW sevm + Bytes.toB256 [100]))

/-- The stack below the top three words at the fourth join point (0x580). -/
abbrev c4Rest (sevm : Sevm) (c k4 k3 e : B256) : List B256 :=
  [c, oaW sevm + Bytes.toB256 [100], Bytes.toB256 [68] + oaW sevm, k4, k3, opW sevm, e,
    Bytes.toB256 [4] + opW sevm, Bytes.toB256 [4] + oaW sevm, Sevm.dataWord sevm (Bytes.toB256 [4]),
    Sevm.dataWord sevm (Bytes.toB256 [68]), postSel]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `postTask` from 0x564 to 0x580: the session's spending cap. -/
theorem post_c3 {K : List (Adr × ByteArray)} {fl a b c k4 k3 e : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hI : VK K d) (hm : AMem W d.memory img)
    (hs : d.stack = fl :: c3Rest sevm a b c k4 k3 e)
    (run : RunXQ Q accountProg sevm d t_0564_c3 o) :
    ∃ d' x1 x2 x3, d'.stack = x1 :: x2 :: x3 :: c4Rest sevm c k4 k3 e ∧ adj d ≤ adj d' + 2283 ∧
      VK K d' ∧ AMem W d'.memory img ∧ RunXQ Q accountProg sevm d' t_0580_c4 o := by
  have hIs := inv_vk K
  have hIl := vk_sload (sevm := sevm) K
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  asload
  awalk
  abranch
  · exact ⟨d, _, _, _, hs, by omega, hI, hm, run⟩
  · awalk
    abz
    awalk
    ajump
    exact ⟨d, _, _, _, hs, by omega, hI, hm, run⟩


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem post_c4a {K : List (Adr × ByteArray)} {x1 x2 x3 c k4 k3 e fp : B256} {L : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hKn : NonEmptyK K) (hI : VK K d) (hm : AMem W d.memory img)
    (hs : d.stack = x1 :: x2 :: x3 :: c4Rest sevm c k4 k3 e)
    (hfp : ImgWord img 0x40 fp) (hfp0 : fp.toNat = 0xc0) (hW : 32 * W < 2 ^ 64)
    (hL : (uriLen sevm).toNat = L) (hL32 : L < 2 ^ 32)
    (hroom : 0x46a0 + (L + 31) / 32 * 32 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0580_c4 o) :
    ∃ (d' : Devm) (p hh lw : B256) (img' : Bytes) (q : B256), d'.stack = [Bytes.toB256 [68] + oaW sevm, k4, k3, p, boardW,
        Bytes.toB256 [4] + opW sevm, hh, Sevm.dataWord sevm (Bytes.toB256 [4]),
        Sevm.dataWord sevm (Bytes.toB256 [68]), postSel] ∧
      adj d ≤ adj d' + (verifyW + gasMax + (3476 + 9 * ((L + 31) / 32))) ∧
      AMem W d'.memory img' ∧ ImgWord img' 0x40 q ∧
      0x620 + (L + 31) / 32 * 32 ≤ q.toNat ∧ q.toNat ≤ 0x640 + (L + 31) / 32 * 32 ∧
      p.toNat = 0x120 ∧ ImgWord img' 0x120 lw ∧ lw.toNat = 0xa4 + (L + 31) / 32 * 32 ∧
      img'.sliceD 0x140 4 0 = [0xff, 0x6a, 0x51, 0xce] ∧ ImgWord img' 0x1a4 (Bytes.toB256 [128]) ∧
      CodesAt K d'.state ∧ RunXQ Q accountProg sevm d' t_0705_c4 o := by
  have hIs := inv_vk K
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => key_gas hIs hI hm hs hfp (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, q1, hs, hc, hI, hm, hq1w, hq1, hk1, hkl, hsl⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u128_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => cdbytes_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q2, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hq1w]
  iterate 5 (astore; awalk)
  obtain ⟨imgS, hm, hS⟩ := amem_name hm
  have hselS : imgS.sliceD (q1.toNat + 32) 4 0 = [0xff, 0x6a, 0x51, 0xce] := by rw [hS]; asel
  have hoffS : ImgWord imgS (q1.toNat + 0x84) (Bytes.toB256 [128]) := by rw [hS]; aword
  clear hS
  have hL' : (Sevm.dataWord sevm (Bytes.toB256 [4] + opW sevm +
      Sevm.dataWord sevm (opW sevm + Bytes.toB256 [100]))).toNat = L := hL
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => encbytesK hIs hI hm hs (by rw [hL']; awtac) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v1, img2, hs, hv1, hc, hI, hm, hk2⟩, run⟩ := h'
  xcall
  rw [hL'] at hv1 hg
  have hq1' : q1.toNat = 0x120 := by omega
  have hv1' : v1.toNat = 0x120 + 0xc4 + (L + 31) / 32 * 32 := by
    simp (disch := omega) only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow,
      Nat.mod_eq_of_lt] at hv1
    omega
  have hsz : (v1 - q1).toNat = 0xc4 + (L + 31) / 32 * 32 := by
    rw [B256.toNat_sub_eq_of_le _ _ (by rw [B256.le_iff_toNat_le_toNat]; omega)]
    omega
  have hdl : (v1 - q1 + ~~~Bytes.toB256 [31]).toNat = 0xa4 + (L + 31) / 32 * 32 := by
    rw [B256.toNat_add, hsz, show (~~~Bytes.toB256 [31]).toNat = 2 ^ 256 - 32 by rfl]
    simp only [Jaune.Nat.lo, Nat.reducePow]
    omega
  awalk
  astore
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q3, hs, hc, hI, hm, hq3, hq3_64⟩, run⟩ := h'
  xcall
  rw [hsz] at hq3
  have hq3' : q3.toNat = 0x200 + (L + 31) / 32 * 32 := by omega
  obtain ⟨imgA, hm, hA⟩ := amem_name hm
  have hdw : ImgWord imgA q1.toNat (v1 - q1 + ~~~Bytes.toB256 [31]) := by rw [hA]; aword
  have hq3w : ImgWord imgA 0x40 q3 := by rw [hA]; aword
  have hselA : imgA.sliceD 0x140 4 0 = [0xff, 0x6a, 0x51, 0xce] := by
    rw [hA, show (0x140 : Nat) = q1.toNat + 32 by omega]
    asel
    rw [Keep.sliceD hk2 (by omega) (by rtac)]
    exact hselS
  have hoffA : ImgWord imgA 0x1a4 (Bytes.toB256 [128]) := by
    rw [hA, show (0x1a4 : Nat) = q1.toNat + 0x84 by omega]
    aword
    rw [Keep.sliceD hk2 (by omega) (by rtac)]
    exact hoffS
  clear hA hselS hoffS
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hq3w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img4, q4, hs, hc, hI, hm, hq4w, hq4, hsl4, hk4⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hsl4]
  awalk
  akeccak
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ctx_gas hIs hI hm hs hq4w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img5, q5, hs, hc, hI, hm, hq5w, hq5, hcl5, hk5⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hcl5]
  awalk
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
  have hdw5 : ImgWord img5 q1.toNat (v1 - q1 + ~~~Bytes.toB256 [31]) :=
    hk5.imgWord (hk4.imgWord hdw (by omega) (by omega)) (by omega) (by omega)
  awalk
  aread [ImgWord.read hdw5]
  have hal : (~~~Bytes.toB256 [3] + (v1 - q1 + ~~~Bytes.toB256 [31])).toNat =
      0xa0 + (L + 31) / 32 * 32 := by
    rw [B256.toNat_add, hdl, show (~~~Bytes.toB256 [3]).toNat = 2 ^ 256 - 4 by rfl]
    simp only [Jaune.Nat.lo, Nat.reducePow]
    omega
  generalize (~~~Bytes.toB256 [3] + (v1 - q1 + ~~~Bytes.toB256 [31])) = al at hs hal
  akeccak
  awalk
  aread [ImgWord.read hq5w]
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ialloc_gas hIs hI hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q6, hs, hc, hI, hm, hq6, hq6_64⟩, run⟩ := h'
  xcall
  awalkS
  obtain ⟨imgB, hm, hB⟩ := amem_name hm
  have hq6w : ImgWord imgB 0x40 q6 := by rw [hB]; aword
  have hkB : Keep 0x60 q5.toNat img5 imgB := by rw [hB]; akeep
  clear hB
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => hashIntent_gas hIs hI hm hs hq6w (by omega) (by omega) (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hh, img7, q7, hs, hc, hI, hm, hq7w, hq7, hk7⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => verify_gasK hfork hpre hVnp hs hI.1.1 hI.1.2 hKn hI.2 hm hq7w (by omega)
      (by unfold verifyMem; omega) hW hkl hsl run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, ⟨img8, q8, hm, hq8w, hq8a, hq8b, hk8⟩, hK8⟩, run⟩ := h'
  xcall
  have hcd : ceilDiv al.toNat 32 = 5 + (L + 31) / 32 := by rw [ceilDiv_eq, hal]; omega
  have hcL : ceilDiv L 32 = (L + 31) / 32 := ceilDiv_eq L
  have h37 : ceilDiv (Bytes.toB256 [37]).toNat 32 = 2 := by simp only [litToNat]; rfl
  have h17 : ceilDiv (Bytes.toB256 [17]).toNat 32 = 1 := by simp only [litToNat]; rfl
  rw [hcd, hcL, h37, h17] at hg
  have hw8 : ImgWord img8 0x120 (v1 - q1 + ~~~Bytes.toB256 [31]) := by
    rw [← hq1']
    exact hk8.imgWord (hk7.imgWord (hkB.imgWord hdw5 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)
  have hsel8 : img8.sliceD 0x140 4 0 = [0xff, 0x6a, 0x51, 0xce] := by
    rw [Keep.sliceD hk8 (by omega) (by omega), Keep.sliceD hk7 (by omega) (by omega),
      Keep.sliceD hkB (by omega) (by omega), Keep.sliceD hk5 (by omega) (by omega),
      Keep.sliceD hk4 (by omega) (by omega)]
    exact hselA
  have hoff8 : ImgWord img8 0x1a4 (Bytes.toB256 [128]) :=
    hk8.imgWord (hk7.imgWord (hkB.imgWord (hk5.imgWord (hk4.imgWord hoffA (by omega) (by omega))
      (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  refine ⟨d, q1, hh, _, img8, q8, ?_, ?_, hm, hq8w, ?_, ?_, hq1', hw8, hdl, hsel8, hoff8, hK8, run⟩
  · exact hs
  · clear run hs hk8 hq8w hk7 hq7w hkB hq6w hdw5 hk5 hq5w hk4 hq4w hdw hq3w hk1 hk2 hq1w hw8 hsel8 hselA
      hoff8 hoffA
    generalize gasMax = G at hg ⊢
    generalize verifyW = V at hg ⊢
    simp only [← Nat.add_assoc, Nat.reduceAdd] at hg
    omega
  · omega
  · omega

end Walk

end Blanc.Lift.BrainChain.SlhAcct
