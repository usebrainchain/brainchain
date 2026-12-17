import Blanc.Lift.BrainChain.SlhGas.Xmss

/-!
# The message hashes: `_sha512` and the seed block

`_run` hashes the message twice with `_sha512` (0x0360), SLH-DSA's `H_msg`: once over
`R ‖ PK.seed ‖ PK.root ‖ M'` (143 bytes for the 32-byte digest and 37-byte context) and once over
`R ‖ PK.seed ‖ digest ‖ counter` (116 bytes, the one MGF1 block).  `_sha512` refuses a message
over 16,384 bytes, lays SHA-512's initial state at the free pointer, hashes the message with
padding (`mode` 2) and puts the free pointer back.  Its cost is exact: 158 plus `hashGas len 2`.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm}

set_option maxHeartbeats 2000000

set_option maxRecDepth 100000 in
/-- **`_sha512` from its entry, with its frame** (0x0360): with the free pointer `fp` at 0x40
and the message's length word `len` at `msg`, between 0x60 and `fp`, every run returns two words
having lowered `adj` by exactly 158 plus `hashGas len 2`; every byte below `fp` ends as it was. -/
theorem sha512_frame {d : Devm} {msg r len fp : B256} {img0 : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = msg :: r :: S) (hr : Ready d) (hm : MemOk d.memory img0)
    (hfpw : ImgWord img0 0x40 fp) (hL0 : ImgWord img0 msg.toNat len)
    (hm60 : 0x60 ≤ msg.toNat) (hmf : msg.toNat + 32 ≤ fp.toNat)
    (hroom : fp.toNat + len.toNat + 0x2180 ≤ memCap)
    (run : RunX prog sevm d t_0360_c50 o) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr fp.toNat img0 D.memory ∧
      adj d = adj D + (158 + hashGas len.toNat (Bytes.toB256 [2])) := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  rw [ImgWord.read hL0] at hs
  fbranch
  · clear hm
    xdead
  have hle := SlhGas.le_of_iszero_gt hw
  rw [show (Bytes.toB256 [64, 0]).toNat = 0x4000 by decide] at hle
  -- the 64-byte state at fp
  repeat ystep0
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  obtain ⟨fp2, hq⟩ : ∃ v : B256, Bytes.toB256 [64] + fp = v := ⟨_, rfl⟩
  rw [hq] at hs
  have hfp2 : fp2.toNat = fp.toNat + 0x40 := by
    rw [← hq, toNat_add_small (by rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide]; omega),
      show (Bytes.toB256 [64]).toNat = 0x40 by decide]
    omega
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide] at hm
  obtain ⟨img, hm, hL, hF, k1, k2⟩ : ∃ img, MemOk d.memory img ∧ ImgWord img msg.toNat len ∧
      ImgWord img 0x40 fp2 ∧ Keep 0 0x40 img0 img ∧ Keep 0x60 fp.toNat img0 img :=
    ⟨_, hm, hL0.write_apart (.inr (by rw [B256.length_toBytes]; omega)), ImgWord.write_self _ _ _,
      (Keep.refl _ _ _).write (.inl (Nat.le_refl _)),
      (Keep.refl _ _ _).write (.inr (by rw [B256.length_toBytes]))⟩
  repeat ystep0
  have h' := hs_mstore run hs hr hm hF hL k1 k2 (by xtac) (by xtac) (by xtac) (by xtac)
  clear run hs hr hm hF hL k1 k2
  obtain ⟨d, img, hs, hc, hr, hm, hF, hL, k1, k2, run⟩ := h'; xfin
  repeat ystep0
  have h' := hs_mstore run hs hr hm hF hL k1 k2 (by xtac) (by xtac) (by xtac) (by xtac)
  clear run hs hr hm hF hL k1 k2
  obtain ⟨d, img, hs, hc, hr, hm, hF, hL, k1, k2, run⟩ := h'; xfin
  -- the hash
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      Fr fp2.toNat img D.memory ∧ adj d₁ = adj D + hashGas len.toNat (Bytes.toB256 [2]))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        hash_frame hs hr hm hF hL (by omega) (by omega) (by omega) run
      exact ⟨D, ho, w1, w2, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w1, w2, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace k1 := k1.trans (hk'.mono (Nat.zero_le _) (by omega))
  replace k2 := k2.trans (hk'.mono (Nat.zero_le _) (by omega))
  clear hk' hL hF
  -- put the free pointer back
  repeat ystep0
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  rw [show (Bytes.toB256 [64]).toNat = 64 by decide] at hm
  have kf := Keep.restore k1 k2 (by norm_num) hfpw
  repeat ystep0
  fret
  refine ⟨D, _, _, rfl, hD, hr, ⟨_, hm, kf⟩, ?_⟩
  generalize hashGas len.toNat (Bytes.toB256 [2]) = H at hg ⊢
  omega

/-- `_sha512` over the 143-byte first `H_msg` input and the 116-byte MGF1 block. -/
theorem sha512_gas_value : 158 + hashGas 143 (Bytes.toB256 [2]) = 67516 ∧
    158 + hashGas 116 (Bytes.toB256 [2]) = 67443 := by
  have h := hashGas_padded (mode := Bytes.toB256 [2]) (by decide)
  rw [h.2.2.1, h.2.1]
  exact ⟨rfl, rfl⟩

end Blanc.Lift.BrainChain.SlhGas
