import Blanc.Lift.BrainChain.SlhGas.Sha512
import Blanc.Lift.BrainChain.SlhCount.Bound

/-!
# `_t` and the XMSS layer: gas and frame

`_t` (0x1c3d) hashes a WOTS public key: it reads the 1,224-byte endpoint buffer's length, adds
the 22-byte header with Solidity's checked addition (0x4281), allocates the message at the free
pointer, zeroes it with a `CALLDATACOPY` from past the calldata, writes the packed address, copies
the endpoints in with `MCOPY` and hands the message to `finish`.  It then puts the free pointer
back, so every byte below the free pointer it found is as it was.

`_xmss` (0x1d6d) allocates a 1,280-byte endpoint buffer, runs the 51 WOTS+ chains from the start
digits in the `lengths` word, hashes the endpoints with `_t` and climbs nine levels of the
authentication path with `_h`.  Its cost is exact: a constant, the 51 `_chain` costs, and 11 for
each set bit among the low nine bits of the tree index word, since the left and right children
take paths of different length.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm}

set_option maxHeartbeats 2000000

macro_rules
  | `(tactic| ztac) => `(tactic| first
      | with_reducible assumption
      | ((try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, B256.toNat_sub,
           SlhCount.mask32_toNat, SlhCount.mask32_right, SlhCount.b256_toNat_shl, Jaune.Nat.lo,
           Nat.shiftLeft_eq, maskE0_toNat, litToNat, Nat.reducePow, Nat.mod_eq_of_lt])
         omega))

set_option maxRecDepth 100000 in
/-- Solidity's checked addition at 0x4281: with `x` on top of `y`, it returns `y + x` for 54;
an overflow reverts. -/
theorem add_gas {d : Devm} {x y r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_4281_c35 o) :
    ∃ D, o = .returned D ∧ D.stack = (y + x) :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + 54 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · clear hm
    xdead
  · repeat ystep0
    fret
    exact ⟨D, rfl, hD, hr, hm, by omega⟩

set_option maxRecDepth 100000 in
theorem not31_and_toNat (x : B256) : (~~~(Bytes.toB256 [31]) &&& x).toNat = x.toNat / 32 * 32 := by
  have e : (~~~(Bytes.toB256 [31])).toNat = (Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 224]).toNat := by decide
  rw [B256.toNat_and, e, Nat.land_comm, ← B256.toNat_and, maskE0_toNat]

/-- The free pointer past an `n`-byte allocation at `fp`: the length word and `n` rounded up to
whole words. -/
theorem alloc_toNat (fp n : B256) (h : fp.toNat + n.toNat + 64 < 2 ^ 256) :
    (fp + (Bytes.toB256 [32] + (~~~(Bytes.toB256 [31]) &&& (Bytes.toB256 [31] + n)))).toNat =
      fp.toNat + 32 + (n.toNat + 31) / 32 * 32 := by
  have h31 : (Bytes.toB256 [31] + n).toNat = n.toNat + 31 := by
    rw [toNat_add_small] <;> rw [show (Bytes.toB256 [31]).toNat = 31 by decide] <;> omega
  have hm : (~~~(Bytes.toB256 [31]) &&& (Bytes.toB256 [31] + n)).toNat =
      (n.toNat + 31) / 32 * 32 := by
    rw [not31_and_toNat, h31]
  have hle : (n.toNat + 31) / 32 * 32 ≤ n.toNat + 31 := Nat.div_mul_le_self _ _
  have h2 : (Bytes.toB256 [32] + (~~~(Bytes.toB256 [31]) &&& (Bytes.toB256 [31] + n))).toNat =
      32 + (n.toNat + 31) / 32 * 32 := by
    rw [toNat_add_small (by rw [lit32, hm]; omega), lit32, hm]
  rw [toNat_add_small (by rw [h2]; omega), h2]
  omega

set_option maxRecDepth 100000 in
/-- **`_t` from its entry, with its frame** (0x1c3d, SLH-DSA's `T` over a WOTS public key):
with the free pointer `fp` at 0x40 and the endpoint buffer's length word `len` at `s0`, between
0x60 and `fp`, every run returns one word having lowered `adj` by exactly the constant work, the
zeroing `CALLDATACOPY` of `len + 22` bytes, the `MCOPY` of `len` bytes and `finish` on
`len + 22` bytes; every byte below `fp` ends as it was. -/
theorem t_frame {d : Devm} {s0 s1 s2 r fp len : B256} {img0 : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = s0 :: s1 :: s2 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img0) (hfpw : ImgWord img0 0x40 fp) (hL0 : ImgWord img0 s0.toNat len)
    (hs0 : 0x60 ≤ s0.toNat) (hs0f : s0.toNat + 32 ≤ fp.toNat)
    (hroom : fp.toNat + 2 * len.toNat + 0x2200 ≤ memCap)
    (run : RunX prog sevm d t_1c3d_c56 o) (hs1 : s1.toNat + 0xc0 ≤ memCap := by ztac)
    (hs2 : s2.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ Fr fp.toNat img0 D.memory ∧
      adj d = adj D + (662 + 3 * ceilDiv (len.toNat + 22) 32 + 3 * ceilDiv len.toNat 32 +
        hashGas (len.toNat + 22) (Bytes.toB256 [1])) := by
  have hg : adj d = adj d + 0 := rfl
  have hfp : fp.toNat < 2 ^ 64 := by omega
  have h40 : 0x40 ≤ fp.toNat := by omega
  have hlo : fp.toNat ≤ fp.toNat := Nat.le_refl _
  -- the checkpoint and the packed address
  repeat ystep0
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  fjump
  repeat ystep0
  rw [ImgWord.read hL0] at hs
  -- n = len + 22, checked
  have h' := yn_callS rfl run hs hr hm (fun hs hr hm run => add_gas hs hr hm run)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  have hn : (len + Bytes.toB256 [22]).toNat = len.toNat + 22 := by
    rw [toNat_add_small (by rw [show (Bytes.toB256 [22]).toNat = 22 by decide]; omega),
      show (Bytes.toB256 [22]).toNat = 22 by decide]
  repeat ystep0
  fbranch
  · clear hm
    xdead
  -- the length word at fp
  repeat ystep0
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  obtain ⟨img, hm, hL, hF, k1, k2⟩ : ∃ img, MemOk d.memory img ∧
      ImgWord img fp.toNat (len + Bytes.toB256 [22]) ∧ ImgWord img 0x40 fp ∧
      Keep 0 0x40 img0 img ∧ Keep 0x60 fp.toNat img0 img :=
    ⟨_, hm, ImgWord.write_self _ _ _, ImgWord.write_other hfpw (by omega),
      (Keep.refl _ _ _).write (.inl h40), (Keep.refl _ _ _).write (.inl (Nat.le_refl _))⟩
  -- the free pointer past the padded bytes
  repeat ystep0
  obtain ⟨fp2, hq⟩ : ∃ v : B256, fp + (Bytes.toB256 [32] + (~~~(Bytes.toB256 [31]) &&&
      (Bytes.toB256 [31] + (len + Bytes.toB256 [22])))) = v := ⟨_, rfl⟩
  rw [hq] at hs
  have hfp2 : fp2.toNat = fp.toNat + 32 + (len.toNat + 22 + 31) / 32 * 32 := by
    rw [← hq, alloc_toNat _ _ (by rw [hn]; omega), hn]
  have hfp2' : (len.toNat + 22 + 31) / 32 * 32 ≤ len.toNat + 22 + 31 := Nat.div_mul_le_self _ _
  have hfp2'' : len.toNat + 22 ≤ (len.toNat + 22 + 31) / 32 * 32 := by omega
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  rw [show (Bytes.toB256 [64]).toNat = 64 by decide] at hm
  obtain ⟨img, hm, hL, hF, k1, k2⟩ : ∃ img', MemOk d.memory img' ∧
      ImgWord img' fp.toNat (len + Bytes.toB256 [22]) ∧ ImgWord img' 0x40 fp2 ∧
      Keep 0 0x40 img0 img' ∧ Keep 0x60 fp.toNat img0 img' :=
    ⟨_, hm, ImgWord.write_below hL (by rw [B256.length_toBytes]; omega), ImgWord.write_self _ _ _,
      k1.write (.inl (Nat.le_refl _)), k2.write (.inr (Nat.le_of_eq (by rw [B256.length_toBytes])))⟩
  -- zero the message: n is never 0
  repeat ystep0
  fbranchTo
  swap
  · exfalso
    have h0 := congrArg B256.toNat (eqCheck_ne_zero hw)
    rw [hn, B256.toNat_zero] at h0
    omega
  repeat ystep0
  have h' := ys_calldatacopy run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  obtain ⟨img, hm, hL, hF, k1, k2⟩ : ∃ img', MemOk d.memory img' ∧
      ImgWord img' fp.toNat (len + Bytes.toB256 [22]) ∧ ImgWord img' 0x40 fp2 ∧
      Keep 0 0x40 img0 img' ∧ Keep 0x60 fp.toNat img0 img' :=
    ⟨_, hm, ImgWord.write_other hL (addr_ge (Nat.le_refl _) hfp (by decide) (by decide)),
      ImgWord.write_other hF (addr_ge h40 hfp (by decide) (by decide)),
      k1.write (.inl (by addr_tac)), k2.write (.inl (by addr_tac))⟩
  -- the packed address at fp + 32
  repeat ystep0
  hstore
  -- the endpoints at fp + 54
  repeat ystep0
  rw [ImgWord.read (k2.imgWord hL0 hs0 hs0f)] at hs
  have h' := ys_mcopy run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  obtain ⟨img, hm, hL, hF, k1, k2⟩ : ∃ img', MemOk d.memory img' ∧
      ImgWord img' fp.toNat (len + Bytes.toB256 [22]) ∧ ImgWord img' 0x40 fp2 ∧
      Keep 0 0x40 img0 img' ∧ Keep 0x60 fp.toNat img0 img' :=
    ⟨_, hm, ImgWord.write_other hL (addr_ge (Nat.le_refl _) hfp (by decide) (by decide)),
      ImgWord.write_other hF (addr_ge h40 hfp (by decide) (by decide)),
      k1.write (.inl (by addr_tac)), k2.write (.inl (by addr_tac))⟩
  -- finish
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      Fr fp2.toNat img D.memory ∧
      adj d₁ = adj D + (90 + hashGas (len + Bytes.toB256 [22]).toNat (Bytes.toB256 [1])))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ := finish_gas hs hr hm hF hL
        (by omega) (by omega) run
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
  rw [hn] at hg
  refine ⟨D, _, rfl, hD, hr, ⟨_, hm, kf⟩, ?_⟩
  generalize hashGas (len.toNat + 22) (Bytes.toB256 [1]) = H at hg ⊢
  generalize ceilDiv (len.toNat + 22) 32 = c1 at hg ⊢
  generalize ceilDiv len.toNat 32 = c2 at hg ⊢
  rw [hg]
  ring

/-- `_t` over the 1,224 endpoint bytes of one WOTS public key costs 331,312 adjusted gas. -/
theorem t_gas_value : 662 + 3 * ceilDiv (1224 + 22) 32 + 3 * ceilDiv 1224 32 +
    hashGas (1224 + 22) (Bytes.toB256 [1]) = 331312 := by
  show 662 + 3 * ceilDiv 1246 32 + 3 * ceilDiv 1224 32 + hashGas 1246 (Bytes.toB256 [1]) = 331312
  rw [(hashGas_padded (by decide)).2.2.2.2]
  decide


/-! ## The XMSS layer -/

/-- What `_xmss` leaves of the image `img0` it found while it runs: every byte below the free
pointer's slot at 0x40, from 0x60 up to its address words at `base + 0x40`, and from `base + 0xc0`
up to the endpoint buffer at `fp0`.  Its stores go to the free pointer's slot, the four address
words and the buffer, and its callees keep everything below the free pointer. -/
def XKeep (base fp0 : Nat) (img0 img : Bytes) : Prop :=
  base + 0xc0 ≤ fp0 ∧ Keep 0 0x40 img0 img ∧ Keep 0x60 (base + 0x40) img0 img ∧
    Keep (base + 0xc0) fp0 img0 img

theorem XKeep.refl {base fp0 : Nat} (h : base + 0xc0 ≤ fp0) (img : Bytes) :
    XKeep base fp0 img img :=
  ⟨h, Keep.refl _ _ _, Keep.refl _ _ _, Keep.refl _ _ _⟩

/-- A write at or above the endpoint buffer. -/
theorem XKeep.write_above {base fp0 k : Nat} {img0 img xs : Bytes} (h : XKeep base fp0 img0 img)
    (hk : fp0 ≤ k) : XKeep base fp0 img0 (Bytes.writeAt img k xs) :=
  ⟨h.1, h.2.1.write (.inl (by have := h.1; omega)), h.2.2.1.write (.inl (by have := h.1; omega)),
    h.2.2.2.write (.inl hk)⟩

/-- A word stored at the free pointer's slot, among the address words or in the buffer. -/
theorem XKeep.write_word {base fp0 k : Nat} {img0 img : Bytes} {w : B256}
    (h : XKeep base fp0 img0 img)
    (hk : k = 0x40 ∨ (base + 0x40 ≤ k ∧ k + 32 ≤ base + 0xc0) ∨ fp0 ≤ k) :
    XKeep base fp0 img0 (Bytes.writeAt img k w.toBytes) := by
  have h0 := h.1
  refine ⟨h.1, h.2.1.write ?_, h.2.2.1.write ?_, h.2.2.2.write ?_⟩ <;>
    rw [B256.length_toBytes] <;> omega

/-- A callee that keeps every byte below `lo ≥ fp0`. -/
theorem XKeep.frame {base fp0 lo : Nat} {img0 img img' : Bytes} (h : XKeep base fp0 img0 img)
    (hk : Keep 0 lo img img') (hlo : fp0 ≤ lo) : XKeep base fp0 img0 img' := by
  have h0 := h.1
  exact ⟨h.1, h.2.1.trans (hk.mono (Nat.zero_le _) (by omega)),
    h.2.2.1.trans (hk.mono (Nat.zero_le _) (by omega)),
    h.2.2.2.trans (hk.mono (Nat.zero_le _) hlo)⟩

/-- Putting back the free pointer `img0` held joins the two pieces below the address words. -/
theorem XKeep.restore {base fp0 : Nat} {img0 img : Bytes} {w : B256}
    (h : XKeep base fp0 img0 img) (hw : ImgWord img0 0x40 w) :
    Keep 0 (base + 0x40) img0 (Bytes.writeAt img 0x40 w.toBytes) ∧
      Keep (base + 0xc0) fp0 img0 (Bytes.writeAt img 0x40 w.toBytes) :=
  ⟨Keep.restore h.2.1 h.2.2.1 (by norm_num) hw,
    h.2.2.2.write (.inr (by rw [B256.length_toBytes]; omega))⟩

section XmssWalk

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}
  {base fp0 : Nat} {img0 : Bytes}

theorem ImgWord.write_apart {img xs : Bytes} {o n : Nat} {w : B256} (h : ImgWord img o w)
    (hd : o + 32 ≤ n ∨ n + xs.length ≤ o) : ImgWord (Bytes.writeAt img n xs) o w :=
  hd.elim (fun h1 => h.write_other h1) (fun h2 => h.write_below h2)

/-- A store that misses each of three words keeps them, and `_xmss`'s frame. -/
theorem w3_mstore {x y w₁ w₂ w₃ : B256} {m₁ m₂ m₃ : Nat}
    (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hw₁ : ImgWord img m₁ w₁) (hw₂ : ImgWord img m₂ w₂) (hw₃ : ImgWord img m₃ w₃)
    (hX : XKeep base fp0 img0 img)
    (hd₁ : m₁ + 32 ≤ x.toNat ∨ x.toNat + 32 ≤ m₁) (hd₂ : m₂ + 32 ≤ x.toNat ∨ x.toNat + 32 ≤ m₂)
    (hd₃ : m₃ + 32 ≤ x.toNat ∨ x.toNat + 32 ≤ m₃)
    (hx : x.toNat = 0x40 ∨ (base + 0x40 ≤ x.toNat ∧ x.toNat + 32 ≤ base + 0xc0) ∨ fp0 ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' m₁ w₁ ∧ ImgWord img' m₂ w₂ ∧ ImgWord img' m₃ w₃ ∧ XKeep base fp0 img0 img' ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hw₁.write_apart (by rw [B256.length_toBytes]; exact hd₁),
    hw₂.write_apart (by rw [B256.length_toBytes]; exact hd₂),
    hw₃.write_apart (by rw [B256.length_toBytes]; exact hd₃), hX.write_word hx, run'⟩

/-- A store that misses a word keeps it, and `_xmss`'s frame. -/
theorem w1_mstore {x y w₁ : B256} {m₁ : Nat}
    (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hw₁ : ImgWord img m₁ w₁) (hX : XKeep base fp0 img0 img)
    (hd₁ : m₁ + 32 ≤ x.toNat ∨ x.toNat + 32 ≤ m₁)
    (hx : x.toNat = 0x40 ∨ (base + 0x40 ≤ x.toNat ∧ x.toNat + 32 ≤ base + 0xc0) ∨ fp0 ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' m₁ w₁ ∧ XKeep base fp0 img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hw₁.write_apart (by rw [B256.length_toBytes]; exact hd₁),
    hX.write_word hx, run'⟩

end XmssWalk

set_option hygiene false in
/-- The side condition of a store that misses a word, by the address arithmetic. -/
macro "wtac" : tactic => `(tactic| first
  | (apply Or.inl
     (try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, SlhCount.mask32_toNat,
        SlhCount.mask32_right, Jaune.Nat.lo, litToNat, Nat.mod_eq_of_lt])
     omega)
  | (apply Or.inr
     (try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, SlhCount.mask32_toNat,
        SlhCount.mask32_right, Jaune.Nat.lo, litToNat, Nat.mod_eq_of_lt])
     omega))

/-- The frame side condition of a store in `_xmss`, by the address arithmetic. -/
macro "xtac" : tactic => `(tactic| (
  (try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, SlhCount.mask32_toNat,
     SlhCount.mask32_right, Jaune.Nat.lo, litToNat, Nat.mod_eq_of_lt])
  omega))

set_option hygiene false in
macro "wstore3" : tactic => `(tactic| (
  have h' := w3_mstore run hs hr hm hF hE hI hX (by wtac) (by wtac) (by wtac) (by xtac)
  clear run hs hr hm hF hE hI hX
  obtain ⟨d, img, hs, hc, hr, hm, hF, hE, hI, hX, run⟩ := h'; xfin))

set_option hygiene false in
macro "wstore1" : tactic => `(tactic| (
  have h' := w1_mstore run hs hr hm hF hX (by wtac) (by xtac)
  clear run hs hr hm hF hX
  obtain ⟨d, img, hs, hc, hr, hm, hF, hX, run⟩ := h'; xfin))

set_option maxRecDepth 100000 in
/-- Solidity's checked multiplication at 0x430a: with `x` on top of `y`, it returns `y * x`. -/
theorem mul_gas {d : Devm} {x y r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_430a_c34 o) :
    ∃ D, o = .returned D ∧ D.stack = (y * x) :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + 70 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · clear hm
    xdead
  · repeat ystep0
    fret
    refine ⟨D, rfl, hD, hr, hm, ?_⟩
    omega

set_option maxRecDepth 100000 in
/-- Checked `uint32` subtraction at 0x435c. -/
theorem sub32_gas {d : Devm} {a b r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = a :: b :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_435c_c33 o) :
    ∃ D, o = .returned D ∧ D.stack = ((Bytes.toB256 [255, 255, 255, 255] &&& a) -
        (Bytes.toB256 [255, 255, 255, 255] &&& b)) :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + 69 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · clear hm
    xdead
  · repeat ystep0
    fret
    refine ⟨D, rfl, hD, hr, hm, ?_⟩
    omega

set_option maxRecDepth 100000 in
/-- Checked `uint32` multiplication at 0x433d. -/
theorem mul32_gas {d : Devm} {a b r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = a :: b :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_433d_c32 o) :
    ∃ D, o = .returned D ∧ D.stack = ((Bytes.toB256 [255, 255, 255, 255] &&& b) *
        (Bytes.toB256 [255, 255, 255, 255] &&& a) &&& Bytes.toB256 [255, 255, 255, 255]) :: S ∧
      Ready D ∧ MemOk D.memory img ∧ adj d = adj D + 82 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · clear hm
    xdead
  · repeat ystep0
    fret
    refine ⟨D, rfl, hD, hr, hm, ?_⟩
    omega

set_option maxRecDepth 100000 in
/-- Checked `uint32` addition at 0x4321. -/
theorem add32_gas {d : Devm} {a b r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = a :: b :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_4321_c24 o) :
    ∃ D, o = .returned D ∧ D.stack = ((Bytes.toB256 [255, 255, 255, 255] &&& b) +
        (Bytes.toB256 [255, 255, 255, 255] &&& a)) :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + 69 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · clear hm
    xdead
  · repeat ystep0
    fret
    refine ⟨D, rfl, hD, hr, hm, ?_⟩
    omega

set_option hygiene false in
macro "hmul" : tactic => `(tactic| (
  have h' := yn_callS rfl run hs hr hm (fun hs hr hm run => mul_gas hs hr hm run)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc; clear h8 hc))

set_option hygiene false in
macro "hadd" : tactic => `(tactic| (
  have h' := yn_callS rfl run hs hr hm (fun hs hr hm run => add_gas hs hr hm run)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc; clear h8 hc))

set_option hygiene false in
macro "hsub32" : tactic => `(tactic| (
  have h' := yn_callS rfl run hs hr hm (fun hs hr hm run => sub32_gas hs hr hm run)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc; clear h8 hc))

set_option hygiene false in
macro "hmul32" : tactic => `(tactic| (
  have h' := yn_callS rfl run hs hr hm (fun hs hr hm run => mul32_gas hs hr hm run)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc; clear h8 hc))

set_option hygiene false in
macro "hadd32" : tactic => `(tactic| (
  have h' := yn_callS rfl run hs hr hm (fun hs hr hm run => add32_gas hs hr hm run)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc; clear h8 hc))

/-- The adjusted gas of the WOTS chains `c` to `c + k - 1` of a layer with `lengths` word `L`. -/
def chainsGas (L : B256) : Nat → Nat → Nat
  | _, 0 => 0
  | c, k + 1 => chainGas (startNibble L c) + chainsGas L (c + 1) k

theorem chainsGas_eq (L : B256) : ∀ (k c : Nat),
    chainsGas L c k = ((List.range k).map fun i => chainGas (startNibble L (c + i))).sum
  | 0, c => rfl
  | k + 1, c => by
    rw [chainsGas, chainsGas_eq L k (c + 1), List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 2
    omega

theorem lit4c8 : (Bytes.toB256 [4, 200]).toNat = 1224 := by decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- The chain loop at 0x1d96: chain `chain` on top, `k` chains to go, each `K` plus its
`_chain`; the endpoints sit at `fp0` (length word 1,224), the free pointer `fp1` past them, the
tree index word at `base + 0x60` below. -/
theorem xmss_loop_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) (L : B256) : ∀ (k : Nat) {d : Devm}
    {chain x3 off base hsh sl so r fp0 fp1 idx : B256} {img img0 : Bytes} {S : List B256}
    {o : Outcome},
    chain.toNat + k = 51 →
    d.stack = chain :: fp0 :: fp0 :: x3 :: off :: base :: L :: hsh :: sl :: so :: r :: S →
    Ready d → MemOk d.memory img → ImgWord img 0x40 fp1 →
    ImgWord img fp0.toNat (Bytes.toB256 [4, 200]) → ImgWord img (base.toNat + 0x60) idx →
    XKeep base.toNat fp0.toNat img0 img →
    fp1.toNat = fp0.toNat + 0x500 → fp0.toNat + 0x3100 ≤ memCap → hsh.toNat + 0x40 ≤ memCap →
    0x60 ≤ base.toNat →
    base.toNat + 0xc0 ≤ fp0.toNat →
    RunX prog sevm d t_1d96_c99 o →
    ∃ d' c' img', d'.stack = c' :: fp0 :: fp0 :: x3 :: off :: base :: L :: hsh :: sl :: so :: r :: S ∧
      Ready d' ∧ MemOk d'.memory img' ∧ ImgWord img' 0x40 fp1 ∧
      ImgWord img' fp0.toNat (Bytes.toB256 [4, 200]) ∧ ImgWord img' (base.toNat + 0x60) idx ∧
      XKeep base.toNat fp0.toNat img0 img' ∧
      adj d = adj d' + (659 * k + 32 + chainsGas L chain.toNat k) ∧ RunX prog sevm d' t_1e30_c99 o := by
  intro k
  induction k with
  | zero =>
    intro d chain x3 off base hsh sl so r fp0 fp1 idx img img0 S o hk hs hr hm hF hE hI hX hfp1
      hroom hhsh hb hbf run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [51]).toNat = 51 by decide] at this
      omega
    · exact ⟨d, chain, img, hs, hr, hm, hF, hE, hI, hX, by simp only [chainsGas]; omega, run⟩
  | succ k ih =>
    intro d chain x3 off base hsh sl so r fp0 fp1 idx img img0 S o hk hs hr hm hF hE hI hX hfp1
      hroom hhsh hb hbf run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [51]).toNat = 51 by decide] at hlt
      have hc50 : chain.toNat ≤ 50 := by omega
      repeat ystep0
      hmul
      repeat ystep0
      hadd
      repeat ystep0
      wstore3
      repeat ystep0
      hsub32
      repeat ystep0
      hmul32
      repeat ystep0
      rw [shift_toNat hc50] at hs
      have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
          Fr fp1.toNat img D.memory ∧ adj d₁ = adj D + chainGas (startWord L chain.toNat).toNat)
        rfl run hs hr hm
        (fun hs hr hm run => by
          obtain ⟨D, w, ho, hD, hrD, hFD, hgD⟩ :=
            chain_gas hpre hfork hs (startWord_le L _) hr hm hF (by omega) run
          exact ⟨D, ho, w, hD, hrD, hFD, hgD⟩)
      clear run hs hr hm
      obtain ⟨d₁, d, h8, ⟨w, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
      replace hg := acc_call hg h8 hc
      clear h8 hc
      replace hF := hk'.imgWord hF (Nat.zero_le _) (by omega)
      replace hE := hk'.imgWord hE (Nat.zero_le _) (by omega)
      replace hI := hk'.imgWord hI (Nat.zero_le _) (by omega)
      replace hX := hX.frame hk' (by omega)
      clear hk'
      repeat ystep0
      hmul
      repeat ystep0
      wstore3
      fjump
      repeat ystep0
      fjump
      have h1 : (Bytes.toB256 [1] + chain).toNat = chain.toNat + 1 := by
        rw [toNat_add_small] <;> rw [lit1] <;> omega
      obtain ⟨d', c', img', hs', hr', hm', hF', hE', hI', hX', hg', run'⟩ :=
        ih (by omega) hs hr hm hF hE hI hX hfp1 hroom hhsh hb hbf run
      refine ⟨d', c', img', hs', hr', hm', hF', hE', hI', hX', ?_, run'⟩
      rw [h1] at hg'
      rw [startWord_toNat] at hg
      rw [hg, hg', chainsGas]
      ring
    · have := ge_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [51]).toNat = 51 by decide] at this
      omega

/-- The authentication-path bits the loop at 0x1e6b reads, as it shifts the tree index: bit `t`
of `i` for `t < k`, each counted as 1 when set. -/
def authBits (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => i % 2 + authBits (i / 2 % 2 ^ 31) k

theorem authBits_le (i k : Nat) : authBits i k ≤ k := by
  induction k generalizing i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h1 := ih (i / 2 % 2 ^ 31)
    have h2 : i % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [authBits]
    omega

theorem and1_toNat (x : B256) : (x &&& Bytes.toB256 [1]).toNat = x.toNat % 2 := by
  rw [B256.toNat_and, show (Bytes.toB256 [1]).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The loop's next index: `uint31(i >> 1)`. -/
theorem shr1_toNat (i : B256) :
    (Bytes.toB256 [127, 255, 255, 255] &&& i >>> (Bytes.toB256 [1]).toNat).toNat =
      i.toNat / 2 % 2 ^ 31 := by
  rw [B256.toNat_and, toNat_shiftRight, show (Bytes.toB256 [1]).toNat = 1 by decide, pow_one,
    Nat.land_comm, show (Bytes.toB256 [127, 255, 255, 255]).toNat = 2 ^ 31 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

set_option hygiene false in
/-- A call of `_h` under the free pointer `fp1`, keeping the word at 0x40. -/
macro "hcallh" : tactic => `(tactic| (
  strw (hX.2.2.1.imgWord hST (by omega) (by omega))
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
      Fr fp1.toNat img D.memory ∧ adj d₁ = adj D + (549 + hashGas 70 (Bytes.toB256 [1])))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hFD, hgD⟩ := h_frame hs hr hm hF (by omega) (by omega) run
      exact ⟨D, ho, w, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by omega)
  replace hX := hX.frame hk' (by omega)
  clear hk'))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- The authentication-path loop at 0x1e6b: level `j` on top, `k` levels to go, the shifted tree
index `i` below it; each level is `_h` plus a constant, 11 more when the index bit is set. -/
theorem xmss_auth_gas : ∀ (k : Nat) {d : Devm}
    {j i fp0 v off base L hsh sl so r fp1 pst : B256} {img img0 : Bytes} {S : List B256}
    {o : Outcome},
    j.toNat + k = 9 →
    d.stack = j :: i :: fp0 :: fp0 :: v :: off :: base :: L :: hsh :: sl :: so :: r :: S →
    Ready d → MemOk d.memory img → ImgWord img 0x40 fp1 → XKeep base.toNat fp0.toNat img0 img →
    fp1.toNat + 0x2200 ≤ memCap → hsh.toNat + 0x40 ≤ memCap → base.toNat + 0xc0 ≤ fp1.toNat →
    fp0.toNat ≤ fp1.toNat → ImgWord img0 (hsh.toNat + 0x20) pst → pst.toNat + 64 ≤ memCap →
    0x40 ≤ hsh.toNat → hsh.toNat ≤ base.toNat →
    RunX prog sevm d t_1e6b_c99 o →
    ∃ d' j' i' v' img', d'.stack = j' :: i' :: fp0 :: fp0 :: v' :: off :: base :: L :: hsh ::
        sl :: so :: r :: S ∧
      Ready d' ∧ MemOk d'.memory img' ∧ ImgWord img' 0x40 fp1 ∧ XKeep base.toNat fp0.toNat img0 img' ∧
      adj d = adj d' + (35737 * k + 32 + 11 * authBits i.toNat k) ∧ RunX prog sevm d' t_1f1b_c99 o := by
  intro k
  induction k with
  | zero =>
    intro d j i fp0 v off base L hsh sl so r fp1 pst img img0 S o hk hs hr hm hF hX hfp hhsh hbf h01
      hST hstp hh40 hhb run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [9]).toNat = 9 by decide] at this
      omega
    · exact ⟨d, j, i, v, img, hs, hr, hm, hF, hX, by simp only [authBits]; omega, run⟩
  | succ k ih =>
    intro d j i fp0 v off base L hsh sl so r fp1 pst img img0 S o hk hs hr hm hF hX hfp hhsh hbf h01
      hST hstp hh40 hhb run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [9]).toNat = 9 by decide] at hlt
      have hj8 : j.toNat ≤ 8 := by omega
      repeat ystep0
      hmul
      repeat ystep0
      hadd
      repeat ystep0
      hadd
      repeat ystep0
      hadd32
      repeat ystep0
      wstore1
      repeat ystep0
      wstore1
      repeat ystep0
      fbranch
      · have hodd : i.toNat % 2 = 1 := by
          have h0 := eqCheck_eq_zero hw
          have h2 : i.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
          by_contra hne
          exact h0 (B256.toNat_inj _ _ (by rw [and1_toNat, B256.toNat_zero]; omega))
        repeat ystep0
        hcallh
        repeat ystep0
        fjump
        repeat ystep0
        fjump
        have h1 : (Bytes.toB256 [1] + j).toNat = j.toNat + 1 := by
          rw [toNat_add_small] <;> rw [lit1] <;> omega
        obtain ⟨d', j', i', v', img', hs', hr', hm', hF', hX', hg', run'⟩ :=
          ih (by omega) hs hr hm hF hX hfp hhsh hbf h01 hST hstp hh40 hhb run
        refine ⟨d', j', i', v', img', hs', hr', hm', hF', hX', ?_, run'⟩
        rw [shr1_toNat] at hg'
        rw [h_gas_value] at hg
        rw [hg, hg', authBits, hodd]
        ring
      · have hev : i.toNat % 2 = 0 := by
          have h0 := congrArg B256.toNat (eqCheck_ne_zero hw)
          rwa [and1_toNat, B256.toNat_zero] at h0
        repeat ystep0
        hcallh
        repeat ystep0
        fjump
        have h1 : (Bytes.toB256 [1] + j).toNat = j.toNat + 1 := by
          rw [toNat_add_small] <;> rw [lit1] <;> omega
        obtain ⟨d', j', i', v', img', hs', hr', hm', hF', hX', hg', run'⟩ :=
          ih (by omega) hs hr hm hF hX hfp hhsh hbf h01 hST hstp hh40 hhb run
        refine ⟨d', j', i', v', img', hs', hr', hm', hF', hX', ?_, run'⟩
        rw [shr1_toNat] at hg'
        rw [h_gas_value] at hg
        rw [hg, hg', authBits, hev]
        ring
    · have := ge_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [9]).toNat = 9 by decide] at this
      omega

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic _root_.Lean.Meta in
/-- `ywalk_to t` steps the memory walk until the run's tree is the constant `t`. -/
elab "ywalk_to " c:ident : tactic => do
  let target ← realizeGlobalConstNoOverloadWithInfo c
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "ywalk_to: no fuel left"
    | fuel + 1 => do
      let stop ← withMainContext do
        let decl ← getLocalDeclFromUserName `run
        let ty ← instantiateMVars decl.type
        let args := ty.getAppArgs
        return args.size > 3 && args[3]!.isConstOf target
      if stop then return
      evalTactic (← `(tactic| ystep0))
      loop fuel
  loop 100000

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`_xmss` from its entry, with its frame** (0x1d6d): with the free pointer `fp0` at 0x40 and
the address words at `base` below it, every run returns one word having lowered `adj` by exactly
a constant, the 51 chains from their start digits in the `lengths` word `L`, and 11 for each set
bit among the low nine bits of the tree index word at `base + 0x60`.  Every byte below the
address words at `base + 0x40`, and from `base + 0xc0` up to `fp0`, ends as it was: the free
pointer is put back. -/
theorem xmss_frame (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {off base L hsh sl so r fp0 idx pst : B256}
    {img0 : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = off :: base :: L :: hsh :: sl :: so :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img0) (hfpw : ImgWord img0 0x40 fp0)
    (hI : ImgWord img0 (base.toNat + 0x60) idx) (hb : 0x60 ≤ base.toNat)
    (hbf : base.toNat + 0xc0 ≤ fp0.toNat) (hroom : fp0.toNat + 0x3100 ≤ memCap)
    (run : RunX prog sevm d t_1d6d_c91 o) (hST : ImgWord img0 (hsh.toNat + 0x20) pst) (hstp : pst.toNat + 64 ≤ memCap)
    (hh40 : 0x40 ≤ hsh.toNat) (hhb : hsh.toNat ≤ base.toNat)
    (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ Keep 0 (base.toNat + 0x40) img0 img' ∧
        Keep (base.toNat + 0xc0) fp0.toNat img0 img') ∧
      adj d = adj D + (687009 + ((List.range 51).map fun c => chainGas (startNibble L c)).sum +
        11 * authBits idx.toNat 9) := by
  have hg : adj d = adj d + 0 := rfl
  have hX : XKeep base.toNat fp0.toNat img0 img0 := XKeep.refl hbf img0
  -- the length word at fp0
  repeat ystep0
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  obtain ⟨img, hm, hE, hF, hI, hX⟩ : ∃ img', MemOk d.memory img' ∧
      ImgWord img' fp0.toNat (Bytes.toB256 [4, 200]) ∧ ImgWord img' 0x40 fp0 ∧
      ImgWord img' (base.toNat + 0x60) idx ∧ XKeep base.toNat fp0.toNat img0 img' :=
    ⟨_, hm, ImgWord.write_self _ _ _, hfpw.write_apart (.inl (by omega)),
      hI.write_apart (.inl (by omega)), hX.write_above (Nat.le_refl _)⟩
  -- the free pointer past the 1,280-byte buffer
  repeat ystep0
  obtain ⟨fp1, hq⟩ : ∃ v : B256, fp0 + Bytes.toB256 [5, 0] = v := ⟨_, rfl⟩
  rw [hq] at hs
  have hfp1 : fp1.toNat = fp0.toNat + 0x500 := by
    rw [← hq, toNat_add_small (by rw [show (Bytes.toB256 [5, 0]).toNat = 0x500 by decide]; omega),
      show (Bytes.toB256 [5, 0]).toNat = 0x500 by decide]
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  rw [show (Bytes.toB256 [64]).toNat = 64 by decide] at hm
  obtain ⟨img, hm, hE, hF, hI, hX⟩ : ∃ img', MemOk d.memory img' ∧
      ImgWord img' fp0.toNat (Bytes.toB256 [4, 200]) ∧ ImgWord img' 0x40 fp1 ∧
      ImgWord img' (base.toNat + 0x60) idx ∧ XKeep base.toNat fp0.toNat img0 img' :=
    ⟨_, hm, hE.write_apart (.inr (by rw [B256.length_toBytes]; omega)), ImgWord.write_self _ _ _,
      hI.write_apart (.inr (by rw [B256.length_toBytes]; omega)), hX.write_word (.inl rfl)⟩
  -- the zeroed endpoint bytes
  repeat ystep0
  have h' := ys_calldatacopy run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  obtain ⟨img, hm, hE, hF, hI, hX⟩ : ∃ img', MemOk d.memory img' ∧
      ImgWord img' fp0.toNat (Bytes.toB256 [4, 200]) ∧ ImgWord img' 0x40 fp1 ∧
      ImgWord img' (base.toNat + 0x60) idx ∧ XKeep base.toNat fp0.toNat img0 img' :=
    ⟨_, hm, hE.write_apart (by wtac), hF.write_apart (by wtac), hI.write_apart (by wtac),
      hX.write_above (by xtac)⟩
  -- the 51 chains
  ywalk_to t_1d96_c91
  have h' := xmss_loop_gas hpre hfork L 51 (by decide) hs hr hm hF hE hI hX hfp1 (by omega) hhsh hb hbf
    run
  clear run hs hr hm hF hE hI hX
  obtain ⟨d, c, img, hs, hr, hm, hF, hE, hI, hX, hg', run⟩ := h'
  rw [hg', Nat.add_assoc, show (Bytes.toB256 []).toNat = 0 by decide] at hg
  clear hg'
  -- the public key: `_t` over the endpoints
  repeat ystep0
  wstore3
  repeat ystep0
  wstore3
  repeat ystep0
  wstore3
  repeat ystep0
  strw (hX.2.2.1.imgWord hST (by omega) (by omega))
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
      Fr fp1.toNat img D.memory ∧ adj d₁ = adj D + 331312)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hFD, hgD⟩ :=
        t_frame hs hr hm hF hE (by omega) (by omega) (by rw [lit4c8]; omega) run
      rw [lit4c8, t_gas_value] at hgD
      exact ⟨D, ho, w, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by omega)
  replace hI := hk'.imgWord hI (Nat.zero_le _) (by omega)
  replace hX := hX.frame hk' (by omega)
  clear hk' hE
  -- the tree index, and the authentication path
  repeat ystep0
  have h60 : (base + Bytes.toB256 [96]).toNat = base.toNat + 0x60 := by
    rw [toNat_add_small (by rw [show (Bytes.toB256 [96]).toNat = 0x60 by decide]; omega),
      show (Bytes.toB256 [96]).toNat = 0x60 by decide]
  rw [h60, ImgWord.read hI] at hs
  clear hI
  wstore1
  repeat ystep0
  wstore1
  ywalk_to t_1e6b_c99
  have h' := xmss_auth_gas 9 (by decide) hs hr hm hF hX (by omega) hhsh (by omega) (by omega) hST
    hstp hh40 hhb run
  clear run hs hr hm hF hX
  obtain ⟨d, j, i, v, img, hs, hr, hm, hF, hX, hg', run⟩ := h'
  rw [hg', Nat.add_assoc] at hg
  clear hg'
  -- put the free pointer back and return
  repeat ystep0
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide] at hm
  have kf := hX.restore hfpw
  repeat ystep0
  fret
  refine ⟨D, _, rfl, hD, hr, ⟨_, hm, kf.1, kf.2⟩, ?_⟩
  rw [chainsGas_eq] at hg
  simp only [Nat.zero_add] at hg
  generalize ((List.range 51).map fun c => chainGas (startNibble L c)).sum = C at hg ⊢
  generalize authBits idx.toNat 9 = A at hg ⊢
  rw [show ceilDiv (Bytes.toB256 [4, 200]).toNat 32 = 39 by rw [lit4c8]; decide] at hg
  rw [hg]
  ring

/-- **`_xmss` from its entry** (0x1d6d): the cost of `xmss_frame`. -/
theorem xmss_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {off base L hsh sl so r fp0 idx pst : B256}
    {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = off :: base :: L :: hsh :: sl :: so :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp0)
    (hI : ImgWord img (base.toNat + 0x60) idx) (hb : 0x60 ≤ base.toNat)
    (hbf : base.toNat + 0xc0 ≤ fp0.toNat) (hroom : fp0.toNat + 0x3100 ≤ memCap)
    (run : RunX prog sevm d t_1d6d_c91 o) (hST : ImgWord img (hsh.toNat + 0x20) pst) (hstp : pst.toNat + 64 ≤ memCap)
    (hh40 : 0x40 ≤ hsh.toNat) (hhb : hsh.toNat ≤ base.toNat)
    (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧
      adj d = adj D + (687009 + ((List.range 51).map fun c => chainGas (startNibble L c)).sum +
        11 * authBits idx.toNat 9) := by
  obtain ⟨D, w, ho, hD, hrD, -, hgD⟩ := xmss_frame hpre hfork hs hr hm hfpw hI hb hbf hroom run hST hstp hh40 hhb
  exact ⟨D, w, ho, hD, hrD, hgD⟩

end Blanc.Lift.BrainChain.SlhGas
