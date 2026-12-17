import Blanc.Lift.BrainChain.SlhGas.Sha512

/-!
# SHA-512 in three lanes: `finishTriple` and `compressTriple`

The FORS tree climb hashes three 70-byte blocks at once.  `Sha512Prefix.finishTriple` (0x251f)
packs the three lanes into one word per SHA-512 word, 80 bits a lane, and `compressTriple`
(0x2811) runs one compression over them: the message schedule (0x284a, four words a pass,
sixteen passes) and the rounds (0x2f0c, eight a pass, ten passes).  Every instruction there has a
fixed charge and the loops run a fixed number of times, so the cost is a constant: 49,225 for the
compression, 52,932 for `finishTriple` with it.

`finishTriple` takes its constant table at the free pointer `fp` with a `CODECOPY`, writes its
working area above it, and puts `fp` back at the end, so every byte below `fp` is as it was.  A
block whose length is not 70 only reverts.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm}

set_option maxHeartbeats 2000000

/-! ## `CODECOPY` and a frame around the free pointer's slot -/

section CodeCopy

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}

/-- A code copy lays the code slice over the image. -/
theorem ys_codecopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .codecopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory (Bytes.writeAt img x.toNat
        (sevm.code.sliceD y.toNat z.toNat (Linst.toUInt8 .stop))) ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_codecopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_codecopy h
  exact ⟨_, rfl, hc, ready_St hr, ⟨Mem.Reads.write hm.2.1 hm.1 _ _, Mem.Wf.write hm.2.1 _ _,
    Mem.size_write_cap (n := x.toNat)
      (xs := sevm.code.sliceD y.toNat z.toNat (Linst.toUInt8 .stop)) hm.2.2
      (by rw [ByteArray.length_sliceD]; exact hz)⟩, run'⟩

end CodeCopy

/-- Every byte below the free pointer's slot at 0x40, and from 0x60 up to `lo`. -/
def KeepX (lo : Nat) (img0 img : Bytes) : Prop := Keep 0 0x40 img0 img ∧ Keep 0x60 lo img0 img

theorem KeepX.refl (lo : Nat) (img : Bytes) : KeepX lo img img := ⟨Keep.refl _ _ _, Keep.refl _ _ _⟩

theorem KeepX.of_keep {lo : Nat} {img0 img : Bytes} (h : Keep 0 lo img0 img) (h60 : 0x60 ≤ lo) :
    KeepX lo img0 img :=
  ⟨h.mono (Nat.zero_le _) (by omega), h.mono (by omega) (Nat.le_refl _)⟩

theorem KeepX.write_above {lo k : Nat} {img0 img xs : Bytes} (h : KeepX lo img0 img)
    (h60 : 0x60 ≤ lo) (hk : lo ≤ k) : KeepX lo img0 (Bytes.writeAt img k xs) :=
  ⟨h.1.write (.inl (by omega)), h.2.write (.inl hk)⟩

theorem KeepX.write_fp {lo : Nat} {img0 img : Bytes} (h : KeepX lo img0 img) (w : B256) :
    KeepX lo img0 (Bytes.writeAt img 0x40 w.toBytes) :=
  ⟨h.1.write (.inl (Nat.le_refl _)), h.2.write (.inr (by rw [B256.length_toBytes]))⟩

theorem KeepX.trans {lo : Nat} {img0 img1 img2 : Bytes} (h1 : KeepX lo img0 img1)
    (h2 : KeepX lo img1 img2) : KeepX lo img0 img2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem KeepX.mono {lo lo' : Nat} {img0 img : Bytes} (h : KeepX lo img0 img) (hl : lo' ≤ lo) :
    KeepX lo' img0 img := ⟨h.1, h.2.mono (Nat.le_refl _) hl⟩

/-- A callee that keeps every byte below `lo' ≥ lo`. -/
theorem KeepX.frame {lo lo' : Nat} {img0 img img' : Bytes} (h : KeepX lo img0 img)
    (hk : Keep 0 lo' img img') (hlo : lo ≤ lo') (h60 : 0x60 ≤ lo') : KeepX lo img0 img' :=
  h.trans ((KeepX.of_keep hk h60).mono hlo)

/-- Putting back the word `img0` held at 0x40 joins the two pieces. -/
theorem KeepX.restore {lo : Nat} {img0 img : Bytes} {w : B256} (h : KeepX lo img0 img)
    (hw : ImgWord img0 0x40 w) : Keep 0 lo img0 (Bytes.writeAt img 0x40 w.toBytes) :=
  Keep.restore h.1 h.2 (by norm_num) hw

/-- Both images hold the same word at 0x40: the two pieces join. -/
theorem KeepX.close {lo : Nat} {img0 img : Bytes} {w : B256} (h : KeepX lo img0 img)
    (h0 : ImgWord img0 0x40 w) (h1 : ImgWord img 0x40 w) : Keep 0 lo img0 img := by
  intro i _ hi
  by_cases ha : i < 0x40
  · exact h.1 i (Nat.zero_le _) ha
  by_cases hb : 0x60 ≤ i
  · exact h.2 i hb hi
  have e := congrArg (fun l => List.getD l (i - 0x40) (0 : UInt8)) (h1.trans h0.symm)
  rw [getD_sliceD_cases, getD_sliceD_cases] at e
  simp only [show i - 0x40 < 32 by omega, ↓reduceIte, show 0x40 + (i - 0x40) = i by omega] at e
  exact e

/-- `x + c` and `c + x` without wrap-around. -/
theorem add_both {x c : B256} (h : x.toNat + c.toNat < 2 ^ 256) :
    (x + c).toNat = x.toNat + c.toNat ∧ (c + x).toNat = x.toNat + c.toNat :=
  ⟨toNat_add_small h, by rw [toNat_add_small (by omega)]; omega⟩

section KStep

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img img0 : Bytes}
  {lo : Nat}

theorem ks_mstore {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, run'⟩

theorem ks_calldatacopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ KeepX lo img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_calldatacopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, run'⟩

theorem ks_codecopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .codecopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ KeepX lo img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_codecopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, run'⟩

/-- A store to the free pointer's slot. -/
theorem ks_mstore_fp {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hx : x.toNat = 0x40)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ ImgWord img' 0x40 y ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  rw [hx] at hm'
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_fp y, ImgWord.write_self _ _ _, run'⟩

end KStep

/-- A store address at or above the frame bound: `addr_tac`, or the address arithmetic with
products and the bounds in context. -/
macro "ktac" : tactic => `(tactic| first
  | addr_tac
  | ((try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, B256.toNat_sub, Jaune.Nat.lo,
        litToNat, Nat.mod_eq_of_lt])
     omega))

set_option hygiene false in
/-- A store or copy above `lo`, keeping `hkx : KeepX lo img0 img`; `h60 : 0x60 ≤ lo` in context. -/
macro "kstore" : tactic => `(tactic| first
  | (have h' := ks_mstore run hs hr hm hkx h60 (by ktac)
     clear run hs hr hm hkx; obtain ⟨d, img, hs, hc, hr, hm, hkx, run⟩ := h'; xfin)
  | (have h' := ks_calldatacopy run hs hr hm hkx h60 (by ktac)
     clear run hs hr hm hkx; obtain ⟨d, img, hs, hc, hr, hm, hkx, run⟩ := h'; xfin)
  | (have h' := ks_codecopy run hs hr hm hkx h60 (by ktac)
     clear run hs hr hm hkx; obtain ⟨d, img, hs, hc, hr, hm, hkx, run⟩ := h'; xfin))

/-- One step of a walk keeping `KeepX`. -/
macro "kstep" : tactic => `(tactic| first | ystep0 | kstore)

/-- Repeat `kstep`. -/
macro "kwalk" : tactic => `(tactic| repeat kstep)

/-! ## `compressTriple` -/

theorem lit0c00 : (Bytes.toB256 [12, 0]).toNat = 0xc00 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The round loop at 0x2f0c: counter `kw` on top, `k` passes of eight rounds to go, each 2,776;
leaving it adds the state back, packs the three lane digests and returns (349).  It only
loads. -/
theorem trounds_gas : ∀ (k : Nat) {d : Devm}
    {kw x1 x2 x3 x4 x5 x6 x7 x8 z1 z2 z3 base r : B256} {S : List B256} {o : Outcome}
    {img : Bytes},
    kw.toNat + 0x100 * k = base.toNat + 0x1e00 → base.toNat + 0x2000 ≤ memCap →
    d.stack = kw :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: z1 :: z2 :: z3 :: base :: r ::
      S → Ready d → MemOk d.memory img → RunX prog sevm d t_2f0c_c68 o →
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      MemOk D.memory img ∧ adj d = adj D + (2776 * k + 349) := by
  intro k
  induction k with
  | zero =>
    intro d kw x1 x2 x3 x4 x5 x6 x7 x8 z1 z2 z3 base r S o img hk hb hs hr hm run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00] at this
      omega
    · repeat ystep0
      fret
      exact ⟨D, _, _, _, rfl, hD, hr, hm, by omega⟩
  | succ k ih =>
    intro d kw x1 x2 x3 x4 x5 x6 x7 x8 z1 z2 z3 base r S o img hk hb hs hr hm run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00] at hlt
      repeat ystep0
      fjump
      have h1 : (kw + Bytes.toB256 [1, 0]).toNat = kw.toNat + 0x100 := by
        rw [toNat_add_small] <;> rw [lit100]; omega
      obtain ⟨D, w1, w2, w3, ho, hD, hrD, hmD, hgD⟩ := ih (by omega) hb hs hr hm run
      exact ⟨D, w1, w2, w3, ho, hD, hrD, hmD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00] at this
      omega

variable {lo : Nat} {img0 : Bytes}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The schedule loop at 0x284a: `t` on top, `k` passes of four words to go, each 1,310, its
stores at `t` and `t + 0xa00` and above; then the first pass of the rounds and the round loop's
other nine (28,153 with the return). -/
theorem tsched_gas : ∀ (k : Nat) {d : Devm}
    {t x1 x2 x3 x4 x5 x6 x7 x8 z1 z2 z3 base r : B256} {S : List B256} {o : Outcome},
    t.toNat + 0x80 * k = base.toNat + 0x1400 → base.toNat + 0x2000 ≤ memCap → lo ≤ base.toNat →
    base.toNat + 0xc80 ≤ t.toNat →
    d.stack = t :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: z1 :: z2 :: z3 :: base :: r ::
      S → Ready d → Fr lo img0 d.memory → RunX prog sevm d t_284a_c67 o →
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      Fr lo img0 D.memory ∧ adj d = adj D + (1310 * k + 28153) := by
  intro k
  induction k with
  | zero =>
    intro d t x1 x2 x3 x4 x5 x6 x7 x8 z1 z2 z3 base r S o hk hb hlo hbt hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1400]; omega), lit1400] at this
      omega
    · -- into the rounds: their first pass, then the loop
      repeat ystep0
      fbranch
      · have hkw := lt_of_iszero_lt hw
        repeat ystep0
        fjump
        have h1 : (base + Bytes.toB256 [20, 0] + Bytes.toB256 [1, 0]).toNat =
            base.toNat + 0x1500 := by
          rw [toNat_add_small, toNat_add_small] <;> simp only [lit1400, lit100] <;>
            (try rw [toNat_add_small (by rw [lit1400]; omega)]) <;> (try simp only [lit1400]) <;>
            omega
        obtain ⟨D, w1, w2, w3, ho, hD, hrD, hmD, hgD⟩ :=
          trounds_gas 9 (by omega) (by omega) hs hr hm run
        exact ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img, hmD, hkp⟩, acc_close hg hgD (by omega)⟩
      · have := ge_of_iszero_lt hw
        rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00,
          toNat_add_small (by rw [lit1400]; omega), lit1400] at this
        omega
  | succ k ih =>
    intro d t x1 x2 x3 x4 x5 x6 x7 x8 z1 z2 z3 base r S o hk hb hlo hbt hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    have hlt : lo ≤ t.toNat := by omega
    have htt : t.toNat < 2 ^ 64 := by omega
    repeat ystep0
    fbranch
    · have hlt' := lt_of_iszero_lt hw
      fwalk
      fjump
      have h1 : (t + Bytes.toB256 [128]).toNat = t.toNat + 128 := by
        rw [toNat_add_small] <;> rw [lit80]; omega
      obtain ⟨D, w1, w2, w3, ho, hD, hrD, hFD, hgD⟩ :=
        ih (by omega) hb hlo (by omega) hs hr ⟨img, hm, hkp⟩ run
      exact ⟨D, w1, w2, w3, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1400]; omega), lit1400] at this
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`compressTriple` from its entry** (0x2811): one SHA-512 compression in three lanes over the
working area at `base`, 49,225 adjusted gas, every store at `base + 0xc00` or above. -/
theorem ctriple_gas {d : Devm} {base r : B256} {S : List B256} {o : Outcome}
    (hb : base.toNat + 0x2000 ≤ memCap) (hlo : lo ≤ base.toNat) (hs : d.stack = base :: r :: S)
    (hr : Ready d) (hF : Fr lo img0 d.memory) (run : RunX prog sevm d t_2811_c43 o) :
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      Fr lo img0 D.memory ∧ adj d = adj D + 49225 := by
  obtain ⟨img, hm, hkp⟩ := hF
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranch
  · obtain ⟨t, hq⟩ : ∃ v : B256, base + Bytes.toB256 [12, 0] = v := ⟨_, rfl⟩
    rw [hq] at hs
    have ht : t.toNat = base.toNat + 0xc00 := by
      rw [← hq, toNat_add_small (by rw [lit0c00]; omega), lit0c00]
    have hlt : lo ≤ t.toNat := by omega
    have htt : t.toNat < 2 ^ 64 := by omega
    fwalk
    fjump
    have h1 : (t + Bytes.toB256 [128]).toNat = t.toNat + 128 := by
      rw [toNat_add_small] <;> rw [lit80]; omega
    obtain ⟨D, w1, w2, w3, ho, hD, hrD, hFD, hgD⟩ :=
      tsched_gas 15 (by omega) hb hlo (by omega) hs hr ⟨img, hm, hkp⟩ run
    exact ⟨D, w1, w2, w3, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
  · have := ge_of_iszero_lt hw
    rw [toNat_add_small (by rw [lit1400]; omega), lit1400,
      toNat_add_small (by rw [lit0c00]; omega), lit0c00] at this
    omega

/-! ## `finishTriple` -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The loop at 0x278b that zeroes the schedule words from `0x120` to `0x1e0`: `off` on top, `k`
words of 96 to go; then the length word, the compression and the restored free pointer
(49,391 with the return).  The free pointer's slot ends holding `fp`, the byte before `hi`'s
32. -/
theorem ft2_gas : ∀ (k : Nat) {d : Devm} {off hi fp z1 z2 z3 th se fi stp r : B256}
    {S : List B256} {o : Outcome} {img : Bytes},
    off.toNat + 0x20 * k = 0x1e0 → hi.toNat = fp.toNat + 32 → hi.toNat + 0x2000 ≤ memCap →
    0x60 ≤ lo → lo ≤ hi.toNat →
    d.stack = off :: hi :: fp :: z1 :: z2 :: z3 :: th :: se :: fi :: stp :: r :: S → Ready d →
    MemOk d.memory img → KeepX lo img0 img → RunX prog sevm d t_278b_c42 o →
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX lo img0 img' ∧ ImgWord img' 0x40 fp) ∧
      adj d = adj D + (96 * k + 49391) := by
  intro k
  induction k with
  | zero =>
    intro d off hi fp z1 z2 z3 th se fi stp r S o img hk hhi hht h60 hlo hs hr hm hkx run
    have hg : adj d = adj d + 0 := rfl
    have hlt : lo ≤ hi.toNat := hlo
    have hhb : hi.toNat < 2 ^ 64 := by omega
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [show (Bytes.toB256 [1, 224]).toNat = 0x1e0 by decide] at this
      omega
    · kwalk
      have h' := yn_callS (P := fun d₁ D => ∃ w1 w2 w3, D.stack = w1 :: w2 :: w3 :: _ ∧ Ready D ∧
          Fr hi.toNat img D.memory ∧ adj d₁ = adj D + 49225)
        rfl run hs hr hm
        (fun hs hr hm run => by
          obtain ⟨D, w1, w2, w3, ho, hD, hrD, hFD, hgD⟩ :=
            ctriple_gas (lo := hi.toNat) hht (Nat.le_refl _) hs hr ⟨_, hm, Keep.refl _ _ _⟩ run
          exact ⟨D, ho, w1, w2, w3, hD, hrD, hFD, hgD⟩)
      clear run hs hr hm
      obtain ⟨d₁, d, h8, ⟨w1, w2, w3, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
      replace hg := acc_call hg h8 hc
      clear h8 hc
      replace hkx := hkx.frame hk' hlo (by omega)
      clear hk'
      repeat ystep0
      have hsub : hi - Bytes.toB256 [32] = fp := by
        apply B256.toNat_inj
        have := B256.toNat_lt hi
        simp only [B256.toNat_sub, Jaune.Nat.lo, lit32]
        omega
      rw [hsub] at hs
      have h' := ks_mstore_fp run hs hr hm hkx (by decide)
      clear run hs hr hm hkx
      obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin
      repeat ystep0
      fjump
      repeat ystep0
      fret
      exact ⟨D, _, _, _, rfl, hD, hr, ⟨img, hm, hkx, hF⟩, by omega⟩
  | succ k ih =>
    intro d off hi fp z1 z2 z3 th se fi stp r S o img hk hhi hht h60 hlo hs hr hm hkx run
    have hg : adj d = adj d + 0 := rfl
    have hlt : lo ≤ hi.toNat := hlo
    have hhb : hi.toNat < 2 ^ 64 := by omega
    repeat ystep0
    fbranch
    · have hlt' := lt_of_iszero_lt hw
      rw [show (Bytes.toB256 [1, 224]).toNat = 0x1e0 by decide] at hlt'
      kwalk
      fjump
      obtain ⟨h1, h1'⟩ := add_both (x := off) (c := Bytes.toB256 [32]) (by rw [lit32]; omega)
      rw [lit32] at h1 h1'
      obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ :=
        ih (by omega) hhi hht h60 hlo hs hr hm hkx run
      exact ⟨D, w1, w2, w3, ho, hD, hrD, hKD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      rw [show (Bytes.toB256 [1, 224]).toNat = 0x1e0 by decide] at this
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The loop at 0x26c6 that packs the three blocks' first eight words: `i` on top, `k` words of
237 to go; then the padding word, the first zeroing pass and the rest (50,154). -/
theorem ft1_gas : ∀ (k : Nat) {d : Devm} {i hi fp z1 z2 z3 th se fi stp r : B256}
    {S : List B256} {o : Outcome} {img : Bytes},
    i.toNat + k = 8 → hi.toNat = fp.toNat + 32 → hi.toNat + 0x2000 ≤ memCap → 0x60 ≤ lo →
    lo ≤ hi.toNat → th.toNat + 0x80 ≤ memCap → se.toNat + 0x80 ≤ memCap →
    fi.toNat + 0x80 ≤ memCap →
    d.stack = i :: hi :: fp :: z1 :: z2 :: z3 :: th :: se :: fi :: stp :: r :: S → Ready d →
    MemOk d.memory img → KeepX lo img0 img → RunX prog sevm d t_26c6_c41 o →
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX lo img0 img' ∧ ImgWord img' 0x40 fp) ∧
      adj d = adj D + (237 * k + 50154) := by
  intro k
  induction k with
  | zero =>
    intro d i hi fp z1 z2 z3 th se fi stp r S o img hk hhi hht h60 hlo hth hse hfi hs hr hm hkx run
    have hg : adj d = adj d + 0 := rfl
    have hlt : lo ≤ hi.toNat := hlo
    have hhb : hi.toNat < 2 ^ 64 := by omega
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [show (Bytes.toB256 [8]).toNat = 8 by decide] at this
      omega
    · kwalk
      fbranch
      · kwalk
        fjump
        obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ :=
          ft2_gas 5 (by decide) hhi hht h60 hlo hs hr hm hkx run
        exact ⟨D, w1, w2, w3, ho, hD, hrD, hKD, acc_close hg hgD (by omega)⟩
      · have := ge_of_iszero_lt hw
        rw [show (Bytes.toB256 [1, 224]).toNat = 0x1e0 by decide] at this
        exact absurd this (by decide)
  | succ k ih =>
    intro d i hi fp z1 z2 z3 th se fi stp r S o img hk hhi hht h60 hlo hth hse hfi hs hr hm hkx run
    have hg : adj d = adj d + 0 := rfl
    have hlt : lo ≤ hi.toNat := hlo
    have hhb : hi.toNat < 2 ^ 64 := by omega
    repeat ystep0
    fbranch
    · have hlt' := lt_of_iszero_lt hw
      rw [show (Bytes.toB256 [8]).toNat = 8 by decide] at hlt'
      kwalk
      fjump
      obtain ⟨h1, h1'⟩ := add_both (x := i) (c := Bytes.toB256 [1]) (by rw [lit1]; omega)
      rw [lit1] at h1 h1'
      obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ :=
        ih (by omega) hhi hht h60 hlo hth hse hfi hs hr hm hkx run
      exact ⟨D, w1, w2, w3, ho, hD, hrD, hKD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      rw [show (Bytes.toB256 [8]).toNat = 8 by decide] at this
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`finishTriple` from its entry, with its frame** (0x251f): with the free pointer `fp` at
0x40, every run returns three words having lowered `adj` by exactly 52,932, the constant table
copied to `fp + 0x20`, the working area above it and the compression; every byte below `fp`
ends as it was.  A block whose length is not 70 only reverts. -/
theorem ftriple_gas {d : Devm} {th se fi stp r fp : B256} {S : List B256}
    {o : Outcome} (hs : d.stack = th :: se :: fi :: stp :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img0) (hfpw : ImgWord img0 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 0x2100 ≤ memCap) (run : RunX prog sevm d t_251f_c89 o)
    (hth : th.toNat + 0x80 ≤ memCap := by ztac) (hse : se.toNat + 0x80 ≤ memCap := by ztac)
    (hfi : fi.toNat + 0x80 ≤ memCap := by ztac) (hstp : stp.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      Fr fp.toNat img0 D.memory ∧ adj d = adj D + 52932 := by
  have hg : adj d = adj d + 0 := rfl
  have hkx : KeepX fp.toNat img0 img0 := KeepX.refl _ _
  -- the three length checks; a block whose length is not 70 reverts
  repeat ystep0
  fbranchTo
  · have hA := hw
    repeat ystep0
    fbranchTo
    · repeat ystep0
      fbranch
      · clear hm
        xdead
      · -- all three are 70: the table, at the free pointer
        repeat ystep0
        rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
        have h' := ks_mstore_fp run hs hr hm hkx (by decide)
        clear run hs hr hm hkx
        obtain ⟨d, img, hs, hc, hr, hm, hkx, -, run⟩ := h'; xfin
        have hlo : fp.toNat ≤ fp.toNat := Nat.le_refl _
        have hfp : fp.toNat < 2 ^ 64 := by omega
        obtain ⟨e1, e2⟩ := add_both (x := fp) (c := Bytes.toB256 [32]) (by rw [lit32]; omega)
        rw [lit32] at e1 e2
        kwalk
        rw [show ceilDiv (Bytes.toB256 [10, 0]).toNat 32 = 80 by
          rw [show (Bytes.toB256 [10, 0]).toNat = 2560 by decide]; decide] at hg
        fbranch
        · kwalk
          fjump
          obtain ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hmD, hkD, hFD⟩, hgD⟩ :=
            ft1_gas 7 (by simp only [B256.toNat_add, Jaune.Nat.lo, litToNat]; omega) e1 (by omega) h60 (by omega) hth hse hfi hs hr hm hkx run
          exact ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hmD, KeepX.close hkD hfpw hFD⟩,
            acc_close hg hgD (by omega)⟩
        · have := ge_of_iszero_lt hw
          rw [show (Bytes.toB256 [8]).toNat = 8 by decide] at this
          exact absurd this (by decide)
    · have hB := hw
      repeat ystep0
      fbranch
      · clear hm
        xdead
      · exact absurd (eqCheck_ne_zero hB) hw
  · have hB := hw
    repeat ystep0
    fbranchTo
    · exact absurd hw hB
    · repeat ystep0
      fbranch
      · clear hm
        xdead
      · exact absurd (eqCheck_ne_zero hB) hw

end Blanc.Lift.BrainChain.SlhGas
