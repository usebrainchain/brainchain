import Blanc.Lift.BrainChain.SlhGas.Fors

/-!
# `_run`, `verifyDigest` and the dispatcher

`_run` (0x00ff) checks one signature: it hashes the message twice with `_sha512`, reads the tree
and leaf indices, hashes the public seed block, rebuilds the FORS public key with `_fors` and
climbs the hypertree with `_layers`.  Around those it slices calldata (0x40f0, 0x4117) and packs
three byte strings (0x4166, 0x41d3, 0x41ff), each a fixed number of instructions plus copies of
known lengths.  Every helper here has an exact or constant cost, so `_run` is bounded by its
callees' bounds plus a constant: `run_gas`, at most `runMax` = 11,057,147.

`verifyDigest` (0x004e) decodes its three arguments (0x402a), checks the key and signature
lengths (0x00ab) and returns `_run`'s answer as one word.  The dispatcher (entry 0) sets the free
pointer, refuses value and short calldata, and picks one of four selectors; the other three return
constants.  `dispatch_gas` bounds every call of the contract that does not revert by `callMax` =
11,057,951, and `dispatch_gasLeft` turns that into gas: the call spends at most `callMax` plus the
memory price of its final size.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm}

set_option maxHeartbeats 2000000

/-! ## Calldata slices -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- The calldata slice at 0x40f0: with offset `a0`, length `a1` and bounds `a2 ≤ a3 ≤ a1`, it
returns the slice's length and offset for exactly 95. -/
theorem slice_gas {d : Devm} {a0 a1 a2 a3 r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = a0 :: a1 :: a2 :: a3 :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_40f0_c46 o) :
    ∃ D, o = .returned D ∧ D.stack = (a3 - a2) :: (a2 + a0) :: S ∧ Ready D ∧
      MemOk D.memory img ∧ adj d = adj D + 95 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranch
  · clear hm
    xdead
  · repeat ystep0
    fbranch
    · clear hm
      xdead
    · repeat ystep0
      fret
      exact ⟨D, rfl, hD, hr, hm, by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- The `bytes24` load at 0x4117: at most 109. -/
theorem load24_gas {d : Devm} {off len r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = off :: len :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_4117_c47 o) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d ≤ adj D + 109 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · repeat ystep0
    fret
    exact ⟨D, _, rfl, hD, hr, hm, by omega⟩
  · repeat ystep0
    fret
    exact ⟨D, _, rfl, hD, hr, hm, by omega⟩

/-! ## Packing byte strings -/

set_option hygiene false in
/-- A frame step: `fstep`, or a memory copy at or above the frame's bound. -/
macro "cstep" : tactic => `(tactic| first
  | fstep
  | (have h' := fs_mcopy run hs hr hm hkp (by addr_tac)
     clear run hs hr hm hkp; obtain ⟨d, img, hs, hc, hr, hm, hkp, run⟩ := h'; xfin))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x414f appends the byte string at `src`, of length `L`, at `dst`: a copy of `L` bytes, a zero
word after them, and `dst + L` back, for exactly `65 + 3 × ⌈L / 32⌉`.  It writes nothing below
`dst`. -/
theorem cat_gas {d : Devm} {src dst r L : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = src :: dst :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hL : ImgWord img src.toNat L) (hdl : dst.toNat + L.toNat + 32 ≤ memCap)
    (run : RunX prog sevm d t_414f_c69 o) (hsl : src.toNat + L.toNat + 32 ≤ memCap := by ztac) :
    ∃ D, o = .returned D ∧ D.stack = (dst + L) :: S ∧ Ready D ∧ Fr dst.toNat img D.memory ∧
      adj d = adj D + (65 + 3 * ceilDiv L.toNat 32) := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 dst.toNat img img := Keep.refl _ _ _
  repeat ystep0
  rw [ImgWord.read hL] at hs
  cstep
  repeat ystep0
  have h' := fs_mstore run hs hr hm hkp (by rw [toNat_add_small (by omega)]; omega)
  clear run hs hr hm hkp
  obtain ⟨d, img', hs, hc, hr, hm, hkp, run⟩ := h'; xfin
  repeat ystep0
  fret
  exact ⟨D, rfl, hD, hr, ⟨_, hm, hkp⟩, by omega⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x4166 packs `M'`: the domain byte `x5` and the context length byte from `x4` at `dst = x1`,
the context string at `x3` (length `L`) after them, then the 32-byte message `x2`.  It returns the
end, `x1 + 34 + L`, for exactly `176 + 3 × ⌈L / 32⌉`, writing nothing below `x1`. -/
theorem enc1_gas {d : Devm} {x1 x2 x3 x4 x5 r L : B256} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = x1 :: x2 :: x3 :: x4 :: x5 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hL : ImgWord img x3.toNat L) (hsrc : x3.toNat + 32 ≤ x1.toNat)
    (hroom : x1.toNat + L.toNat + 64 ≤ memCap) (run : RunX prog sevm d t_4166_c48 o) :
    ∃ D e, o = .returned D ∧ D.stack = e :: S ∧ e.toNat = x1.toNat + 34 + L.toNat ∧ Ready D ∧
      Fr x1.toNat img D.memory ∧ adj d = adj D + (176 + 3 * ceilDiv L.toNat 32) := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 x1.toNat img img := Keep.refl _ _ _
  have hL' := hL
  repeat cstep
  have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧
      Fr (x1 + Bytes.toB256 [2]).toNat img D.memory ∧ adj d₁ = adj D + (65 + 3 * ceilDiv L.toNat 32))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ := cat_gas hs hr hm
        (hkp.imgWord hL' (Nat.zero_le _) hsrc) (by ftac) run
      exact ⟨D, ho, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkp := hkp.trans (hk'.mono (Nat.zero_le _) (by ftac))
  clear hk'
  repeat cstep
  fret
  refine ⟨D, _, rfl, hD, by ftac, hr, ⟨_, hm, hkp⟩, by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x41d3 packs `R ‖ PK ‖ M'`: `x5` calldata bytes from `x6` at `x1`, `x3` bytes from `x4` after
them, then the byte string at `x2` (length `L`).  It returns the end for exactly
`180 + 3 × (⌈x5 / 32⌉ + ⌈x3 / 32⌉ + ⌈L / 32⌉)`, writing nothing below `x1`. -/
theorem enc2_gas {d : Devm} {x1 x2 x3 x4 x5 x6 r L : B256} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hL : ImgWord img x2.toNat L) (hsrc : x2.toNat + 32 ≤ x1.toNat)
    (hroom : x1.toNat + x5.toNat + x3.toNat + L.toNat + 64 ≤ memCap)
    (run : RunX prog sevm d t_41d3_c49 o) :
    ∃ D e, o = .returned D ∧ D.stack = e :: S ∧
      e.toNat = x1.toNat + x5.toNat + x3.toNat + L.toNat ∧ Ready D ∧ Fr x1.toNat img D.memory ∧
      adj d = adj D + (180 + 3 * ceilDiv x5.toNat 32 + 3 * ceilDiv x3.toNat 32 +
        3 * ceilDiv L.toNat 32) := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 x1.toNat img img := Keep.refl _ _ _
  have hL' := hL
  repeat cstep
  have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧
      Fr (x3 + (x1 + x5)).toNat img D.memory ∧ adj d₁ = adj D + (65 + 3 * ceilDiv L.toNat 32))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ := cat_gas hs hr hm
        (hkp.imgWord hL' (Nat.zero_le _) hsrc) (by ftac) run
      exact ⟨D, ho, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkp := hkp.trans (hk'.mono (Nat.zero_le _) (by ftac))
  clear hk'
  repeat cstep
  fret
  refine ⟨D, _, rfl, hD, by ftac, hr, ⟨_, hm, hkp⟩, ?_⟩
  rw [hg]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x41ff packs the MGF1 block `R ‖ PK.seed ‖ digest ‖ counter`: `x6` calldata bytes from `x7`
at `x1`, then four stores, and returns the end `x1 + x6 + 0x5c` for exactly
`125 + 3 × ⌈x6 / 32⌉`, writing nothing below `x1`. -/
theorem enc3_gas {d : Devm} {x1 x2 x3 x4 x5 x6 x7 r : B256} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hroom : x1.toNat + x6.toNat + 0x80 ≤ memCap)
    (run : RunX prog sevm d t_41ff_c51 o) :
    ∃ D e, o = .returned D ∧ D.stack = e :: S ∧ e.toNat = x1.toNat + x6.toNat + 0x5c ∧
      Ready D ∧ Fr x1.toNat img D.memory ∧ adj d = adj D + (125 + 3 * ceilDiv x6.toNat 32) := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 x1.toNat img img := Keep.refl _ _ _
  repeat cstep
  fret
  refine ⟨D, _, rfl, hD, by ftac, hr, ⟨_, hm, hkp⟩, ?_⟩
  rw [hg]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x42ee packs the seed block's message: `x3`'s high 24 bytes at `x1`, then the byte string at
`x2` (length `L`).  It returns `x1 + 24 + L` for exactly `135 + 3 × ⌈L / 32⌉`, writing nothing
below `x1`. -/
theorem enc4_gas {d : Devm} {x1 x2 x3 r L : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x1 :: x2 :: x3 :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hL : ImgWord img x2.toNat L) (hsrc : x2.toNat + 32 ≤ x1.toNat)
    (hroom : x1.toNat + L.toNat + 64 ≤ memCap) (run : RunX prog sevm d t_42ee_c83 o) :
    ∃ D e, o = .returned D ∧ D.stack = e :: S ∧ e.toNat = x1.toNat + 24 + L.toNat ∧ Ready D ∧
      Fr x1.toNat img D.memory ∧ adj d = adj D + (135 + 3 * ceilDiv L.toNat 32) := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 x1.toNat img img := Keep.refl _ _ _
  have hL' := hL
  repeat cstep
  have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧
      Fr (x1 + Bytes.toB256 [24]).toNat img D.memory ∧
      adj d₁ = adj D + (65 + 3 * ceilDiv L.toNat 32))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ := cat_gas hs hr hm
        (hkp.imgWord hL' (Nat.zero_le _) hsrc) (by ftac) run
      exact ⟨D, ho, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkp := hkp.trans (hk'.mono (Nat.zero_le _) (by ftac))
  clear hk'
  repeat cstep
  fret
  refine ⟨D, _, rfl, hD, by ftac, hr, ⟨_, hm, hkp⟩, by omega⟩

/-! ## Walk steps that carry the free pointer's word and one word fact -/

theorem lit40 : (Bytes.toB256 [64]).toNat = 0x40 := by decide

section JStep

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}

/-- A new free pointer, keeping the word fact `hL` at `m ≥ 0x60`. -/
theorem j_fp {x y u : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hL : ImgWord img m u) (hm60 : 0x60 ≤ m) (hx : x = Bytes.toB256 [64])
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' 0x40 y ∧ ImgWord img' m u ∧ RunX fs sevm d' f o := by
  subst hx
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  rw [lit40] at hm'
  exact ⟨d', _, hs', hc, hr', hm', ImgWord.write_self _ _ _,
    hL.write_below (by rw [B256.length_toBytes]; omega), run'⟩

/-- A new free pointer. -/
theorem j_fp0 {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hx : x = Bytes.toB256 [64])
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' 0x40 y ∧ RunX fs sevm d' f o := by
  subst hx
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  rw [lit40] at hm'
  exact ⟨d', _, hs', hc, hr', hm', ImgWord.write_self _ _ _, run'⟩

/-- A store at or above 0x60 and above the word fact `hL`. -/
theorem j_st {x y w u : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 w) (hL : ImgWord img m u) (hx : 0x60 ≤ x.toNat)
    (hxm : m + 32 ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' 0x40 w ∧ ImgWord img' m u ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hF.write_other (by omega), hL.write_other hxm, run'⟩

/-- A store at or above 0x60. -/
theorem j_st0 {x y w : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 w) (hx : 0x60 ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' 0x40 w ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hF.write_other (by omega), run'⟩

/-- A store at or above 0x60 whose word becomes the word fact. -/
theorem j_new {x y w : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 w) (hx : 0x60 ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' 0x40 w ∧ ImgWord img' x.toNat y ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hF.write_other (by omega), ImgWord.write_self _ _ _, run'⟩

/-- A calldata copy at or above 0x60 and above `hL`. -/
theorem j_cd {x y z w u : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 w) (hL : ImgWord img m u) (hx : 0x60 ≤ x.toNat)
    (hxm : m + 32 ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' m u ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_calldatacopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hF.write_other (by omega), hL.write_other hxm, run'⟩

/-- A calldata copy at or above 0x60. -/
theorem j_cd0 {x y z w : B256} (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 w) (hx : 0x60 ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ ImgWord img' 0x40 w ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_calldatacopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hF.write_other (by omega), run'⟩

/-- A code copy at or above 0x60 and above `hL`. -/
theorem j_cc {x y z w u : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .codecopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 w) (hL : ImgWord img m u) (hx : 0x60 ≤ x.toNat)
    (hxm : m + 32 ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' m u ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_codecopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hF.write_other (by omega), hL.write_other hxm, run'⟩

end JStep

set_option hygiene false in
/-- Read the free pointer's word off `hF` wherever the walk loaded it. -/
macro "jfix" : tactic => `(tactic| try rw [lit40, ImgWord.read hF] at hs)

set_option hygiene false in
macro "jfp" : tactic => `(tactic| (
  have h' := j_fp run hs hr hm hL (by ftac) (by with_reducible rfl)
  clear run hs hr hm hF hL; obtain ⟨d, img, hs, hc, hr, hm, hF, hL, run⟩ := h'; xfin))

set_option hygiene false in
macro "jfp0" : tactic => `(tactic| (
  have h' := j_fp0 run hs hr hm (by with_reducible rfl)
  clear run hs hr hm hF; obtain ⟨d, img, hs, hc, hr, hm, hF, run⟩ := h'; xfin))

set_option hygiene false in
macro "jst" : tactic => `(tactic| (
  have h' := j_st run hs hr hm hF hL (by ftac) (by ftac)
  clear run hs hr hm hF hL; obtain ⟨d, img, hs, hc, hr, hm, hF, hL, run⟩ := h'; xfin))

set_option hygiene false in
macro "jst0" : tactic => `(tactic| (
  have h' := j_st0 run hs hr hm hF (by ftac)
  clear run hs hr hm hF; obtain ⟨d, img, hs, hc, hr, hm, hF, run⟩ := h'; xfin))

set_option hygiene false in
macro "jnew" : tactic => `(tactic| (
  have h' := j_new run hs hr hm hF (by ftac)
  clear run hs hr hm hF; (try clear hL); obtain ⟨d, img, hs, hc, hr, hm, hF, hL, run⟩ := h'; xfin))

set_option hygiene false in
macro "jcd" : tactic => `(tactic| (
  have h' := j_cd run hs hr hm hF hL (by ftac) (by ftac)
  clear run hs hr hm hF hL; obtain ⟨d, img, hs, hc, hr, hm, hF, hL, run⟩ := h'; xfin))

set_option hygiene false in
macro "jcd0" : tactic => `(tactic| (
  have h' := j_cd0 run hs hr hm hF (by ftac)
  clear run hs hr hm hF; obtain ⟨d, img, hs, hc, hr, hm, hF, run⟩ := h'; xfin))

set_option hygiene false in
macro "jcc" : tactic => `(tactic| (
  have h' := j_cc run hs hr hm hF hL (by ftac) (by ftac)
  clear run hs hr hm hF hL; obtain ⟨d, img, hs, hc, hr, hm, hF, hL, run⟩ := h'; xfin))

set_option hygiene false in
/-- Evaluate the literal charges in `hg`. -/
macro "gnum" : tactic => `(tactic| (
  simp only [B256.toNat_mul, B256.toNat_add, Jaune.Nat.lo, litToNat, ceilDiv_eq] at hg
  norm_num at hg))

/-! ## The seed block -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x3fce allocates 64 zero bytes at the free pointer for exactly 82. -/
theorem alloc64_gas {d : Devm} {r fp : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = r :: S) (hr : Ready d) (hm : MemOk d.memory img) (hF : ImgWord img 0x40 fp)
    (h60 : 0x60 ≤ fp.toNat) (run : RunX prog sevm d t_3fce_c82 o)
    (hroom : fp.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D img', o = .returned D ∧ D.stack = fp :: S ∧ Ready D ∧ MemOk D.memory img' ∧
      ImgWord img' 0x40 (Bytes.toB256 [64] + fp) ∧ adj d = adj D + 82 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  jfix
  jfp0
  repeat ystep0
  jcd0
  repeat ystep0
  fret
  refine ⟨D, _, rfl, hD, hr, hm, hF, ?_⟩
  gnum
  exact hg

theorem hashGas_128' : hashGas 128 (Bytes.toB256 []) = 34559 := by
  rw [show Bytes.toB256 [] = (0 : B256) by decide]
  exact hashGas_128

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The seed block** (0x048f): `PK.seed` padded to SHA-512's 128-byte block and compressed
once from the initial state, cached for every later `_h` and `_t`.  From a ready frame with the
free pointer `fp`, it returns one word for exactly 35,122 (34,559 the compression), and leaves the
free pointer at `fp + 0x80`. -/
theorem seed_gas {d : Devm} {seed r fp : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = seed :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hroom : fp.toNat + 0x2600 ≤ memCap)
    (run : RunX prog sevm d t_048f_c71 o) :
    ∃ D w fp', o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ fp'.toNat = fp.toNat + 0x80 ∧
      (∃ img', MemOk D.memory img' ∧ ImgWord img' 0x40 fp') ∧ w.toNat + 64 ≤ memCap ∧
      adj d = adj D + 35122 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ img', D.stack = fp :: _ ∧ Ready D ∧
      MemOk D.memory img' ∧ ImgWord img' 0x40 (Bytes.toB256 [64] + fp) ∧ adj d₁ = adj D + 82)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, img', ho, hD, hrD, hmD, hFD, hgD⟩ := alloc64_gas hs hr hm hF h60 run
      exact ⟨D, ho, img', hD, hrD, hmD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨img, hs, hr, hm, hF8, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc hF
  obtain ⟨fp8, hF, e8⟩ := hF8.gen
  have h8n : fp8.toNat = fp.toNat + 0x40 := by subst e8; ftac
  clear e8 hF8
  -- the initial state at fp8, the 104 zero bytes at fp8 + 0x40
  repeat ystep0
  jfix
  jfp0
  repeat ystep0
  jst0
  repeat ystep0
  jst0
  repeat ystep0
  jfix
  jnew
  repeat ystep0
  jfp
  repeat ystep0
  jcd
  repeat ystep0
  jfix
  -- PK.seed and the zero bytes
  have h' := yn_callS (P := fun d₁ D => ∃ e, D.stack = e :: _ ∧ e.toNat = _ ∧ Ready D ∧
      Fr _ img D.memory ∧ adj d₁ = adj D + (135 + 3 * ceilDiv (Bytes.toB256 [104]).toNat 32))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, e, ho, hD, he, hrD, hFD, hgD⟩ := enc4_gas hs hr hm hL (by ftac) (by ftac) run
      exact ⟨D, ho, e, hD, he, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨e, hs, he, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  clear hk' hL
  have heN : e.toNat = fp8.toNat + 0x180 := by rw [he]; ftac
  clear he
  -- its length, the free pointer past it, and the compression
  repeat ystep0
  jfix
  jnew
  repeat ystep0
  jfp
  repeat ystep0
  obtain ⟨ln, hL, eln⟩ := hL.gen
  have hln : ln.toNat = 128 := by subst eln; ftac
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      Fr e.toNat img D.memory ∧ adj d₁ = adj D + hashGas ln.toNat (Bytes.toB256 []))
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        hash_frame hs hr hm hF hL (by ftac) (by ftac) (by omega) run
      exact ⟨D, ho, w1, w2, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w1, w2, hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  clear hk' hL
  -- the new state over the old, and the free pointer back to fp8 + 0x40
  repeat ystep0
  jfp0
  repeat ystep0
  jst0
  repeat ystep0
  jst0
  repeat ystep0
  fret
  refine ⟨D, _, _, rfl, hD, hr, by ftac, ⟨_, hm, hF⟩, by ftac, ?_⟩
  rw [hln, hashGas_128'] at hg
  gnum
  exact hg

/-! ## `_run` -/

theorem le_join {a x y z w K1 K c : Nat} (hacc : a ≤ x + K1) (hg : x = y + K) (h8 : y = z + 8)
    (hc : z ≤ w + c) : a ≤ w + (c + (8 + (K + K1))) := by
  omega

set_option hygiene false in
/-- Fold the literal charges in `hg` into one number. -/
macro "gfix" : tactic => `(tactic|
  simp only [litToNat, ceilDiv_eq, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hg)

set_option hygiene false in
/-- Name the free pointer's new word `v`, with `h : v.toNat = c`. -/
macro "jgen " v:ident h:ident " := " c:term : tactic => `(tactic| (
  have h'' := hF.gen
  clear hF
  obtain ⟨$v, hF, e⟩ := h''
  have $h : ($v).toNat = $c := by subst e; ftac
  clear e))

/-- The bound `run_gas` proves for `_run`. -/
def runMax : Nat := 11057147

set_option linter.unusedVariables false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **`_run` from its entry** (0x00ff): with the signature and key lengths `verifyDigest`
checks, and the free pointer `fp` at 0x40, every run, returning or ending at `_layers`' step cap,
lowers `adj` by at most `runMax`, which is 11,057,147. -/
theorem run_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {a0 a1 a2 a3 a4 r fp : B256}
    {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = a0 :: a1 :: a2 :: a3 :: a4 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (h80 : 0x80 ≤ fp.toNat)
    (hroom : fp.toNat + 0x4800 ≤ memCap) (hsig : a1.toNat = 16224) (hkey : a3.toNat = 48)
    (run : RunX prog sevm d t_00ff_c23 o) :
    ∃ D, adj d ≤ adj D + runMax ∧
      ((o = .halted D ∧ D.memory.size ≤ memCap) ∨ ∃ w, o = .returned D ∧ D.stack = w :: S ∧
        Ready D ∧ ∃ img' fp', MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧
          fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x1000) := by
  have hacc : adj d ≤ adj d + 0 := Nat.le_refl _
  have hg : adj d = adj d + 0 := rfl
  have hF := hfpw
  clear hfpw
  -- PK.seed's slice and load
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ = adj D + 95)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hmD, hgD⟩ := slice_gas hs hr hm run
      exact ⟨D, ho, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ ≤ adj D + 109)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ := load24_gas hs hr hm run
      exact ⟨D, ho, w, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨pkseed, hs, hr, hm, hc⟩, run⟩ := h'
  replace hacc := le_join hacc hg h8 hc
  clear hg h8 hc
  have hg : adj d = adj d + 0 := rfl
  -- the two context strings
  repeat ystep0
  jfix
  jfp0
  jgen fq1 hfq1 := fp.toNat + 0x60
  repeat ystep0
  jnew
  repeat ystep0
  jcc
  gfix
  repeat ystep0
  jfix
  jfp0
  jgen fq2 hfq2 := fp.toNat + 0xc0
  repeat ystep0
  jnew
  repeat ystep0
  jcc
  gfix
  repeat ystep0
  jfix
  -- M' = 0x00 ‖ 0x25 ‖ ctx ‖ digest
  have h' := yn_callS (P := fun d₁ D => ∃ e, D.stack = e :: _ ∧ e.toNat = fp.toNat + 0x127 ∧
      Ready D ∧ Fr _ img D.memory ∧ adj d₁ = adj D + 182)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, e, ho, hD, he, hrD, hFD, hgD⟩ := enc1_gas hs hr hm hL (by ftac) (by ftac) run
      refine ⟨D, ho, e, hD, by rw [he]; ftac, hrD, hFD, ?_⟩
      rw [hgD, show ceilDiv (Bytes.toB256 [37]).toNat 32 = 2 by decide])
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨e1, hs, he1, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  clear hk' hL
  -- its length, then R ‖ PK ‖ M'
  repeat ystep0
  jfix
  jnew
  repeat ystep0
  jfp
  have h'' := hL.gen
  clear hL
  obtain ⟨L1, hL, e⟩ := h''
  have hL1 : L1.toNat = 0x47 := by subst e; ftac
  clear e
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ = adj D + 95)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hmD, hgD⟩ := slice_gas hs hr hm run
      exact ⟨D, ho, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  jfix
  have h' := yn_callS (P := fun d₁ D => ∃ e, D.stack = e :: _ ∧ e.toNat = fp.toNat + 0x1d6 ∧
      Ready D ∧ Fr _ img D.memory ∧ adj d₁ = adj D + 198)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, e, ho, hD, he, hrD, hFD, hgD⟩ := enc2_gas hs hr hm hL (by ftac) (by ftac) run
      refine ⟨D, ho, e, hD, by rw [he]; ftac, hrD, hFD, ?_⟩
      have := hgD
      rw [hL1, hkey, show (Bytes.toB256 [24] - Bytes.toB256 []).toNat = 24 by decide,
        ceilDiv_eq, ceilDiv_eq, ceilDiv_eq] at this
      omega)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨e2, hs, he2, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  clear hk' hL hL1 L1
  -- its length, then _sha512 over the 143 bytes
  repeat ystep0
  jfix
  jnew
  repeat ystep0
  jfp
  have h'' := hL.gen
  clear hL
  obtain ⟨L2, hL, e⟩ := h''
  have hL2 : L2.toNat = 143 := by subst e; ftac
  clear e
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      Fr e2.toNat img D.memory ∧ adj d₁ = adj D + 67516)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        sha512_frame hs hr hm hF hL (by ftac) (by ftac) (by ftac) run
      refine ⟨D, ho, w1, w2, hD, hrD, hFD, ?_⟩
      rw [hgD, hL2, sha512_gas_value.1])
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨h1, h2, hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  clear hk' hL hL2 L2
  -- R again, then the MGF1 block
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ = adj D + 95)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hmD, hgD⟩ := slice_gas hs hr hm run
      exact ⟨D, ho, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  jfix
  have h' := yn_callS (P := fun d₁ D => ∃ e, D.stack = e :: _ ∧ e.toNat = fp.toNat + 0x26a ∧
      Ready D ∧ Fr _ img D.memory ∧ adj d₁ = adj D + 128)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, e, ho, hD, he, hrD, hFD, hgD⟩ := enc3_gas hs hr hm (by ftac) run
      refine ⟨D, ho, e, hD, by rw [he]; ftac, hrD, hFD, ?_⟩
      have := hgD
      rw [show (Bytes.toB256 [24] - Bytes.toB256 []).toNat = 24 by decide, ceilDiv_eq] at this
      omega)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨e3, hs, he3, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  clear hk'
  -- its length, then _sha512 over the 116 bytes
  repeat ystep0
  jfix
  jnew
  repeat ystep0
  jfp
  have h'' := hL.gen
  clear hL
  obtain ⟨L3, hL, e⟩ := h''
  have hL3 : L3.toNat = 116 := by subst e; ftac
  clear e
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      Fr e3.toNat img D.memory ∧ adj d₁ = adj D + 67443)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        sha512_frame hs hr hm hF hL (by ftac) (by ftac) (by ftac) run
      refine ⟨D, ho, w1, w2, hD, hrD, hFD, ?_⟩
      rw [hgD, hL3, sha512_gas_value.2])
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨h3, h4, hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  clear hk' hL hL3 L3
  -- the two hash words after the length word at e3, then the jump to 0x0245
  repeat ystep0
  jfix
  jst0
  repeat ystep0
  jst0
  repeat ystep0
  fjump
  -- the 0x27 index bytes at e3, read by 0x0445 twice
  repeat ystep0
  jfix
  jst0
  repeat ystep0
  jfp0
  jgen fq6 hfq6 := fp.toNat + 0x2b1
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ = adj D + 1440)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ := int_gas hs hr hm run
      refine ⟨D, ho, w, hD, hrD, hmD, ?_⟩
      have := hgD
      rw [show (Bytes.toB256 [7]).toNat = 7 by decide] at this
      omega)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨i1, hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ = adj D + 450)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ := int_gas hs hr hm run
      refine ⟨D, ho, w, hD, hrD, hmD, ?_⟩
      have := hgD
      rw [show (Bytes.toB256 [2]).toNat = 2 by decide] at this
      omega)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨i2, hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  -- PK.seed's cached block
  repeat ystep0
  jfix
  jfp0
  jgen fq7 hfq7 := fp.toNat + 0x2f1
  repeat ystep0
  jst0
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w fp', D.stack = w :: _ ∧ Ready D ∧
      fp'.toNat = fq7.toNat + 0x80 ∧ (∃ img', MemOk D.memory img' ∧ ImgWord img' 0x40 fp') ∧
      w.toNat + 64 ≤ memCap ∧ adj d₁ = adj D + 35122)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, fp', ho, hD, hrD, hfp', hmF, hw, hgD⟩ :=
        seed_gas hs hr hm hF (by ftac) (by ftac) run
      exact ⟨D, ho, w, fp', hD, hrD, hfp', hmF, hw, hgD⟩)
  clear run hs hr hm hF
  obtain ⟨d₁, d, h8, ⟨sw, fq8, hs, hr, hfq8, ⟨img, hm, hF⟩, hsw, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  -- `hashes.prefix`, then the address words for _fors
  repeat ystep0
  jnew
  repeat ystep0
  jfix
  jfp
  jgen fq9 hfq9 := fp.toNat + 0x431
  repeat ystep0
  jst
  repeat ystep0
  jst
  repeat ystep0
  jst
  repeat ystep0
  jst
  repeat ystep0
  jst
  repeat ystep0
  jst
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w img', D.stack = w :: _ ∧ Ready D ∧
      MemOk D.memory img' ∧ Keep 0 (fq8.toNat + 0x40) img img' ∧ adj d₁ ≤ adj D + 4843378)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, ⟨img', hmD, hk1, -⟩, hgD⟩ :=
        fors_gas hpre hfork hs hr hm hF (by ftac) (by ftac) (by ftac) run (hL.congr (by ftac)) hsw
          (by ftac) (by ftac)
      exact ⟨D, ho, w, img', hD, hrD, hmD, hk1, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨fw, img, hs, hr, hm, hk', hc⟩, run⟩ := h'
  replace hacc := le_join hacc hg h8 hc
  clear hg h8 hc
  have hg : adj d = adj d + 0 := rfl
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by ftac)
  replace hL := hk'.imgWord hL (Nat.zero_le _) (by ftac)
  clear hk'
  -- PK.root's slice and load
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ = adj D + 95)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hmD, hgD⟩ := slice_gas hs hr hm run
      exact ⟨D, ho, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ ≤ adj D + 109)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ := load24_gas hs hr hm run
      exact ⟨D, ho, w, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨pkroot, hs, hr, hm, hc⟩, run⟩ := h'
  replace hacc := le_join hacc hg h8 hc
  clear hg h8 hc
  have hg : adj d = adj d + 0 := rfl
  -- _layers, which may end the call at the step cap
  repeat ystep0
  have h' := yn_callH (P := fun d₁ D => ∃ w img' fp', D.stack = w :: _ ∧ Ready D ∧
      MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧ fp'.toNat = fq9.toNat + 0x540 ∧
      adj d₁ ≤ adj D + layersMax)
    (Q := fun d₁ D => adj d₁ ≤ adj D + layersMax ∧ D.memory.size ≤ memCap)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, hgD, hD⟩ := layers_gas hpre hfork hs hr hm hF (by ftac) (by ftac) run
        (hL.congr (by ftac)) hsw (by ftac) (by ftac)
      rcases hD with ⟨ho, hsz⟩ | ⟨w, fp', ho, hD, hrD, hfp', img', hmD, hFD, -⟩
      · exact .inr ⟨D, ho, hgD, hsz⟩
      · exact .inl ⟨D, ho, w, img', fp', hD, hrD, hmD, hFD, hfp', hgD⟩)
  clear run hs hr hm
  rcases h' with ⟨d₁, d, h8, ⟨lw, img, fpL, hs, hr, hm, hFL, hfpL, hc⟩, run⟩ |
    ⟨d₁, D, h8, rfl, hc, hsz⟩
  swap
  · refine ⟨D, ?_, .inl ⟨rfl, hsz⟩⟩
    have := le_join hacc hg h8 hc
    unfold runMax
    unfold layersMax at this
    omega
  replace hacc := le_join hacc hg h8 hc
  clear hg h8 hc
  have hg : adj d = adj d + 0 := rfl
  -- PK.root against the computed root
  repeat ystep0
  fret
  refine ⟨D, ?_, .inr ⟨_, rfl, hD, hr, _, _, hm, hFL, by omega, by omega⟩⟩
  unfold runMax
  unfold layersMax at hacc
  omega

/-! ## `verifyDigest` -/

set_option hygiene false in
/-- A stack step, or `SLT` with its value forgotten. -/
macro "vstep" : tactic => `(tactic| first
  | ystep0
  | (have h' := ys_slt run hs hr hm
     clear run hs hr hm; obtain ⟨d, z, hs, hc, hr, hm, run⟩ := h'; xfin))

set_option hygiene false in
/-- A store anywhere, keeping only `MemOk`. -/
macro "vstore" : tactic => `(tactic| (
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x3fec reads one dynamic `bytes` argument's length and data offset for exactly 141. -/
theorem arg_gas {d : Devm} {x y r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_3fec_c45 o) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + 141 := by
  have hg : adj d = adj d + 0 := rfl
  repeat vstep
  fbranch
  · clear hm
    xdead
  repeat vstep
  fbranch
  · clear hm
    xdead
  repeat vstep
  fbranchTo
  · clear hm
    xdead
  repeat vstep
  fret
  exact ⟨D, _, _, rfl, hD, hr, hm, by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x402a, the ABI decoder of `verifyDigest(bytes, bytes, bytes32)`, for exactly 512. -/
theorem decode_gas {d : Devm} {x y r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_402a_c18 o) :
    ∃ D w0 w1 w2 w3 w4, o = .returned D ∧ D.stack = w0 :: w1 :: w2 :: w3 :: w4 :: S ∧
      Ready D ∧ MemOk D.memory img ∧ adj d = adj D + 512 := by
  have hg : adj d = adj d + 0 := rfl
  repeat vstep
  fbranch
  · clear hm
    xdead
  repeat vstep
  fbranch
  · clear hm
    xdead
  repeat vstep
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      MemOk D.memory img ∧ adj d₁ = adj D + 141)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hmD, hgD⟩ := arg_gas hs hr hm run
      exact ⟨D, ho, w1, w2, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨u1, u2, hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat vstep
  fbranch
  · clear hm
    xdead
  repeat vstep
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      MemOk D.memory img ∧ adj d₁ = adj D + 141)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hmD, hgD⟩ := arg_gas hs hr hm run
      exact ⟨D, ho, w1, w2, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨v1, v2, hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat vstep
  fret
  exact ⟨D, _, _, _, _, _, rfl, hD, hr, hm, by omega⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x00ab checks the key and signature lengths, 48 and 16,224, and calls `_run` only if both
hold; otherwise it returns false.  Every run, returning or ending at the step cap, lowers `adj` by
at most `109 + runMax`. -/
theorem check_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {a0 a1 a2 a3 a4 r fp : B256}
    {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = a0 :: a1 :: a2 :: a3 :: a4 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hF : ImgWord img 0x40 fp) (h80 : 0x80 ≤ fp.toNat)
    (hroom : fp.toNat + 0x4800 ≤ memCap)
    (run : RunX prog sevm d t_00ab_c19 o) :
    ∃ D, adj d ≤ adj D + (123 + runMax) ∧
      ((o = .halted D ∧ D.memory.size ≤ memCap) ∨ ∃ w, o = .returned D ∧ D.stack = w :: S ∧
        Ready D ∧ ∃ img' fp', MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧
          fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x1000) := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · have hk := eqCheck_ne_zero (eqCheck_eq_zero hw)
    repeat ystep0
    fbranch
    · repeat ystep0
      fjump
      repeat ystep0
      fret
      exact ⟨D, by omega, .inr ⟨_, rfl, hD, hr, _, _, hm, hF, by omega, by omega⟩⟩
    · have hsg := eqCheck_ne_zero (eqCheck_eq_zero (eqCheck_ne_zero hw))
      repeat ystep0
      have h' := yn_callH (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
          (∃ img' fp', MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧
            fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x1000) ∧ adj d₁ ≤ adj D + runMax)
        (Q := fun d₁ D => adj d₁ ≤ adj D + runMax ∧ D.memory.size ≤ memCap)
        rfl run hs hr hm
        (fun hs hr hm run => by
          obtain ⟨D, hgD, hD⟩ := run_gas hpre hfork hs hr hm hF h80 hroom
            (by rw [hsg]; decide) (by rw [hk]; decide) run
          rcases hD with ⟨ho, hsz⟩ | ⟨w, ho, hD, hrD, hmD⟩
          · exact .inr ⟨D, ho, hgD, hsz⟩
          · exact .inl ⟨D, ho, w, hD, hrD, hmD, hgD⟩)
      clear run hs hr hm
      rcases h' with ⟨d₁, d, h8, ⟨w, hs, hr, ⟨img', fp', hm, hF', hfp1, hfp'⟩, hc⟩, run⟩ |
        ⟨d₁, D, h8, rfl, hc, hsz⟩
      swap
      · exact ⟨D, by omega, .inl ⟨rfl, hsz⟩⟩
      have hacc := le_call hg h8 hc
      clear hg h8 hc
      have hg : adj d = adj d + 0 := rfl
      repeat ystep0
      fret
      exact ⟨D, by omega, .inr ⟨_, rfl, hD, hr, _, _, hm, hF', hfp1, hfp'⟩⟩
  · have hj := hw
    repeat ystep0
    fbranch
    · repeat ystep0
      fjump
      repeat ystep0
      fret
      exact ⟨D, by omega, .inr ⟨_, rfl, hD, hr, _, _, hm, hF, by omega, by omega⟩⟩
    · exact absurd (eqCheck_ne_zero hw) hj

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`verifyDigest`** (0x004e): the decoder, the length checks and `_run`, then the 32-byte
answer.  Every run ends the call, and lowers `adj` by at most `717 + runMax`. -/
theorem verify_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {fp : B256} {img : Bytes}
    {S : List B256} {o : Outcome} (hs : d.stack = S) (hr : Ready d)
    (hm : MemOk d.memory img) (hF : ImgWord img 0x40 fp) (h80 : 0x80 ≤ fp.toNat)
    (hroom : fp.toNat + 0x4800 ≤ memCap)
    (run : RunX prog sevm d t_004e_c102 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + (717 + runMax) ∧ D.memory.size ≤ memCap := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w0 w1 w2 w3 w4,
      D.stack = w0 :: w1 :: w2 :: w3 :: w4 :: _ ∧ Ready D ∧ MemOk D.memory img ∧
      adj d₁ = adj D + 512)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w0, w1, w2, w3, w4, ho, hD, hrD, hmD, hgD⟩ := decode_gas hs hr hm run
      exact ⟨D, ho, w0, w1, w2, w3, w4, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w0, w1, w2, w3, w4, hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  have h' := yn_callH (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
      (∃ img' fp', MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧
        fp.toNat ≤ fp'.toNat ∧ fp'.toNat ≤ fp.toNat + 0x1000) ∧ adj d₁ ≤ adj D + (123 + runMax))
    (Q := fun d₁ D => adj d₁ ≤ adj D + (123 + runMax) ∧ D.memory.size ≤ memCap)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, hgD, hD⟩ := check_gas hpre hfork hs hr hm hF h80 hroom run
      rcases hD with ⟨ho, hsz⟩ | ⟨w, ho, hD, hrD, hmD⟩
      · exact .inr ⟨D, ho, hgD, hsz⟩
      · exact .inl ⟨D, ho, w, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  rcases h' with ⟨d₁, d, h8, ⟨w, hs, hr, ⟨img', fp', hm, hF', hfp1, hfp'⟩, hc⟩, run⟩ |
    ⟨d₁, D, h8, rfl, hc, hsz⟩
  swap
  · exact ⟨D, rfl, by omega, hsz⟩
  have hacc := le_call hg h8 hc
  clear hg h8 hc
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  rw [lit40, ImgWord.read hF'] at hs
  vstore
  repeat ystep0
  rw [lit40, ImgWord.read (ImgWord.of_writeAt hm hF' (by omega))] at hs
  obtain ⟨D, ho, hc, hsz⟩ := yn_returnM run hs hm
  exact ⟨D, ho, by omega, hsz⟩

/-! ## The dispatcher -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x00e3 allocates the 37-byte context string: its length word at the free pointer `fp`, the
bytes from code after it, and the free pointer moved to `fp + 0x60`, for exactly 69. -/
theorem ctx_gas {d : Devm} {r fp : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = r :: S) (hr : Ready d) (hm : MemOk d.memory img) (hF : ImgWord img 0x40 fp)
    (h60 : 0x60 ≤ fp.toNat) (hroom : fp.toNat + 0x100 ≤ memCap)
    (run : RunX prog sevm d t_00e3_c20 o) :
    ∃ D img' fp', o = .returned D ∧ D.stack = fp :: r :: S ∧ Ready D ∧ MemOk D.memory img' ∧
      ImgWord img' 0x40 fp' ∧ fp'.toNat = fp.toNat + 0x60 ∧
      ImgWord img' fp.toNat (Bytes.toB256 [37]) ∧ adj d = adj D + 69 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  jfix
  jfp0
  jgen fq hfq := fp.toNat + 0x60
  repeat ystep0
  jnew
  repeat ystep0
  jcc
  gfix
  repeat ystep0
  fret
  refine ⟨D, _, _, rfl, hD, hr, hm, hF, hfq, hL, ?_⟩
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- 0x409d ABI-encodes the 37-byte string at `p` as `bytes` at `q`, for exactly 135. -/
theorem abi_gas {d : Devm} {q p r w : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = q :: p :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hF : ImgWord img 0x40 w) (hL : ImgWord img p.toNat (Bytes.toB256 [37]))
    (hp : 0x60 ≤ p.toNat) (hq : p.toNat + 0x60 ≤ q.toNat) (hroom : q.toNat + 0x100 ≤ memCap)
    (run : RunX prog sevm d t_409d_c21 o) :
    ∃ D v, o = .returned D ∧ D.stack = v :: S ∧ Ready D ∧ (∃ img', MemOk D.memory img') ∧
      adj d = adj D + 135 ∧ v.toNat = q.toNat + 0x80 ∧ ∃ img', ImgWord img' 0x40 w ∧
        MemOk D.memory img' := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  jst
  repeat ystep0
  rw [ImgWord.read hL] at hs
  jst
  repeat ystep0
  have h' := ys_mcopy run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'
  xfin
  replace hF := ImgWord.of_writeAt hm hF (by ftac)
  gfix
  repeat ystep0
  vstore
  replace hF := ImgWord.of_writeAt hm hF (by ftac)
  repeat ystep0
  fret
  refine ⟨D, _, rfl, hD, hr, ⟨_, hm⟩, by omega, ?_, _, hF, hm⟩
  (try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, B256.toNat_sub,
    SlhCount.mask32_toNat, SlhCount.b256_toNat_shl, Jaune.Nat.lo, Nat.shiftLeft_eq, maskE0_toNat,
    litToNat, Nat.reducePow, Nat.mod_eq_of_lt]) <;> omega

/-- The bound `dispatch_gas` proves for one call of the contract. -/
def callMax : Nat := 804 + runMax

theorem callMax_eq : callMax = 11057951 := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **The dispatcher** (entry 0): from a ready frame, every run of the contract that does not
revert ends the call and lowers `adj` by at most `callMax`, 11,057,951.  `verifyDigest` is the
dearest selector, 804 plus `_run`; the other three cost at most 417. -/
theorem dispatch_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ adj d ≤ adj D + callMax ∧ D.memory.size ≤ memCap := by
  unfold callMax
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  have h' := j_fp0 run hs hr hm (by with_reducible rfl)
  clear run hs hr hm
  obtain ⟨d, img, hs, hc, hr, hm, hF, run⟩ := h'
  xfin
  repeat ystep0
  fbranch
  · clear hm
    xdead
  repeat ystep0
  fbranch
  swap
  · clear hm
    xdead
  repeat ystep0
  fbranchTo
  swap
  · -- verifyDigest
    obtain ⟨D, ho, hc, hsz⟩ := verify_gas hpre hfork hs hr hm hF (by decide) (by decide) run
    exact ⟨D, ho, by omega, hsz⟩
  -- the three constant answers
  repeat ystep0
  fbranchTo
  swap
  · repeat ystep0
    fjump
    repeat ystep0
    jfix
    vstore
    repeat ystep0
    fjump
    repeat ystep0
    rw [lit40, ImgWord.read (ImgWord.of_writeAt hm hF (by decide))] at hs
    obtain ⟨D, ho, hc, hsz⟩ := yn_returnM run hs hm
    exact ⟨D, ho, by omega, hsz⟩
  repeat ystep0
  fbranchTo
  swap
  · repeat ystep0
    fjump
    repeat ystep0
    jfix
    vstore
    repeat ystep0
    fjump
    repeat ystep0
    rw [lit40, ImgWord.read (ImgWord.of_writeAt hm hF (by decide))] at hs
    obtain ⟨D, ho, hc, hsz⟩ := yn_returnM run hs hm
    exact ⟨D, ho, by omega, hsz⟩
  repeat ystep0
  fbranchTo
  · clear hm
    xdead
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ img' fp', D.stack = Bytes.toB256 [128] :: _ ∧
      Ready D ∧ MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧
      fp'.toNat = 0xe0 ∧
      ImgWord img' (Bytes.toB256 [128]).toNat (Bytes.toB256 [37]) ∧ adj d₁ = adj D + 69)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, img', fp', ho, hD, hrD, hmD, hFD, hfD, hLD, hgD⟩ :=
        ctx_gas hs hr hm hF (by decide) (by decide) run
      exact ⟨D, ho, img', fp', hD, hrD, hmD, hFD, hfD.trans (by decide), hLD, hgD⟩)
  clear run hs hr hm hF
  obtain ⟨d₁, d, h8, ⟨img, fq, hs, hr, hm, hF, hfq, hL, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  jfix
  have h' := yn_callS (P := fun d₁ D => ∃ v, D.stack = v :: _ ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ ImgWord img' 0x40 fq) ∧ fq.toNat ≤ v.toNat ∧
      v.toNat ≤ memCap ∧ adj d₁ = adj D + 135)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, v, ho, hD, hrD, -, hgD, hv, img', hFD, hmD⟩ :=
        abi_gas hs hr hm hF hL (by decide) (by ftac) (by ftac) run
      exact ⟨D, ho, v, hD, hrD, ⟨img', hmD, hFD⟩, by ftac, by ftac, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨v, hs, hr, ⟨img', hm, hF⟩, hv1, hv2, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  jfix
  obtain ⟨D, ho, hc, hsz⟩ := yn_returnM run hs hm
  exact ⟨D, ho, by omega, hsz⟩

/-- **Gas for one call**: every run of the contract that does not revert spends at most
`callMax` = 11,057,951 plus the memory price `phi` of its final memory size. -/
theorem dispatch_gasLeft (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ d.gasLeft - D.gasLeft ≤ callMax + phi D := by
  obtain ⟨D, ho, h, -⟩ := dispatch_gas hpre hfork hs hr hm run
  exact ⟨D, ho, gas_le_of_adj h⟩


/-! ## Memory, gas and the frame a call starts in -/

/-- The most memory a call ends with: 32,768 bytes, 1,024 words. -/
def memMax : Nat := 32768

/-- Empty memory holds the empty image. -/
theorem memOk_empty : MemOk Mem.empty [] := ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩

/-- **Memory.**  Every run of the contract from entry 0 that does not revert, from a ready frame
with empty memory, ends with at most `memMax` = 32,768 bytes of memory. -/
theorem dispatch_mem (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {S : List B256} {o : Outcome}
    (hs : d.stack = S) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (run : RunX prog sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ D.memory.size ≤ memMax := by
  have hm : MemOk d.memory [] := by rw [h0]; exact memOk_empty
  obtain ⟨D, ho, -, hsz⟩ := dispatch_gas hpre hfork hs hr hm run
  exact ⟨D, ho, hsz⟩

/-- The memory price of `memMax` bytes: 3 × 1,024 for the words and 1,024² / 512 = 2,048. -/
theorem phi_memMax : calculateMemoryGasCost memMax = 5120 := by decide

/-- The most gas one call spends: `callMax` plus the memory price of `memMax`. -/
def gasMax : Nat := 11063071

theorem gasMax_eq : gasMax = callMax + calculateMemoryGasCost memMax := by
  rw [phi_memMax, callMax_eq]
  rfl

/-- **Gas, closed.**  Every run of the contract from entry 0 that does not revert, from a ready
frame with empty memory, spends at most `gasMax` = 11,063,071 gas. -/
theorem dispatch_gasMax (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {S : List B256} {o : Outcome}
    (hs : d.stack = S) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (run : RunX prog sevm d t_0000_c0 o) :
    ∃ D, o = .halted D ∧ d.gasLeft - D.gasLeft ≤ gasMax ∧ D.memory.size ≤ memMax := by
  have hm : MemOk d.memory [] := by rw [h0]; exact memOk_empty
  obtain ⟨D, ho, h, hsz⟩ := dispatch_gas hpre hfork hs hr hm run
  have hg := gas_le_of_adj h
  have hp : calculateMemoryGasCost D.memory.size ≤ calculateMemoryGasCost memMax :=
    calculateMemoryGasCost_mono hsz
  unfold phi at hg
  refine ⟨D, ho, ?_, hsz⟩
  rw [gasMax_eq]
  omega

/-- **Ready at entry.**  The frame a message starts is ready when the message lists address 2
as accessed and the state holds no delegation at address 2. -/
theorem ready_initDevm {msg : Msg}
    (hdel : getDelegatedCodeAddress (msg.benv.state.get 2).code = none)
    (hacc : (2 : Adr) ∈ msg.accessedAddresses) : Ready (initDevm msg) :=
  ⟨hdel, hacc⟩

/-- The frame a message starts has empty memory. -/
theorem initDevm_memory (msg : Msg) : (initDevm msg).memory = Mem.empty := rfl

/-- **One call of the verifier, from its bytes.**  Every successful execution of the verifier's
19,911-byte runtime from pc 0, on a covered fork without state gas and with SHA-256 at address 2,
in the frame a message starts, with address 2 warm and undelegated, spends at most `gasMax` =
11,063,071 of the message's gas and ends with at most `memMax` = 32,768 bytes of memory. -/
theorem verifier_gas {sevm : Sevm} {msg : Msg} {post : Devm} (hcode : sevm.code = SlhCap.code)
    (hsg : sevm.benvStat.rules.stateGas = none)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (hdel : getDelegatedCodeAddress (msg.benv.state.get 2).code = none)
    (hacc : (2 : Adr) ∈ msg.accessedAddresses)
    (exc : Exec 0 sevm (initDevm msg) (.ok post)) :
    msg.gas - post.gasLeft ≤ gasMax ∧ post.memory.size ≤ memMax := by
  have run := runX_of_exec SlhLift.cert_check hcode hsg exc
  obtain ⟨D, ho, hg, hsz⟩ :=
    dispatch_gasMax hpre hfork rfl (ready_initDevm hdel hacc) (initDevm_memory msg) run
  cases ho
  rw [initDevm_gasLeft] at hg
  exact ⟨hg, hsz⟩

end Blanc.Lift.BrainChain.SlhGas
