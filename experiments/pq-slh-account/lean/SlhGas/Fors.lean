import Blanc.Lift.BrainChain.SlhGas.Layers
import Blanc.Lift.BrainChain.SlhGas.Triple

/-!
# `_fors`: the gas of the FORS signature

`_fors` rebuilds the seventeen FORS roots three trees at a time.  `_forsTriple` hashes the three
leaves with `_f`, then climbs the three trees together, one `_forsTripleStep` a level, each step
packing its three 70-byte blocks with `_treeInput` and hashing them in one three-lane SHA-512
(`finishTriple`, `Triple.lean`).  `_fors` then hashes the seventeen roots with `_t`.

Every one of these runs a fixed number of instructions except at the authentication-path bits,
where an odd index costs 11 more a lane, so each has a constant bound.  Every callee keeps the
memory below the free pointer it found, and puts the free pointer back.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm}

set_option maxHeartbeats 2000000

/-! ## Walk steps that keep a frame and the free pointer's word -/

section KFStep

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img img0 : Bytes}
  {lo : Nat}

/-- `SLT`, its value forgotten. -/
theorem ri_slt' {x y : B256} {b d : Devm} {M : Mem} {G : Nat}
    (h : Ninst.Run sevm (St b (x :: y :: S) M G) (.reg .slt) d) :
    ∃ z G', d = St b (z :: S) M G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  exact ⟨_, St.of_diff (Devm.diffBurn_of_applyBinary run)⟩

theorem ys_slt {x y : B256} (run : RunX fs sevm d (.next (.reg .slt) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d' z, d'.stack = z :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_slt h
  rw [St.self hs rfl] at h
  obtain ⟨z, _, rfl⟩ := ri_slt' h
  exact ⟨_, z, rfl, hc, ready_St hr, hm, run'⟩

theorem fs_mcopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .mcopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkp : Keep 0 lo img0 img) (hx : lo ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac)
    (hz' : y.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ Keep 0 lo img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mcopy run hs hr hm hz hz'
  exact ⟨d', _, hs', hc, hr', hm', hkp.write (.inl hx), run'⟩

theorem kf_mstore {x y w : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hF : ImgWord img 0x40 w) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ ImgWord img' 0x40 w ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, hF.write_other (by omega), run'⟩

theorem kf_calldatacopy {x y z w : B256} (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hF : ImgWord img 0x40 w) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ KeepX lo img0 img' ∧ ImgWord img' 0x40 w ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_calldatacopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, hF.write_other (by omega), run'⟩

/-- A store at `x` that also leaves the stored word readable. -/
theorem kf_mstore_self {x y w : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hF : ImgWord img 0x40 w) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' x.toNat y ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, hF.write_other (by omega),
    ImgWord.write_self _ _ _, run'⟩

/-- A store above a word fact `hL` at `m`. -/
theorem kl_mstore {x y w u : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hF : ImgWord img 0x40 w) (hL : ImgWord img m u) (h60 : 0x60 ≤ lo)
    (hx : lo ≤ x.toNat) (hxm : m + 32 ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' m u ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, hF.write_other (by omega),
    hL.write_other hxm, run'⟩

end KFStep

set_option hygiene false in
/-- A store or copy above `lo`, keeping `hkx` and the free pointer's word `hF`. -/
macro "kfstore" : tactic => `(tactic| first
  | (have h' := kf_mstore run hs hr hm hkx hF h60 (by ktac)
     clear run hs hr hm hkx hF; obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin)
  | (have h' := kf_calldatacopy run hs hr hm hkx hF h60 (by ktac)
     clear run hs hr hm hkx hF; obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin))

macro "kfwalk" : tactic => `(tactic| repeat (first | ystep0 | kfstore))

set_option hygiene false in
/-- A store above `lo` and above the word fact `hL`. -/
macro "klstore" : tactic => `(tactic|
  (have h' := kl_mstore run hs hr hm hkx hF hL h60 (by ktac) (by ktac)
   clear run hs hr hm hkx hF hL; obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hL, run⟩ := h'; xfin))

macro "klwalk" : tactic => `(tactic| repeat (first | ystep0 | klstore))

theorem add_lit_toNat {x c : B256} (n : Nat) (hc : c.toNat = n) (hx : x.toNat + n < 2 ^ 256) :
    (x + c).toNat = x.toNat + n := by
  rw [toNat_add_small (by omega), hc]

/-! ## `_treeInput` and `_f` -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`_treeInput` from its entry** (0x246b): packs the address at `a` and lays the 70-byte block
at the free pointer `fp`, moving it to `fp + 0x80`; 387 adjusted gas, every store at `fp` or
above. -/
theorem tin_gas {d : Devm} {x0 x1 a r fp : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x0 :: x1 :: a :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hfpw : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat) (hroom : fp.toNat + 0x100 ≤ memCap)
    (run : RunX prog sevm d t_246b_c62 o) (ha : a.toNat + 0xc0 ≤ memCap := by ztac) :
    ∃ D, o = .returned D ∧ D.stack = fp :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX fp.toNat img img' ∧
        ImgWord img' 0x40 (fp + Bytes.toB256 [128])) ∧ adj d = adj D + 387 := by
  have hg : adj d = adj d + 0 := rfl
  have hkx : KeepX fp.toNat img img := KeepX.refl _ _
  have hlo : fp.toNat ≤ fp.toNat := Nat.le_refl _
  have hfp : fp.toNat < 2 ^ 64 := by omega
  repeat ystep0
  fjump
  repeat ystep0
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  kwalk
  have h' := ks_mstore_fp run hs hr hm hkx (by decide)
  clear run hs hr hm hkx
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin
  kfwalk
  fret
  simp only [litToNat, ceilDiv_eq] at hg
  exact ⟨D, rfl, hD, hr, ⟨_, hm, hkx, hF⟩, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The copy at 0x414f: the 110 bytes after the length word at `p` to `q`, a zero word after
them; returns `q + 110`. -/
theorem enc0_gas {d : Devm} {p q r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = p :: q :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hL : ImgWord img p.toNat (Bytes.toB256 [110])) (hq : q.toNat + 0x100 ≤ memCap)
    (run : RunX prog sevm d t_414f_c69 o) (hp : p.toNat + 0x90 ≤ memCap := by ztac) :
    ∃ D e, o = .returned D ∧ D.stack = e :: S ∧ e.toNat = q.toNat + 110 ∧ Ready D ∧
      Fr q.toNat img D.memory ∧ adj d = adj D + 77 := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 q.toNat img img := Keep.refl _ _ _
  have hlo : q.toNat ≤ q.toNat := Nat.le_refl _
  have hqq : q.toNat < 2 ^ 64 := by omega
  repeat ystep0
  rw [ImgWord.read hL] at hs
  have h' := fs_mcopy run hs hr hm hkp (by addr_tac)
  clear run hs hr hm hkp
  obtain ⟨d, img', hs, hc, hr, hm, hkp, run⟩ := h'; xfin
  fwalk
  fret
  simp only [litToNat, ceilDiv_eq] at hg
  refine ⟨D, _, rfl, hD, ?_, hr, ⟨_, hm, hkp⟩, by omega⟩
  simp only [B256.toNat_add, Jaune.Nat.lo, litToNat]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The encoder at 0x4378 around the copy. -/
theorem enc_gas {d : Devm} {q p r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = q :: p :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hL : ImgWord img p.toNat (Bytes.toB256 [110])) (hq : q.toNat + 0x100 ≤ memCap)
    (run : RunX prog sevm d t_4378_c86 o) (hp : p.toNat + 0x90 ≤ memCap := by ztac) :
    ∃ D e, o = .returned D ∧ D.stack = e :: S ∧ e.toNat = q.toNat + 110 ∧ Ready D ∧
      Fr q.toNat img D.memory ∧ adj d = adj D + 121 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ e, D.stack = e :: _ ∧ e.toNat = q.toNat + 110 ∧
      Ready D ∧ Fr q.toNat img D.memory ∧ adj d₁ = adj D + 77)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, e, ho, hD, he, hrD, hFD, hgD⟩ := enc0_gas hs hr hm hL hq run
      exact ⟨D, ho, e, hD, he, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨e, hs, he, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  repeat ystep0
  fret
  exact ⟨D, e, rfl, hD, he, hr, ⟨_, hm, hk'⟩, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The decoder at 0x438a: one word back, 56; a short return reverts. -/
theorem dec_gas {d : Devm} {x y r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_438a_c87 o) (hx : x.toNat + 0x20 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + 56 := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  have h' := ys_slt run hs hr hm
  clear run hs hr hm
  obtain ⟨d, _, hs, hc, hr, hm, run⟩ := h'; xfin
  repeat ystep0
  fbranch
  · clear hm
    xdead
  · repeat ystep0
    fret
    exact ⟨D, _, rfl, hD, hr, hm, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`_f` from its entry, with its frame** (0x1f2b, SLH-DSA's `F` on a FORS leaf): with the free
pointer `fp` at 0x40, every run returns one word having lowered `adj` by exactly 946 (208 of it
the `STATICCALL` to SHA-256 on 110 bytes); every byte below `fp` ends as it was. -/
theorem f_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {v a sp r fp : B256} {img0 : Bytes}
    {S : List B256} {o : Outcome} (hs : d.stack = v :: a :: sp :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img0) (hfpw : ImgWord img0 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 0x200 ≤ memCap) (run : RunX prog sevm d t_1f2b_c60 o)
    (ha : a.toNat + 0xc0 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ Fr fp.toNat img0 D.memory ∧
      adj d = adj D + 946 := by
  have hg : adj d = adj d + 0 := rfl
  have hkx : KeepX fp.toNat img0 img0 := KeepX.refl _ _
  have hlo : fp.toNat ≤ fp.toNat := Nat.le_refl _
  have hfp : fp.toNat < 2 ^ 64 := by omega
  -- the checkpoint and the packed address
  repeat ystep0
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  fjump
  repeat ystep0
  -- the free pointer past the block
  have h' := ks_mstore_fp run hs hr hm hkx (by decide)
  clear run hs hr hm hkx
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin
  obtain ⟨q, hq⟩ : ∃ v : B256, fp + Bytes.toB256 [160] = v := ⟨_, rfl⟩
  rw [hq] at hF
  have hqv : q.toNat = fp.toNat + 160 := by
    rw [← hq]
    exact add_lit_toNat 160 (by decide) (by omega)
  -- the length word at fp
  repeat ystep0
  have h' := kf_mstore_self run hs hr hm hkx hF h60 hlo
  clear run hs hr hm hkx hF
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hL, run⟩ := h'; xfin
  -- the block
  klwalk
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hF] at hs
  -- encode
  have h' := yn_callS (P := fun d₁ D => ∃ e, D.stack = e :: _ ∧ e.toNat = q.toNat + 110 ∧
      Ready D ∧ Fr q.toNat img D.memory ∧ adj d₁ = adj D + 121)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, e, ho, hD, he, hrD, hFD, hgD⟩ := enc_gas hs hr hm hL (by omega) run
      exact ⟨D, ho, e, hD, he, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨e, hs, he, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkx := hkx.frame hk' (by omega) (by omega)
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by omega)
  clear hk' hL
  -- the hash
  repeat ystep0
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hF] at hs
  have hkq : Keep 0 q.toNat img' img' := Keep.refl _ _ _
  have h' := fs_sha (by decide) hpre hfork run hs hr hm hkq (Nat.le_refl _)
  clear run hs hr hm hkq
  obtain ⟨d, w, hs, hok, hr, run⟩ := h'
  by_cases hw0 : w = 0
  · subst hw0
    clear hg
    have hg : adj d = adj d + 0 := rfl
    xwalk
    xbranch
    · xdead
    · exact (hw (by decide)).elim
  · obtain ⟨hc, img, hm, hkq⟩ := hok hw0
    clear hok
    have his : (e - q).toNat = 110 := by
      rw [sub_toNat_of_le (by omega)]
      omega
    have h108 : shaCost 110 = 108 := by
      have := shaCost_110
      rwa [show (Bytes.toB256 [110]).toNat = 110 by decide] at this
    rw [his, h108] at hc
    xfin
    replace hkx := hkx.frame hkq (by omega) (by omega)
    replace hF := hkq.imgWord hF (Nat.zero_le _) (by omega)
    clear hkq
    repeat ystep0
    fbranch
    · clear hm
      xdead
    · repeat ystep0
      rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hF] at hs
      have h' := ks_mstore_fp run hs hr hm hkx (by decide)
      clear run hs hr hm hkx hF
      obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin
      repeat ystep0
      -- decode
      have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
          MemOk D.memory img ∧ adj d₁ = adj D + 56)
        rfl run hs hr hm
        (fun hs hr hm run => by
          obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ := dec_gas hs hr hm run
          exact ⟨D, ho, w, hD, hrD, hmD, hgD⟩)
      clear run hs hr hm
      obtain ⟨d₁, d, h8, ⟨w, hs, hr, hm, hc⟩, run⟩ := h'
      replace hg := acc_call hg h8 hc
      clear h8 hc
      -- put the free pointer back
      repeat ystep0
      have h' := ks_mstore_fp run hs hr hm hkx (by decide)
      clear run hs hr hm hkx hF
      obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin
      repeat ystep0
      fret
      exact ⟨D, _, rfl, hD, hr, ⟨_, hm, KeepX.close hkx hfpw hF⟩, by omega⟩

/-! ## `_forsTripleStep` -/

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic _root_.Lean.Meta in
/-- `kfwalk_ld` steps a `kfwalk` through the next `MLOAD` and stops right after it. -/
elab "kfwalk_ld" : tactic => do
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "kfwalk_ld: no fuel left"
    | fuel + 1 => do
      let isLoad ← withMainContext do
        let decl ← getLocalDeclFromUserName `run
        let ty ← instantiateMVars decl.type
        let args := ty.getAppArgs
        if args.size ≤ 3 then return false
        let t ← whnfD args[3]!
        unless t.isAppOfArity ``SFunc.next 2 do return false
        let i ← whnfD (t.getArg! 0)
        unless i.isAppOfArity ``Ninst.reg 1 do return false
        return (← whnfD (i.getArg! 0)).isConstOf ``Rinst.mload
      evalTactic (← `(tactic| first | ystep0 | kfstore))
      if isLoad then return
      loop fuel
  loop 100000

set_option hygiene false in
/-- A call of `_treeInput` at the free pointer `fpc`: `hkx` kept, `hF'` the moved free pointer. -/
macro "tcall " fpc:ident : tactic => `(tactic| (
  have h' := yn_callS (P := fun d₁ D => D.stack = $fpc :: _ ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX ($fpc).toNat img img' ∧
        ImgWord img' 0x40 ($fpc + Bytes.toB256 [128])) ∧ adj d₁ = adj D + 387)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, ho, hD, hrD, hKD, hgD⟩ := tin_gas hs hr hm hF (by omega) (by omega) run
      exact ⟨D, ho, hD, hrD, hKD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨hs, hr, ⟨img, hm, hk', hF'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkx := hkx.trans (hk'.mono (by omega))
  clear hk' hF))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The end of `_forsTripleStep` at 0x2198: `finishTriple` on the three blocks, the three nodes
into the group at `g`, the free pointer back to `fp0`; exactly 53,177. -/
theorem stepD_gas {d : Devm} {i3 c u i2 i1 fp0 h off g sp cl co r fp3 : B256} {img0 img : Bytes}
    {S : List B256} {o : Outcome}
    (hs : d.stack = i3 :: c :: u :: i2 :: i1 :: fp0 :: h :: off :: g :: sp :: cl :: co :: r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hkx : KeepX (g.toNat + 0x60) img0 img)
    (hF : ImgWord img 0x40 fp3) (hfpw : ImgWord img0 0x40 fp0) (hg60 : 0x60 ≤ g.toNat)
    (hgf : g.toNat + 0x60 ≤ fp3.toNat) (hroom : fp3.toNat + 0x2100 ≤ memCap)
    (run : RunX prog sevm d t_2198_c79 o)
    (hi3 : i3.toNat + 128 ≤ memCap := by ztac) (hi2 : i2.toNat + 128 ≤ memCap := by ztac)
    (hi1 : i1.toNat + 128 ≤ memCap := by ztac) (hsp : sp.toNat + 64 ≤ memCap := by ztac) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ Ready D ∧ Fr (g.toNat + 0x60) img0 D.memory ∧
      adj d = adj D + 53177 := by
  have hg : adj d = adj d + 0 := rfl
  have h60 : 0x60 ≤ g.toNat + 0x60 := by omega
  have hgg : g.toNat < 2 ^ 64 := by omega
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2 w3, D.stack = w1 :: w2 :: w3 :: _ ∧ Ready D ∧
      Fr fp3.toNat img D.memory ∧ adj d₁ = adj D + 52932)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, w3, ho, hD, hrD, hFD, hgD⟩ :=
        ftriple_gas hs hr hm hF (by omega) hroom run
      exact ⟨D, ho, w1, w2, w3, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w1, w2, w3, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkx := hkx.frame hk' hgf (by omega)
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by omega)
  clear hk'
  kfwalk
  have h' := ks_mstore_fp run hs hr hm hkx (by decide)
  clear run hs hr hm hkx hF
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, run⟩ := h'; xfin
  repeat ystep0
  fret
  exact ⟨D, rfl, hD, hr, ⟨_, hm, KeepX.close hkx hfpw hF⟩, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The third lane at 0x215c: its block, at most 483 with the odd index, then `stepD_gas`. -/
theorem stepC_gas {d : Devm} {c2 z u i2 i1 fp0 h off g sp cl co r fp2 a3 : B256} {img0 img : Bytes}
    {S : List B256} {o : Outcome}
    (hs : d.stack = c2 :: z :: u :: i2 :: i1 :: fp0 :: h :: off :: g :: sp :: cl :: co :: r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hkx : KeepX (g.toNat + 0x60) img0 img)
    (hF : ImgWord img 0x40 fp2) (hfpw : ImgWord img0 0x40 fp0) (hg60 : 0x60 ≤ g.toNat)
    (hgf : g.toNat + 0x60 ≤ fp2.toNat) (hroom : fp2.toNat + 0x2200 ≤ memCap)
    (run : RunX prog sevm d t_215c_c79 o)
    (hA3 : ImgWord img0 (g.toNat + 0x40) a3) (ha3 : a3.toNat + 0xc0 ≤ memCap)
    (hi2 : i2.toNat + 128 ≤ memCap := by ztac) (hi1 : i1.toNat + 128 ≤ memCap := by ztac)
    (hsp : sp.toNat + 64 ≤ memCap := by ztac) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ Ready D ∧ Fr (g.toNat + 0x60) img0 D.memory ∧
      adj d ≤ adj D + 53660 := by
  have hg : adj d = adj d + 0 := rfl
  have h60 : 0x60 ≤ g.toNat + 0x60 := by omega
  have hgg : g.toNat < 2 ^ 64 := by omega
  obtain ⟨fp3, hq⟩ : ∃ v : B256, fp2 + Bytes.toB256 [128] = v := ⟨_, rfl⟩
  have h3 : fp3.toNat = fp2.toNat + 128 := by
    rw [← hq]
    exact add_lit_toNat 128 (by decide) (by omega)
  repeat ystep0
  fbranch
  · repeat ystep0
    rw [ImgWord.read_lc g (Bytes.toB256 [64]) (hkx.2.imgWord hA3 (by omega) (by omega))
      (by simp only [litToNat, Nat.add_zero]) (by omega)] at hs
    tcall fp2
    rw [hq] at hF'
    repeat ystep0
    fjump
    rw [show t_2198_c88 = t_2198_c79 from rfl] at run
    obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
      stepD_gas hs hr hm hkx hF' hfpw hg60 (by omega) (by omega) run
    exact ⟨D, ho, hD, hrD, hFD, by omega⟩
  · repeat ystep0
    rw [ImgWord.read_lc g (Bytes.toB256 [64]) (hkx.2.imgWord hA3 (by omega) (by omega))
      (by simp only [litToNat, Nat.add_zero]) (by omega)] at hs
    tcall fp2
    rw [hq] at hF'
    obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
      stepD_gas hs hr hm hkx hF' hfpw hg60 (by omega) (by omega) run
    exact ⟨D, ho, hD, hrD, hFD, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The second lane at 0x2105: its block and the third lane's sibling offset, at most 635, then
`stepC_gas`. -/
theorem stepB_gas {d : Devm} {c1 z u i1 fp0 h off g sp cl co r fp1 a2 a3 : B256} {img0 img : Bytes}
    {S : List B256} {o : Outcome}
    (hs : d.stack = c1 :: z :: u :: i1 :: fp0 :: h :: off :: g :: sp :: cl :: co :: r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hkx : KeepX (g.toNat + 0x60) img0 img)
    (hF : ImgWord img 0x40 fp1) (hfpw : ImgWord img0 0x40 fp0) (hg60 : 0x60 ≤ g.toNat)
    (hgf : g.toNat + 0x60 ≤ fp1.toNat) (hroom : fp1.toNat + 0x2300 ≤ memCap)
    (run : RunX prog sevm d t_2105_c64 o)
    (hA2 : ImgWord img0 (g.toNat + 0x20) a2) (ha2 : a2.toNat + 0xc0 ≤ memCap)
    (hA3 : ImgWord img0 (g.toNat + 0x40) a3) (ha3 : a3.toNat + 0xc0 ≤ memCap)
    (hi1 : i1.toNat + 128 ≤ memCap := by ztac) (hsp : sp.toNat + 64 ≤ memCap := by ztac) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ Ready D ∧ Fr (g.toNat + 0x60) img0 D.memory ∧
      adj d ≤ adj D + 54295 := by
  have hg : adj d = adj d + 0 := rfl
  have h60 : 0x60 ≤ g.toNat + 0x60 := by omega
  have hgg : g.toNat < 2 ^ 64 := by omega
  obtain ⟨fp2, hq⟩ : ∃ v : B256, fp1 + Bytes.toB256 [128] = v := ⟨_, rfl⟩
  have h2 : fp2.toNat = fp1.toNat + 128 := by
    rw [← hq]
    exact add_lit_toNat 128 (by decide) (by omega)
  repeat ystep0
  fbranch
  · repeat ystep0
    rw [ImgWord.read_lc g (Bytes.toB256 [32]) (hkx.2.imgWord hA2 (by omega) (by omega))
      (by simp only [litToNat, Nat.add_zero]) (by omega)] at hs
    tcall fp1
    rw [hq] at hF'
    repeat ystep0
    fjump
    rw [show t_2140_c78 = t_2140_c64 from rfl] at run
    repeat ystep0
    hadd
    repeat ystep0
    fjump
    obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
      stepC_gas hs hr hm hkx hF' hfpw hg60 (by omega) (by omega) run hA3 ha3
    exact ⟨D, ho, hD, hrD, hFD, by omega⟩
  · repeat ystep0
    rw [ImgWord.read_lc g (Bytes.toB256 [32]) (hkx.2.imgWord hA2 (by omega) (by omega))
      (by simp only [litToNat, Nat.add_zero]) (by omega)] at hs
    tcall fp1
    rw [hq] at hF'
    repeat ystep0
    hadd
    repeat ystep0
    fjump
    obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
      stepC_gas hs hr hm hkx hF' hfpw hg60 (by omega) (by omega) run hA3 ha3
    exact ⟨D, ho, hD, hrD, hFD, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`_forsTripleStep` from its entry, with its frame** (0x2039): one level of the three FORS
trees.  With the group at `g` holding the three address pointers `a1`, `a2`, `a3` and the free
pointer `fp` at 0x40, every run returns having lowered `adj` by at most 55,207 (11 less for each
even index); it writes the address fields at `a_i + 0x80` and `a_i + 0xa0`, the group's fields
from `g + 0x60` and the memory above `fp`, so every byte below `g + 0x60` ends as it was. -/
theorem step_gas {d : Devm} {h off g sp cl co r fp a1 a2 a3 : B256} {img0 : Bytes}
    {S : List B256} {o : Outcome} (hs : d.stack = h :: off :: g :: sp :: cl :: co :: r :: S)
    (hr : Ready d) (hm : MemOk d.memory img0) (hfpw : ImgWord img0 0x40 fp)
    (hA1 : ImgWord img0 g.toNat a1) (hA2 : ImgWord img0 (g.toNat + 0x20) a2)
    (hA3 : ImgWord img0 (g.toNat + 0x40) a3) (hg60 : 0x60 ≤ g.toNat)
    (ha1 : g.toNat + 0x60 ≤ a1.toNat) (ha2 : g.toNat + 0x60 ≤ a2.toNat)
    (ha3 : g.toNat + 0x60 ≤ a3.toNat) (ha1f : a1.toNat + 0xc0 ≤ fp.toNat)
    (ha2f : a2.toNat + 0xc0 ≤ fp.toNat) (ha3f : a3.toNat + 0xc0 ≤ fp.toNat)
    (hgf : g.toNat + 0x140 ≤ fp.toNat) (hroom : fp.toNat + 0x2400 ≤ memCap)
    (run : RunX prog sevm d t_2039_c37 o) (hsp : sp.toNat + 64 ≤ memCap := by ztac) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ Ready D ∧ Fr (g.toNat + 0x60) img0 D.memory ∧
      adj d ≤ adj D + 55207 := by
  have hg : adj d = adj d + 0 := rfl
  have h60 : 0x60 ≤ g.toNat + 0x60 := by omega
  have hgg : g.toNat < 2 ^ 64 := by omega
  have hb1 : a1.toNat < 2 ^ 64 := by omega
  have hb2 : a2.toNat < 2 ^ 64 := by omega
  have hb3 : a3.toNat < 2 ^ 64 := by omega
  have hkx : KeepX (g.toNat + 0x60) img0 img0 := KeepX.refl _ _
  have hF := hfpw
  have e20 : (g + Bytes.toB256 [32]).toNat = g.toNat + 0x20 :=
    add_lit_toNat 32 (by decide) (by omega)
  have e40 : (g + Bytes.toB256 [64]).toNat = g.toNat + 0x40 :=
    add_lit_toNat 64 (by decide) (by omega)
  obtain ⟨fp1, hq⟩ : ∃ v : B256, fp + Bytes.toB256 [128] = v := ⟨_, rfl⟩
  have h1 : fp1.toNat = fp.toNat + 128 := by
    rw [← hq]
    exact add_lit_toNat 128 (by decide) (by omega)
  -- the checkpoint and the three address pointers' height and index fields
  kfwalk_ld
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  kfwalk_ld
  rw [ImgWord.read hA1] at hs
  kfwalk_ld
  kfwalk_ld
  rw [ImgWord.read (hkx.2.imgWord hA1 (by omega) (by omega))] at hs
  kfwalk_ld
  rw [e20, ImgWord.read (hkx.2.imgWord hA2 (by omega) (by omega))] at hs
  kfwalk_ld
  kfwalk_ld
  rw [e20, ImgWord.read (hkx.2.imgWord hA2 (by omega) (by omega))] at hs
  kfwalk_ld
  rw [e40, ImgWord.read (hkx.2.imgWord hA3 (by omega) (by omega))] at hs
  kfwalk_ld
  kfwalk_ld
  rw [e40, ImgWord.read (hkx.2.imgWord hA3 (by omega) (by omega))] at hs
  kfwalk
  -- the first lane
  fbranch
  · repeat ystep0
    rw [ImgWord.read_lc g (Bytes.toB256 []) (hkx.2.imgWord hA1 (by omega) (by omega))
      (by simp only [litToNat, Nat.add_zero]) (by omega)] at hs
    tcall fp
    rw [hq] at hF'
    repeat ystep0
    fjump
    rw [show t_20ed_c63 = t_20ed_c37 from rfl] at run
    repeat ystep0
    hadd
    repeat ystep0
    fjump
    obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
      stepB_gas hs hr hm hkx hF' hfpw hg60 (by omega) (by omega) run hA2 (by omega) hA3
        (by omega)
    exact ⟨D, ho, hD, hrD, hFD, by omega⟩
  · repeat ystep0
    rw [ImgWord.read_lc g (Bytes.toB256 []) (hkx.2.imgWord hA1 (by omega) (by omega))
      (by simp only [litToNat, Nat.add_zero]) (by omega)] at hs
    tcall fp
    rw [hq] at hF'
    repeat ystep0
    hadd
    repeat ystep0
    fjump
    obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
      stepB_gas hs hr hm hkx hF' hfpw hg60 (by omega) (by omega) run hA2 (by omega) hA3
        (by omega)
    exact ⟨D, ho, hD, hrD, hFD, by omega⟩

/-! ## `_forsTriple` -/

section K2

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome}
  {img img0 imgS : Bytes} {lo a b : Nat}

/-- A load of the free pointer's word. -/
theorem kf_mload40 {x w : B256} (run : RunX fs sevm d (.next (.reg .mload) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) (hm : MemOk d.memory img) (hF : ImgWord img 0x40 w)
    (hx : x = Bytes.toB256 [64])
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d', d'.stack = w :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mload run hs hr hm hz
  subst hx
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hF] at hs'
  exact ⟨d', hs', hc, hr', hm', run'⟩

/-- A store above `lo` and above a second kept window `[a, b)`. -/
theorem k2_mstore {x y w : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hky : Keep a b imgS img) (hF : ImgWord img 0x40 w)
    (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat) (hy : b ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ Keep a b imgS img' ∧ ImgWord img' 0x40 w ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, hky.write (.inl hy),
    hF.write_other (by omega), run'⟩

/-- A new free pointer. -/
theorem k2_mstore_fp {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hky : Keep a b imgS img) (ha : 0x60 ≤ a)
    (hx : x = Bytes.toB256 [64])
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ Keep a b imgS img' ∧ ImgWord img' 0x40 y ∧ RunX fs sevm d' f o := by
  subst hx
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide] at hm'
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_fp y,
    hky.write (.inr (by rw [B256.length_toBytes]; omega)), ImgWord.write_self _ _ _, run'⟩

/-- A store above `lo` that keeps two word facts below it and leaves its own word readable. -/
theorem kp_mstore {x y w u1 u2 : B256} {m1 m2 : Nat}
    (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hF : ImgWord img 0x40 w) (h1 : ImgWord img m1 u1)
    (h2 : ImgWord img m2 u2) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat) (hx1 : m1 + 32 ≤ x.toNat)
    (hx2 : m2 + 32 ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' m1 u1 ∧ ImgWord img' m2 u2 ∧
      ImgWord img' x.toNat y ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, hF.write_other (by omega),
    h1.write_other hx1, h2.write_other hx2, ImgWord.write_self _ _ _, run'⟩

end K2

theorem ImgWord.gen {img : Bytes} {o : Nat} {w : B256} (h : ImgWord img o w) :
    ∃ v, ImgWord img o v ∧ v = w := ⟨w, h, rfl⟩

theorem le_chain {a b c e K1 K2 B T : Nat} (h1 : a ≤ b + K1) (h2 : b = c + K2)
    (h3 : c ≤ e + B) (hT : B + K1 + K2 ≤ T) : a ≤ e + T := by
  omega

theorem le_call {a x y z K c : Nat} (hg : a = x + K) (h8 : x = y + 8) (hc : y ≤ z + c) :
    a ≤ z + (c + (8 + K)) := by
  omega

set_option hygiene false in
/-- One step of the two-window walk: the free pointer's loads and stores, the stack steps, and
stores above `lo` and above the window `hky`. -/
macro "k2step" : tactic => `(tactic| first
  | (have h' := kf_mload40 run hs hr hm hF (by with_reducible rfl)
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := k2_mstore_fp run hs hr hm hkx hky ha60 (by with_reducible rfl)
     clear run hs hr hm hkx hky hF
     obtain ⟨d, img, hs, hc, hr, hm, hkx, hky, hF, run⟩ := h'; xfin)
  | ystep0
  | (have h' := k2_mstore run hs hr hm hkx hky hF h60 (by ktac) (by ktac)
     clear run hs hr hm hkx hky hF
     obtain ⟨d, img, hs, hc, hr, hm, hkx, hky, hF, run⟩ := h'; xfin))

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic _root_.Lean.Meta in
/-- Repeat `k2step`, take the checked-arithmetic calls and the jumps, and stop at anything else,
or at the tree `target?` if one is given. -/
def k2loop (target? : Option Name) (stepTac : TSyntax `tactic) : TacticM Unit := do
  let tc? ← target?.mapM fun c => whnfD (mkConst c)
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "k2run: no fuel left"
    | fuel + 1 => do
      let (atStop, kind) ← withMainContext do
        let decl ← getLocalDeclFromUserName `run
        let ty ← instantiateMVars decl.type
        let args := ty.getAppArgs
        if args.size ≤ 3 then return (false, 0)
        let t0 := args[3]!
        let t ← whnfD t0
        let atStop := match target?, tc? with
          | some c, some tc => t0.isConstOf c || t == tc
          | _, _ => false
        if t.isAppOfArity ``SFunc.jump 1 then return (atStop, 1000)
        if t.isAppOfArity ``SFunc.callNext 2 then
          let k ← whnfD (t.getArg! 0)
          return (atStop, k.rawNatLit?.getD 2000)
        return (atStop, 0)
      if atStop then return
      let tac ← match kind with
        | 1000 => `(tactic| fjump)
        | 24 => `(tactic| hadd32)
        | 32 => `(tactic| hmul32)
        | 33 => `(tactic| hsub32)
        | 34 => `(tactic| hmul)
        | 35 => `(tactic| hadd)
        | _ => pure stepTac
      let s ← saveState
      try withoutRecover (evalTactic tac)
      catch _ => s.restore; return
      loop fuel
  loop 100000

/-- `k2run` walks with `k2step` and the helper calls until it cannot. -/
elab "k2run" : tactic => do k2loop none (← `(tactic| k2step))

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic in
/-- `k2to t` walks like `k2run` and stops at the tree `t`. -/
elab "k2to " c:ident : tactic => do
  k2loop (some (← realizeGlobalConstNoOverloadWithInfo c)) (← `(tactic| k2step))

set_option hygiene false in
/-- A call of `_f` under the free pointer `fps`, keeping both windows. -/
macro "fcall " fps:ident : tactic => `(tactic| (
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
      Fr ($fps).toNat img D.memory ∧ adj d₁ = adj D + 946)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hFD, hgD⟩ :=
        f_gas hpre hfork hs hr hm hF (by omega) (by omega) run
      exact ⟨D, ho, w, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨_, hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkx := hkx.frame hk' (by omega) (by omega)
  replace hky := hky.trans (hk'.mono (Nat.zero_le _) (by omega))
  replace hF := hk'.imgWord hF (Nat.zero_le _) (by omega)
  clear hk'))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The height loop of `_forsTriple` at 0x1bd2: level `j` on top, `k = 14 - j` levels to go,
each a `_forsTripleStep` and 264 around it; leaving it reads the three roots and puts the free
pointer back (133). -/
theorem tloop_gas : ∀ (k : Nat) {d : Devm}
    {j off g fpT z1 z2 z3 base i mdv hsh sl so r fps a1 a2 a3 pst : B256} {imgL img : Bytes}
    {S : List B256} {o : Outcome},
    j.toNat + k = 14 →
    d.stack = j :: off :: g :: fpT :: z1 :: z2 :: z3 :: base :: i :: mdv :: hsh :: sl :: so ::
      r :: S →
    Ready d → MemOk d.memory img → Keep 0 (g.toNat + 0x60) imgL img →
    ImgWord imgL 0x40 fps → ImgWord imgL g.toNat a1 → ImgWord imgL (g.toNat + 0x20) a2 →
    ImgWord imgL (g.toNat + 0x40) a3 → 0x60 ≤ g.toNat →
    g.toNat + 0x60 ≤ a1.toNat → g.toNat + 0x60 ≤ a2.toNat → g.toNat + 0x60 ≤ a3.toNat →
    a1.toNat + 0xc0 ≤ fps.toNat → a2.toNat + 0xc0 ≤ fps.toNat → a3.toNat + 0xc0 ≤ fps.toNat →
    g.toNat + 0x140 ≤ fps.toNat → fps.toNat + 0x2400 ≤ memCap → hsh.toNat + 0x40 ≤ memCap →
    ImgWord imgL (hsh.toNat + 0x20) pst → pst.toNat + 64 ≤ memCap → hsh.toNat + 0x40 ≤ g.toNat →
    RunX prog sevm d t_1bd2_c38 o →
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX (g.toNat + 0x60) imgL img' ∧
        ImgWord img' 0x40 fpT) ∧
      adj d ≤ adj D + (55471 * k + 133) := by
  intro k
  induction k with
  | zero =>
    intro d j off g fpT z1 z2 z3 base i mdv hsh sl so r fps a1 a2 a3 pst imgL img S o hk hs hr hm
      hkl hF hA1 hA2 hA3 hg60 ha1 ha2 ha3 ha1f ha2f ha3f hgf hroom hhsh hST hstp hhg run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [14]).toNat = 14 by decide] at this
      omega
    · repeat ystep0
      have hkx := KeepX.of_keep hkl (by omega)
      have h' := ks_mstore_fp run hs hr hm hkx (by decide)
      clear run hs hr hm hkx
      obtain ⟨d, img, hs, hc, hr, hm, hkx, hF', run⟩ := h'; xfin
      repeat ystep0
      fret
      exact ⟨D, _, _, _, rfl, hD, hr, ⟨_, hm, hkx, hF'⟩, by omega⟩
  | succ k ih =>
    intro d j off g fpT z1 z2 z3 base i mdv hsh sl so r fps a1 a2 a3 pst imgL img S o hk hs hr hm
      hkl hF hA1 hA2 hA3 hg60 ha1 ha2 ha3 ha1f ha2f ha3f hgf hroom hhsh hST hstp hhg run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [14]).toNat = 14 by decide] at hlt
      repeat ystep0
      hadd
      repeat ystep0
      hadd32
      repeat ystep0
      strw (hkl.imgWord hST (Nat.zero_le _) (by omega))
      have h' := yn_callS (P := fun d₁ D => D.stack = _ ∧ Ready D ∧
          Fr (g.toNat + 0x60) img D.memory ∧ adj d₁ ≤ adj D + 55207)
        rfl run hs hr hm
        (fun hs hr hm run => by
          obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ := step_gas hs hr hm
            (hkl.imgWord hF (Nat.zero_le _) (by omega))
            (hkl.imgWord hA1 (Nat.zero_le _) (by omega))
            (hkl.imgWord hA2 (Nat.zero_le _) (by omega))
            (hkl.imgWord hA3 (Nat.zero_le _) (by omega)) hg60 ha1 ha2 ha3 ha1f ha2f ha3f hgf
            hroom run
          exact ⟨D, ho, hD, hrD, hFD, hgD⟩)
      clear run hs hr hm
      obtain ⟨d₁, d, h8, ⟨hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
      have hg' := le_call hg h8 hc
      clear hg h8 hc
      have hg : adj d = adj d + 0 := rfl
      repeat ystep0
      fjump
      obtain ⟨h1, h1'⟩ := add_both (x := j) (c := Bytes.toB256 [1]) (by rw [lit1]; omega)
      rw [lit1] at h1 h1'
      obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ := ih (by omega) hs hr hm (hkl.trans hk') hF
        hA1 hA2 hA3 hg60 ha1 ha2 ha3 ha1f ha2f ha3f hgf hroom hhsh hST hstp hhg run
      refine ⟨D, w1, w2, w3, ho, hD, hrD, hKD, ?_⟩
      exact le_chain hg' hg hgD (by rw [Nat.mul_succ])
    · have := ge_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [14]).toNat = 14 by decide] at this
      omega


section KP

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome}
  {img img0 imgS : Bytes} {lo a b : Nat}

/-- A store of a pointer word at `m`, inside the watched window: what the window held below
`m` survives it. -/
theorem kp_ptr {x y w : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hky : Keep a b imgS img) (hF : ImgWord img 0x40 w)
    (h60 : 0x60 ≤ lo) (hx : x.toNat = m) (hlo : lo ≤ m)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' m y ∧
      (∀ o' v, ImgWord imgS o' v → a ≤ o' → o' + 32 ≤ b → o' + 32 ≤ m → ImgWord img' o' v) ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  rw [hx] at hm'
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hlo, hF.write_other (by omega),
    ImgWord.write_self _ _ _,
    fun o' v hv h1 h2 h3 => (hky.imgWord hv h1 h2).write_other h3, run'⟩

end KP

theorem le_of_eq_le {a b c K B T : Nat} (h1 : a = b + K) (h2 : b ≤ c + B) (h : K + B ≤ T) :
    a ≤ c + T := by
  omega

theorem t_1bd2_c10_eq : t_1bd2_c10 = t_1bd2_c38 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Entering the height loop at level 0 with the three group pointers in place. -/
theorem tC_gas {d : Devm} {j off g z1 z2 z3 base i mdv hsh sl so r fps a1 a2 a3 pst : B256}
    {img0 imgL img : Bytes} {S : List B256} {o : Outcome} (hj : j.toNat = 0)
    (hs : d.stack = j :: off :: g :: g :: z1 :: z2 :: z3 :: base :: i :: mdv :: hsh :: sl :: so ::
      r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hkl : Keep 0 (g.toNat + 0x60) imgL img)
    (hkL : KeepX g.toNat img0 imgL) (hF : ImgWord imgL 0x40 fps)
    (hA1 : ImgWord imgL g.toNat a1) (hA2 : ImgWord imgL (g.toNat + 0x20) a2)
    (hA3 : ImgWord imgL (g.toNat + 0x40) a3) (hg60 : 0x60 ≤ g.toNat)
    (ha1 : g.toNat + 0x60 ≤ a1.toNat) (ha2 : g.toNat + 0x60 ≤ a2.toNat)
    (ha3 : g.toNat + 0x60 ≤ a3.toNat) (ha1f : a1.toNat + 0xc0 ≤ fps.toNat)
    (ha2f : a2.toNat + 0xc0 ≤ fps.toNat) (ha3f : a3.toNat + 0xc0 ≤ fps.toNat)
    (hgf : g.toNat + 0x140 ≤ fps.toNat) (hroom : fps.toNat + 0x2400 ≤ memCap)
    (run : RunX prog sevm d t_1bd2_c10 o) (hST : ImgWord imgL (hsh.toNat + 0x20) pst)
    (hstp : pst.toNat + 64 ≤ memCap) (hhg : hsh.toNat + 0x40 ≤ g.toNat)
    (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX g.toNat img0 img' ∧ ImgWord img' 0x40 g) ∧
      adj d ≤ adj D + 776727 := by
  rw [t_1bd2_c10_eq] at run
  obtain ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hm', hK, hF'⟩, hgD⟩ :=
    tloop_gas 14 (by omega) hs hr hm hkl hF hA1 hA2 hA3 hg60 ha1 ha2 ha3 ha1f ha2f ha3f hgf
      hroom hhsh hST hstp hhg run
  exact ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hm', hkL.trans (hK.mono (by omega)), hF'⟩,
    le_of_le_of_eq hgD (by norm_num)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_forsTriple` from 0x1969: the three group structures, the first two or three leaves,
and the height loop. -/
theorem tB_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm}
    {u g z1 z2 z3 base i mdv hsh sl so r w pst : B256} {img0 img : Bytes} {S : List B256}
    {o : Outcome}
    (hs : d.stack = u :: g :: g :: z1 :: z2 :: z3 :: base :: i :: mdv :: hsh :: sl :: so ::
      r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hkx : KeepX g.toNat img0 img)
    (hF : ImgWord img 0x40 w) (hw : w.toNat = g.toNat + 0x380) (h60 : 0x60 ≤ g.toNat)
    (hroom : g.toNat + 0x3000 ≤ memCap) (run : RunX prog sevm d t_1969_c9 o)
    (hST : ImgWord img0 (hsh.toNat + 0x20) pst) (hstp : pst.toNat + 64 ≤ memCap)
    (hh40 : 0x40 ≤ hsh.toNat) (hhg : hsh.toNat + 0x40 ≤ g.toNat)
    (hbase : base.toNat + 0xc0 ≤ memCap := by ztac) (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX g.toNat img0 img' ∧ ImgWord img' 0x40 g) ∧
      adj d ≤ adj D + 780927 := by
  have hg : adj d = adj d + 0 := rfl
  have hky : Keep 0x60 (g.toNat + 0x60) img img := Keep.refl _ _ _
  have ha60 : 0x60 ≤ 0x60 := Nat.le_refl _
  k2run
  have h' := kp_ptr (m := g.toNat) run hs hr hm hkx hky hF h60 (by ktac) (Nat.le_refl _)
  clear run hs hr hm hkx hF
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hP1, htr, run⟩ := h'; xfin
  clear htr hky
  have hky : Keep 0x60 (g.toNat + 0x60) img img := Keep.refl _ _ _
  k2run
  have h' := kp_ptr (m := g.toNat + 0x20) run hs hr hm hkx hky hF h60 (by ktac) (by omega)
  clear run hs hr hm hkx hF
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hP2, htr, run⟩ := h'; xfin
  replace hP1 := htr _ _ hP1 h60 (by omega) (by omega)
  clear htr hky
  have hky : Keep 0x60 (g.toNat + 0x60) img img := Keep.refl _ _ _
  k2run
  have h' := kp_ptr (m := g.toNat + 0x40) run hs hr hm hkx hky hF h60 (by ktac) (by omega)
  clear run hs hr hm hkx hF
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hP3, htr, run⟩ := h'; xfin
  replace hP1 := htr _ _ hP1 h60 (by omega) (by omega)
  replace hP2 := htr _ _ hP2 (by omega) (by omega) (by omega)
  clear htr hky
  obtain ⟨fps, hF, hfps⟩ := hF.gen
  have hfpn : fps.toNat = g.toNat + 0x5c0 := by subst hfps; ktac
  have hkL := hkx
  have hFL := hF
  have hky : Keep 0 (g.toNat + 0x60) img img := Keep.refl _ _ _
  k2run
  rw [ImgWord.read (hky.imgWord hP1 (Nat.zero_le _) (by omega))] at hs
  fcall fps
  k2run
  rw [ImgWord.read_rc g (Bytes.toB256 [32]) (hky.imgWord hP2 (Nat.zero_le _) (by omega))
    (by simp only [litToNat]) (by omega)] at hs
  fcall fps
  k2run
  fbranch
  · k2to t_1bd2_c10
    obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ := tC_gas (by decide) hs hr hm hky hkL hFL
      hP1 hP2 hP3 h60 (by ktac) (by ktac) (by ktac) (by ktac) (by ktac) (by ktac) (by omega)
      (by omega) run (hkL.2.imgWord hST (by omega) (by omega)) hstp hhg
    exact ⟨D, w1, w2, w3, ho, hD, hrD, hKD, le_of_eq_le hg hgD (by norm_num)⟩
  · k2run
    rw [ImgWord.read_rc g (Bytes.toB256 [64]) (hky.imgWord hP3 (Nat.zero_le _) (by omega))
      (by simp only [litToNat]) (by omega)] at hs
    fcall fps
    k2to t_1bd2_c10
    obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ := tC_gas (by decide) hs hr hm hky hkL hFL
      hP1 hP2 hP3 h60 (by ktac) (by ktac) (by ktac) (by ktac) (by ktac) (by ktac) (by omega)
      (by omega) run (hkL.2.imgWord hST (by omega) (by omega)) hstp hhg
    exact ⟨D, w1, w2, w3, ho, hD, hrD, hKD, le_of_eq_le hg hgD (by norm_num)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_forsTriple` from 0x18f9: the leaf count, and the third leaf index unless `i = 15`. -/
theorem tA_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm}
    {v g z1 z2 z3 base i mdv hsh sl so r w pst : B256} {img0 img : Bytes} {S : List B256}
    {o : Outcome}
    (hs : d.stack = v :: g :: g :: z1 :: z2 :: z3 :: base :: i :: mdv :: hsh :: sl :: so ::
      r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hkx : KeepX g.toNat img0 img)
    (hF : ImgWord img 0x40 w) (hwv : w.toNat = g.toNat + 0x380) (h60 : 0x60 ≤ g.toNat)
    (hroom : g.toNat + 0x3000 ≤ memCap) (run : RunX prog sevm d t_18f9_c8 o)
    (hST : ImgWord img0 (hsh.toNat + 0x20) pst) (hstp : pst.toNat + 64 ≤ memCap)
    (hh40 : 0x40 ≤ hsh.toNat) (hhg : hsh.toNat + 0x40 ≤ g.toNat)
    (hbase : base.toNat + 0xc0 ≤ memCap := by ztac) (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX g.toNat img0 img' ∧ ImgWord img' 0x40 g) ∧
      adj d ≤ adj D + 781484 := by
  have hg : adj d = adj d + 0 := rfl
  have hky : Keep 0x60 0x60 img img := Keep.refl _ _ _
  have ha60 : 0x60 ≤ 0x60 := Nat.le_refl _
  k2run
  fbranch
  · k2to t_1969_c9
    obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ :=
      tB_gas hpre hfork hs hr hm hkx hF hwv h60 hroom run hST hstp hh40 hhg
    exact ⟨D, w1, w2, w3, ho, hD, hrD, hKD, le_of_eq_le hg hgD (by norm_num)⟩
  · k2to t_1969_c9
    obtain ⟨D, w1, w2, w3, ho, hD, hrD, hKD, hgD⟩ :=
      tB_gas hpre hfork hs hr hm hkx hF hwv h60 hroom run hST hstp hh40 hhg
    exact ⟨D, w1, w2, w3, ho, hD, hrD, hKD, le_of_eq_le hg hgD (by norm_num)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_forsTriple` (0x1762): the roots of three FORS trees, `i`, `i + 1` and `i + 2` (only two
when `i = 15`), each from a leaf and fourteen levels of `_forsTripleStep`.  It returns three words
and puts the free pointer back. -/
theorem triple_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm}
    {base i mdv hsh sl so r fp pst : B256} {img0 : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = base :: i :: mdv :: hsh :: sl :: so :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img0) (hfpw : ImgWord img0 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 0x3000 ≤ memCap) (run : RunX prog sevm d t_1762_c54 o)
    (hST : ImgWord img0 (hsh.toNat + 0x20) pst) (hstp : pst.toNat + 64 ≤ memCap)
    (hh40 : 0x40 ≤ hsh.toNat) (hhg : hsh.toNat + 0x40 ≤ fp.toNat)
    (hbase : base.toNat + 0xc0 ≤ memCap := by ztac) (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w1 w2 w3, o = .returned D ∧ D.stack = w1 :: w2 :: w3 :: S ∧ Ready D ∧
      Fr fp.toNat img0 D.memory ∧ adj d ≤ adj D + 783049 := by
  have hg : adj d = adj d + 0 := rfl
  have hkx : KeepX fp.toNat img0 img0 := KeepX.refl _ _
  have hF := hfpw
  have hky : Keep 0x60 0x60 img0 img0 := Keep.refl _ _ _
  have ha60 : 0x60 ≤ 0x60 := Nat.le_refl _
  k2run
  fbranch
  · k2to t_18f9_c8
    obtain ⟨fpw, hF, hfps⟩ := hF.gen
    have hwv : fpw.toNat = fp.toNat + 0x380 := by subst hfps; ktac
    obtain ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hm', hK, hF'⟩, hgD⟩ :=
      tA_gas hpre hfork hs hr hm hkx hF hwv h60 hroom run hST hstp hh40 hhg
    exact ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hm', hK.close hfpw hF'⟩,
      le_of_eq_le hg hgD (by norm_num)⟩
  · k2to t_18f9_c8
    obtain ⟨fpw, hF, hfps⟩ := hF.gen
    have hwv : fpw.toNat = fp.toNat + 0x380 := by subst hfps; ktac
    obtain ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hm', hK, hF'⟩, hgD⟩ :=
      tA_gas hpre hfork hs hr hm hkx hF hwv h60 hroom run hST hstp hh40 hhg
    exact ⟨D, w1, w2, w3, ho, hD, hrD, ⟨img', hm', hK.close hfpw hF'⟩,
      le_of_eq_le hg hgD (by norm_num)⟩

theorem t_0448_c70_eq : t_0448_c70 = t_0448_c81 := rfl

theorem eq_chain {a b c K B T : Nat} (h1 : a = b + K) (h2 : b = c + B) (hT : K + B = T) :
    a = c + T := by
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The byte loop of 0x0445 at 0x0448: counter `j` on top, `k = len - j` bytes to go, 198 each;
leaving it returns the accumulated word (49).  It only reads memory. -/
theorem iloop_gas : ∀ (k : Nat) {d : Devm} {j acc len off md r : B256} {img : Bytes}
    {S : List B256} {o : Outcome},
    j.toNat + k = len.toNat → md.toNat + off.toNat + len.toNat + 64 ≤ memCap →
    d.stack = j :: acc :: len :: off :: md :: r :: S → Ready d → MemOk d.memory img →
    RunX prog sevm d t_0448_c81 o →
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + (198 * k + 49) := by
  intro k
  induction k with
  | zero =>
    intro d j acc len off md r img S o hk hmd hs hr hm run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      omega
    · repeat ystep0
      fret
      exact ⟨D, _, rfl, hD, hr, hm, by omega⟩
  | succ k ih =>
    intro d j acc len off md r img S o hk hmd hs hr hm run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have hlt := lt_of_iszero_lt hw
      repeat ystep0
      hadd
      repeat ystep0
      fbranch
      · xdead
      · repeat ystep0
        fjump
        have hlb := B256.toNat_lt len
        obtain ⟨h1, h1'⟩ := add_both (x := j) (c := Bytes.toB256 [1]) (by rw [lit1]; omega)
        rw [lit1] at h1 h1'
        obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ := ih (by omega) hmd hs hr hm run
        exact ⟨D, w, ho, hD, hrD, hmD, eq_chain hg hgD (by rw [Nat.mul_succ]; try omega)⟩
    · have := ge_of_iszero_lt hw
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x0445 reading `len` bytes of the message digest into a word: `198 × len + 54`, 5,994 for the
30 FORS index bytes, 1,440 and 450 for the 7 and 2 bytes of the tree and leaf indices. -/
theorem int_gas {d : Devm} {len off md r : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = len :: off :: md :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (run : RunX prog sevm d t_0445_c70 o)
    (hmd : md.toNat + off.toNat + len.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ MemOk D.memory img ∧
      adj d = adj D + (198 * len.toNat + 54) := by
  have hg : adj d = adj d + 0 := rfl
  ystep0
  ystep0
  ystep0
  rw [t_0448_c70_eq] at run
  obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ :=
    iloop_gas len.toNat (by rw [show (Bytes.toB256 []).toNat = 0 by decide]; omega) hmd hs hr hm run
  exact ⟨D, w, ho, hD, hrD, hmD, eq_chain hg hgD (by omega)⟩

/-! ## `_fors` -/

section KL2

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome}
  {img img0 : Bytes} {lo a b : Nat}

/-- A new free pointer, keeping a word fact `hL` above 0x60. -/
theorem kl_mstore_fp {x y u : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hL : ImgWord img m u) (hm60 : 0x60 ≤ m)
    (hx : x = Bytes.toB256 [64])
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ ImgWord img' 0x40 y ∧ ImgWord img' m u ∧ RunX fs sevm d' f o := by
  subst hx
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide] at hm'
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_fp y, ImgWord.write_self _ _ _,
    hL.write_below (by rw [B256.length_toBytes]; omega), run'⟩

theorem kl_calldatacopy {x y z w u : B256} {m : Nat}
    (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hF : ImgWord img 0x40 w) (hL : ImgWord img m u) (h60 : 0x60 ≤ lo)
    (hx : lo ≤ x.toNat) (hxm : m + 32 ≤ x.toNat)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ KeepX lo img0 img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' m u ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_calldatacopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx, hF.write_other (by omega),
    hL.write_other hxm, run'⟩

/-- A store between `lo` and the kept range `[a, b)`, below the word fact `hL`. -/
theorem kb_mstore {x y w u : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkx : KeepX lo img0 img) (hkb : Keep a b img0 img) (hF : ImgWord img 0x40 w)
    (hL : ImgWord img m u) (h60 : 0x60 ≤ lo) (hx : lo ≤ x.toNat) (hxa : x.toNat + 32 ≤ a)
    (hxm : x.toNat + 32 ≤ m)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      KeepX lo img0 img' ∧ Keep a b img0 img' ∧ ImgWord img' 0x40 w ∧ ImgWord img' m u ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkx.write_above h60 hx,
    hkb.write (.inr (by rw [B256.length_toBytes]; omega)), hF.write_other (by omega),
    hL.write_below (by rw [B256.length_toBytes]; omega), run'⟩

end KL2

set_option hygiene false in
/-- Address side conditions with 32-bit masks. -/
macro "ftac" : tactic => `(tactic| first
  | addr_tac
  | ((try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, B256.toNat_sub, Jaune.Nat.lo,
        litToNat, SlhCount.mask32_toNat, SlhCount.mask32_right, Nat.mod_eq_of_lt])
     omega))

set_option hygiene false in
/-- One step of `_fors`'s walk: the free pointer, the stack steps, and stores above `lo` and above
the roots buffer's length word `hL`. -/
macro "flstep" : tactic => `(tactic| first
  | (have h' := kf_mload40 run hs hr hm hF (by with_reducible rfl)
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := kl_mstore_fp run hs hr hm hkx hL (by omega) (by with_reducible rfl)
     clear run hs hr hm hkx hF hL; obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hL, run⟩ := h'; xfin)
  | ystep0
  | (have h' := kl_mstore run hs hr hm hkx hF hL h60 (by ftac) (by ftac)
     clear run hs hr hm hkx hF hL; obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hL, run⟩ := h'; xfin)
  | (have h' := kl_calldatacopy run hs hr hm hkx hF hL h60 (by ftac) (by ftac)
     clear run hs hr hm hkx hF hL; obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hL, run⟩ := h'; xfin))

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic in
elab "flrun" : tactic => do k2loop none (← `(tactic| flstep))

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic in
elab "flto " c:ident : tactic => do
  k2loop (some (← realizeGlobalConstNoOverloadWithInfo c)) (← `(tactic| flstep))

set_option hygiene false in
macro "kbstore" : tactic => `(tactic|
  (have h' := kb_mstore run hs hr hm hkx hkb hF hL h60 (by ftac) (by ftac) (by ftac)
   clear run hs hr hm hkx hkb hF hL
   obtain ⟨d, img, hs, hc, hr, hm, hkx, hkb, hF, hL, run⟩ := h'; xfin))

theorem t408_gas_value : 662 + 3 * ceilDiv (408 + 22) 32 + 3 * ceilDiv 408 32 +
    hashGas (408 + 22) (Bytes.toB256 [1]) = 133902 := by
  show 662 + 3 * ceilDiv 430 32 + 3 * ceilDiv 408 32 + hashGas 430 (Bytes.toB256 [1]) = 133902
  rw [(hashGas_padded (by decide)).2.2.2.1]
  decide

theorem t_058a_c72_eq : t_058a_c72 = t_058a_c25 := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_fors` after its loop (0x0647): the FORS public key's address words, `_t` over the 17 roots
(408 bytes), and the free pointer put back. -/
theorem fexit_gas {d : Devm} {i m g z base md hsh sl so r fpT len pst : B256} {img0 img : Bytes}
    {S : List B256} {o : Outcome}
    (hs : d.stack = i :: m :: g :: g :: z :: base :: md :: hsh :: sl :: so :: r :: S)
    (hr : Ready d) (hm : MemOk d.memory img) (hkx : KeepX g.toNat img0 img)
    (hF : ImgWord img 0x40 fpT) (hfpT : fpT.toNat = g.toNat + 0x1c0)
    (hL : ImgWord img g.toNat len) (hlen : len.toNat = 408) (hb : 0x60 ≤ base.toNat)
    (hbg : base.toNat + 0xc0 ≤ g.toNat) (hroom : g.toNat + 0x4000 ≤ memCap)
    (run : RunX prog sevm d t_0647_c25 o) (hST : ImgWord img0 (hsh.toNat + 0x20) pst) (hstp : pst.toNat + 64 ≤ memCap)
    (hh40 : 0x40 ≤ hsh.toNat) (hhb : hsh.toNat + 0x40 ≤ base.toNat)
    (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX (base.toNat + 0x40) img0 img' ∧
        Keep (base.toNat + 0xc0) g.toNat img0 img' ∧ ImgWord img' 0x40 g) ∧
      adj d = adj D + 134044 := by
  have hg : adj d = adj d + 0 := rfl
  have hkb : Keep (base.toNat + 0xc0) g.toNat img0 img := hkx.2.mono (by omega) (Nat.le_refl _)
  replace hkx := hkx.mono (lo' := base.toNat + 0x40) (by omega)
  have h60 : 0x60 ≤ base.toNat + 0x40 := by omega
  repeat ystep0
  kbstore
  repeat ystep0
  kbstore
  repeat ystep0
  kbstore
  repeat ystep0
  strw (hkx.2.imgWord hST (by omega) (by omega))
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
      Fr fpT.toNat img D.memory ∧ adj d₁ = adj D + 133902)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hFD, hgD⟩ :=
        t_frame hs hr hm hF hL (by omega) (by omega) (by rw [hlen]; omega) run
      rw [hlen, t408_gas_value] at hgD
      exact ⟨D, ho, w, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  replace hkx := hkx.frame hk' (by omega) (by omega)
  replace hkb := hkb.trans (hk'.mono (Nat.zero_le _) (by omega))
  clear hk'
  repeat ystep0
  have h' := k2_mstore_fp run hs hr hm hkx hkb (by omega) (by with_reducible rfl)
  clear run hs hr hm hkx hkb
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hkb, hF', run⟩ := h'; xfin
  repeat ystep0
  fret
  exact ⟨D, _, rfl, hD, hr, ⟨_, hm, hkx, hkb, hF'⟩, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `_fors`'s loop at 0x058a: tree index `i` on top, `k` groups of three trees to go (`i + 3k =
18`), each a `_forsTriple` and at most 808 around it storing its roots; then `fexit_gas`. -/
theorem floop_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) : ∀ (k : Nat) {d : Devm}
    {i m g z base md hsh sl so r fpT len pst : B256} {img0 img : Bytes} {S : List B256}
    {o : Outcome},
    i.toNat + 3 * k = 18 →
    d.stack = i :: m :: g :: g :: z :: base :: md :: hsh :: sl :: so :: r :: S →
    Ready d → MemOk d.memory img → KeepX g.toNat img0 img → ImgWord img 0x40 fpT →
    fpT.toNat = g.toNat + 0x1c0 → ImgWord img g.toNat len → len.toNat = 408 →
    0x60 ≤ base.toNat → base.toNat + 0xc0 ≤ g.toNat → g.toNat + 0x4000 ≤ memCap →
    hsh.toNat + 0x40 ≤ memCap → ImgWord img0 (hsh.toNat + 0x20) pst → pst.toNat + 64 ≤ memCap →
    0x40 ≤ hsh.toNat → hsh.toNat + 0x40 ≤ base.toNat →
    RunX prog sevm d t_058a_c25 o →
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ KeepX (base.toNat + 0x40) img0 img' ∧
        Keep (base.toNat + 0xc0) g.toNat img0 img' ∧ ImgWord img' 0x40 g) ∧
      adj d ≤ adj D + (783857 * k + 134076) := by
  intro k
  induction k with
  | zero =>
    intro d i m g z base md hsh sl so r fpT len pst img0 img S o hk hs hr hm hkx hF hfpT hL hlen hb
      hbg hroom hhsh hST hstp hh40 hhb run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [17]).toNat = 17 by decide] at this
      omega
    · obtain ⟨D, w, ho, hD, hrD, hK, hgD⟩ :=
        fexit_gas hs hr hm hkx hF hfpT hL hlen hb hbg hroom run hST hstp hh40 hhb
      exact ⟨D, w, ho, hD, hrD, hK, le_of_eq_le hg (Nat.le_of_eq hgD) (by norm_num)⟩
  | succ k ih =>
    intro d i m g z base md hsh sl so r fpT len pst img0 img S o hk hs hr hm hkx hF hfpT hL hlen hb
      hbg hroom hhsh hST hstp hh40 hhb run
    have hi : i.toNat ≤ 15 := by omega
    have h60 : 0x60 ≤ g.toNat := by omega
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · flrun
      have h' := yn_callS (P := fun d₁ D => ∃ w1 w2 w3, D.stack = w1 :: w2 :: w3 :: _ ∧ Ready D ∧
          Fr fpT.toNat img D.memory ∧ adj d₁ ≤ adj D + 783049)
        rfl run hs hr hm
        (fun hs hr hm run => by
          obtain ⟨D, w1, w2, w3, ho, hD, hrD, hFD, hgD⟩ :=
            triple_gas hpre hfork hs hr hm hF (by omega) (by omega) run
              (hkx.2.imgWord hST (by omega) (by omega)) hstp hh40 (by omega)
          exact ⟨D, ho, w1, w2, w3, hD, hrD, hFD, hgD⟩)
      clear run hs hr hm
      obtain ⟨d₁, d, h8, ⟨_, _, _, hs, hr, ⟨img, hm, hk'⟩, hc⟩, run⟩ := h'
      have hg' := le_call hg h8 hc
      clear hg h8 hc
      replace hkx := hkx.frame hk' (by omega) (by omega)
      replace hF := hk'.imgWord hF (Nat.zero_le _) (by omega)
      replace hL := hk'.imgWord hL (Nat.zero_le _) (by omega)
      clear hk'
      have hg : adj d = adj d + 0 := rfl
      flrun
      fbranchTo
      · flto t_058a_c25
        obtain ⟨D, w, ho, hD, hrD, hK, hgD⟩ :=
          ih (by ftac) hs hr hm hkx hF hfpT hL hlen hb hbg hroom hhsh hST hstp hh40
            hhb run
        exact ⟨D, w, ho, hD, hrD, hK, le_chain hg' hg hgD (by omega)⟩
      · flto t_058a_c25
        obtain ⟨D, w, ho, hD, hrD, hK, hgD⟩ :=
          ih (by ftac) hs hr hm hkx hF hfpT hL hlen hb hbg hroom hhsh hST hstp hh40
            hhb run
        exact ⟨D, w, ho, hD, hrD, hK, le_chain hg' hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [17]).toNat = 17 by decide] at this
      have := Nat.mod_le i.toNat (2 ^ 32)
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`_fors` (0x0552)**: the FORS public key from the message digest's 30 index bytes, six
`_forsTriple` groups of 17 trees, and `_t` over the 17 roots.  From a ready frame with the
address words at `base`, at least 0x60 and 0xc0 below the free pointer `fp`, every returning run
lowers `adj` by at most `forsMax` = 4,843,378 and leaves every byte below `base + 0x40`, and from
`base + 0xc0` up to `fp`, as it was. -/
theorem fors_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {base md hsh sl so r fp pst : B256}
    {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = base :: md :: hsh :: sl :: so :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (hb : 0x60 ≤ base.toNat)
    (hbf : base.toNat + 0xc0 ≤ fp.toNat) (hroom : fp.toNat + 0x4000 ≤ memCap)
    (run : RunX prog sevm d t_0552_c72 o) (hST : ImgWord img (hsh.toNat + 0x20) pst) (hstp : pst.toNat + 64 ≤ memCap)
    (hh40 : 0x40 ≤ hsh.toNat) (hhb : hsh.toNat + 0x40 ≤ base.toNat)
    (hhsh : hsh.toNat + 0x40 ≤ memCap := by ztac)
    (hmd : md.toNat + 0x80 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧
      (∃ img', MemOk D.memory img' ∧ Keep 0 (base.toNat + 0x40) img img' ∧
        Keep (base.toNat + 0xc0) fp.toNat img img') ∧
      adj d ≤ adj D + 4843378 := by
  have hg : adj d = adj d + 0 := rfl
  have hkx : KeepX fp.toNat img img := KeepX.refl _ _
  have hF := hfpw
  have h60 : 0x60 ≤ fp.toNat := by omega
  flrun
  have h' := kf_mstore_self run hs hr hm hkx hF h60 (by ftac)
  clear run hs hr hm hkx hF
  obtain ⟨d, img, hs, hc, hr, hm, hkx, hF, hL, run⟩ := h'; xfin
  flrun
  have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
      MemOk D.memory img ∧ adj d₁ = adj D + 5994)
    rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w, ho, hD, hrD, hmD, hgD⟩ := int_gas hs hr hm run
      rw [show (Bytes.toB256 [30]).toNat = 30 by decide] at hgD
      exact ⟨D, ho, w, hD, hrD, hmD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w, hs, hr, hm, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  flto t_058a_c72
  rw [t_058a_c72_eq] at run
  obtain ⟨fpT, hF, hfpTe⟩ := hF.gen
  have hfpT : fpT.toNat = fp.toNat + 0x1c0 := by subst hfpTe; ftac
  obtain ⟨D, w, ho, hD, hrD, ⟨img'', hm', hK, hKb, hF'⟩, hgD⟩ :=
    floop_gas hpre hfork 6 (by decide) hs hr hm hkx hF hfpT hL (by decide) hb hbf hroom hhsh hST hstp hh40 hhb run
  exact ⟨D, w, ho, hD, hrD, ⟨img'', hm', hK.close hfpw hF', hKb⟩,
    le_of_eq_le hg hgD (by rw [show ceilDiv (Bytes.toB256 [1, 152]).toNat 32 = 13 by decide])⟩

end Blanc.Lift.BrainChain.SlhGas
