import Blanc.Lift.BrainChain.SlhGas.Msg

/-!
# `_layers`: the hypertree's gas under the step cap

`_layers` (0x0682) runs the seven hypertree layers.  Each pass of its loop computes the layer's
`lengths` word, lets `_admit` add the layer's steps to the running total (ending the call with
`RETURN false` once the total passes 3,300), lays a fresh block of six address words at the free
pointer, and calls `_xmss`.  The free pointer grows by 0xc0 a layer and is not put back.

`_xmss`'s cost is exact (`xmss_frame`): a constant, the 51 chains and 11 for each set index bit.
A chain from start `s` costs at most `424 + 325 × (15 - s)`, so a layer costs at most a constant
plus 325 for each step it walks; the steps add up to the running total, which `_admit` keeps at
or below 3,300.  `layers_gas`: every run of `_layers`, whether it returns or ends at the cap,
lowers `adj` by at most `7 × layerMax + 325 × 3,300`.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount
  Blanc.Lift.BrainChain.SlhCap

variable {sevm : Sevm}

set_option maxHeartbeats 2000000

/-! ## `RETURN`, and calls that may halt -/

/-- `RETURN` charges only the expansion over the bytes it returns, which it adds to the memory
size: `adj` is unchanged. -/
theorem cost_return {d d' : Devm} {x y : B256} {S : List B256}
    (h : Linst.Run sevm d .return_ (.ok d')) (hs : d.stack = x :: y :: S) : adj d = adj d' := by
  simp only [Linst.Run, Linst.run, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at h
  split at h
  · cases h
  · rename_i d5 h7
    cases h
    have hg := Devm.gasLeft_of_chargeGas h7
    have hm : (d.withStack S).memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
    apply adj_mem (e := memExtsSize d.memory.size [(x.toNat, y.toNat)]) (c := 0)
    · rw [← withStack_gasLeft d S, hg]
      change d5.gasLeft + _ = d5.gasLeft + _
      simp only [Devm.extCost, withStack_memory]
      omega
    · exact memExtsSize_ge _ _
    · show calculateMemoryGasCost (memExtSize d5.memory.size x.toNat y.toNat) = _
      rw [← hm, withStack_memory]
      rfl

/-- `RETURN` leaves the memory extended over the bytes it returns. -/
theorem size_return {d d' : Devm} {x y : B256} {S : List B256}
    (h : Linst.Run sevm d .return_ (.ok d')) (hs : d.stack = x :: y :: S) :
    d'.memory.size = memExtSize d.memory.size x.toNat y.toNat := by
  simp only [Linst.Run, Linst.run, Devm.popToNat_cons hs, Devm.withStack_popToNat, bind,
    Except.bind] at h
  split at h
  · cases h
  · rename_i d5 h7
    cases h
    have hm : (d.withStack S).memory = d5.memory := (Devm.burn_of_chargeGas h7).memory
    show memExtSize d5.memory.size x.toNat y.toNat = _
    rw [← hm, withStack_memory]

section Calls

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}

theorem yn_return {x y : B256} (run : RunX fs sevm d (.last .return_) o)
    (hs : d.stack = x :: y :: S) : ∃ D, o = .halted D ∧ adj d = adj D := by
  cases run with
  | last h => exact ⟨_, rfl, cost_return h hs⟩

/-- `RETURN` from memory within the bound, over a window within it, halts within the bound. -/
theorem yn_returnM {x y : B256} (run : RunX fs sevm d (.last .return_) o)
    (hs : d.stack = x :: y :: S) (hm : MemOk d.memory img)
    (hz : x.toNat + y.toNat ≤ memCap := by ztac) :
    ∃ D, o = .halted D ∧ adj d = adj D ∧ D.memory.size ≤ memCap := by
  cases run with
  | last h => exact ⟨_, rfl, cost_return h hs, (size_return h hs).symm ▸ memExtSize_cap hm.2.2 hz⟩

/-- A call whose callee either returns, meeting `P`, or halts the frame, meeting `Q`. -/
theorem yn_callH {t : B256} {k : Nat} {g : SFunc} {P Q : Devm → Devm → Prop}
    (hk : fs[k]? = some g) (run : RunX fs sevm d (.callNext k f) o) (hs : d.stack = t :: S)
    (hr : Ready d) (hm : MemOk d.memory img)
    (spec : ∀ {d₁ : Devm} {o' : Outcome}, d₁.stack = S → Ready d₁ → MemOk d₁.memory img →
      RunX fs sevm d₁ g o' → (∃ D, o' = .returned D ∧ P d₁ D) ∨ (∃ D, o' = .halted D ∧ Q d₁ D)) :
    (∃ d₁ D, adj d = adj d₁ + 8 ∧ P d₁ D ∧ RunX fs sevm D f o) ∨
      (∃ d₁ D, adj d = adj d₁ + 8 ∧ o = .halted D ∧ Q d₁ D) := by
  cases run with
  | callHalt _ hk' pop r =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    rcases spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (ready_popBurnBy pop hr) (em ▸ hm) r with ⟨D', hD, -⟩ | ⟨D', hD, hQ⟩
    · cases hD
    · injection hD with hD
      subst hD
      exact .inr ⟨_, _, adj_popBurnBy pop, rfl, hQ⟩
  | callRet _ hk' pop r k =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    rcases spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (ready_popBurnBy pop hr) (em ▸ hm) r with ⟨D', hD, hP⟩ | ⟨D', hD, -⟩
    · injection hD with hD
      subst hD
      exact .inl ⟨_, _, adj_popBurnBy pop, hP, k⟩
    · cases hD

variable {img0 : Bytes}

/-- A store at or above `b` and above the word at `m₁`, and the word it lays. -/
theorem l1_mstore {x y w₁ : B256} {m₁ b : Nat}
    (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hw₁ : ImgWord img m₁ w₁) (k1 : Keep 0 0x40 img0 img) (k2 : Keep 0x60 b img0 img)
    (hd₁ : m₁ + 32 ≤ x.toNat) (h40 : 0x40 ≤ x.toNat) (hb : b ≤ x.toNat)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' m₁ w₁ ∧ ImgWord img' x.toNat y ∧ Keep 0 0x40 img0 img' ∧
      Keep 0x60 b img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', ImgWord.write_other hw₁ hd₁, ImgWord.write_self _ _ _,
    k1.write (.inl h40), k2.write (.inl hb), run'⟩

end Calls

theorem ImgWord.addr {img : Bytes} {o o' : Nat} {w : B256} (h : ImgWord img o w) (e : o = o') :
    ImgWord img o' w := e ▸ h

set_option hygiene false in
/-- An address-word store of `_layers`, keeping the free pointer word `hF` and the frame. -/
macro "lstore" : tactic => `(tactic| (
  have h' := l1_mstore run hs hr hm hF k1 k2 (by xtac) (by xtac) (by xtac)
  clear run hs hr hm hF k1 k2
  obtain ⟨d, img, hs, hc, hr, hm, hF, -, k1, k2, run⟩ := h'; xfin))

set_option hygiene false in
/-- The same, also keeping the index word `hI`. -/
macro "lstore2" : tactic => `(tactic| (
  have h' := hs_mstore run hs hr hm hF hI k1 k2 (by xtac) (by xtac) (by xtac) (by xtac)
  clear run hs hr hm hF hI k1 k2
  obtain ⟨d, img, hs, hc, hr, hm, hF, hI, k1, k2, run⟩ := h'; xfin))

/-! ## `_admit` -/

set_option maxRecDepth 100000 in
/-- `_admit(total, lengths)` at 0x1d34: it returns the new total `capWord L T` for exactly 126
when that is at most 3,300, and otherwise ends the call with `RETURN false` for 119. -/
theorem admit_gas {d : Devm} {L T R : B256} {S : List B256} {o : Outcome} {img : Bytes}
    (hs : d.stack = L :: T :: R :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (run : RunX prog sevm d t_1d34_c90 o) :
    (∃ D, o = .returned D ∧ (capWord L T).toNat ≤ 3300 ∧ D.stack = capWord L T :: S ∧ Ready D ∧
      MemOk D.memory img ∧ adj d = adj D + 126) ∨
    (∃ D, o = .halted D ∧ 3300 < (capWord L T).toNat ∧ adj d = adj D + 119 ∧
      D.memory.size ≤ memCap) := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  fbranchTo
  · have hgt := SlhCount.gt_of_iszero_gt hw
    rw [show (Bytes.toB256 [12, 228]).toNat = 3300 by decide] at hgt
    repeat ystep0
    have h' := ys_mstore run hs hr hm
    clear run hs hr hm
    obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
    repeat ystep0
    obtain ⟨D, rfl, hD, hsz⟩ := yn_returnM run hs hm
    exact .inr ⟨D, rfl, hgt, by omega, hsz⟩
  · have hle := SlhCount.le_of_iszero_gt hw
    rw [show (Bytes.toB256 [12, 228]).toNat = 3300 by decide] at hle
    repeat ystep0
    fret
    exact .inl ⟨D, rfl, hle, hD, hr, hm, hg⟩

/-! ## A layer's bound -/

theorem chainGas_le (s : Nat) : chainGas s ≤ 424 + 325 * (15 - s) := by
  unfold chainGas
  split <;> omega

theorem sum_chainGas_le (g : Nat → Nat) : ∀ l : List Nat,
    (l.map fun c => chainGas (g c)).sum ≤ 424 * l.length + 325 * (l.map fun c => 15 - g c).sum
  | [] => by simp
  | c :: l => by
    have h1 := chainGas_le (g c)
    have h2 := sum_chainGas_le g l
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The 51 chains of a layer cost at most 424 each plus 325 for each step walked. -/
theorem chains_le (L : B256) :
    ((List.range 51).map fun c => chainGas (startNibble L c)).sum ≤ 21624 + 325 * walkSteps L := by
  have h := sum_chainGas_le (startNibble L) (List.range 51)
  rw [List.length_range] at h
  unfold walkSteps
  omega

/-- The adjusted gas a layer may take besides 325 per step: 832 for the loop's own work,
`_admit`, the address words and the checked offset, 687,009 for `_xmss`'s constant, 424 for each
of the 51 chains and 99 for the index bits (`layerMax_eq`). -/
def layerMax : Nat := 709564

theorem layerMax_eq : layerMax = 832 + 687009 + 51 * 424 + 11 * 9 := rfl

theorem and255_toNat {layer : B256} (h : layer.toNat < 256) :
    (Bytes.toB256 [255] &&& layer).toNat = layer.toNat := by
  rw [B256.toNat_and, show (Bytes.toB256 [255]).toNat = 2 ^ 8 - 1 by decide, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- The loop at 0x0686: layer `layer` with `k` layers to go, running total `T ≤ 3300`, the free
pointer `fp` at 0x40.  Every run, ending at the cap or returning, lowers `adj` by at most
`layerMax` a layer plus 325 for each step the total can still take, plus the exit; a returning
run has moved the free pointer by 0xc0 a layer and kept every byte below 0x40 and from 0x60 to
`lo ≤ fp`. -/
theorem layers_loop_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) : ∀ (k : Nat) {d : Devm}
    {layer T x lf tr root hsh sl so r fp pst : B256} {img0 img : Bytes} {S : List B256}
    {o : Outcome} {lo : Nat},
    layer.toNat + k = 7 → T.toNat ≤ 3300 →
    d.stack = layer :: T :: x :: lf :: tr :: root :: hsh :: sl :: so :: r :: S →
    Ready d → MemOk d.memory img → ImgWord img 0x40 fp →
    Keep 0 0x40 img0 img → Keep 0x60 lo img0 img → lo ≤ fp.toNat → 0x60 ≤ fp.toNat →
    fp.toNat + 0xc0 * k + 0x3200 ≤ memCap → hsh.toNat + 0x40 ≤ memCap →
    ImgWord img0 (hsh.toNat + 0x20) pst → pst.toNat + 64 ≤ memCap → 0x40 ≤ hsh.toNat →
    hsh.toNat + 0x40 ≤ lo →
    RunX prog sevm d t_0686_c92 o →
    ∃ D, adj d ≤ adj D + (layerMax * k + 325 * (3300 - T.toNat) + 66) ∧
      ((o = .halted D ∧ D.memory.size ≤ memCap) ∨ ∃ w fp', o = .returned D ∧ D.stack = w :: S ∧
        Ready D ∧
        fp'.toNat = fp.toNat + 0xc0 * k ∧
        ∃ img', MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧ Keep 0 0x40 img0 img' ∧
          Keep 0x60 lo img0 img') := by
  intro k
  induction k with
  | zero =>
    intro d layer T x lf tr root hsh sl so r fp pst img0 img S o lo hk hT hs hr hm hF k1 k2 hlo h60
      hroom hhsh hST hstp hh40 hhl run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have := lt_of_iszero_lt hw
      rw [and255_toNat (by omega), show (Bytes.toB256 [7]).toNat = 7 by decide] at this
      omega
    · repeat ystep0
      fret
      refine ⟨D, ?_, .inr ⟨_, fp, rfl, hD, hr, by omega, img, hm, hF, k1, k2⟩⟩
      unfold layerMax
      omega
  | succ k ih =>
    intro d layer T x lf tr root hsh sl so r fp pst img0 img S o lo hk hT hs hr hm hF k1 k2 hlo h60
      hroom hhsh hST hstp hh40 hhl run
    have hg : adj d = adj d + 0 := rfl
    repeat ystep0
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [and255_toNat (by omega), show (Bytes.toB256 [7]).toNat = 7 by decide] at hlt
      repeat ystep0
      fjump
      replace hs : d.stack = lengthsW root :: Bytes.toB256 [] :: layer :: T :: x :: lf :: tr ::
          root :: hsh :: sl :: so :: r :: S := hs
      repeat ystep0
      -- the cap
      have h' := yn_callH (P := fun d₁ D => (capWord (lengthsW root) T).toNat ≤ 3300 ∧
          D.stack = capWord (lengthsW root) T :: _ ∧ Ready D ∧ MemOk D.memory img ∧
          adj d₁ = adj D + 126)
        (Q := fun d₁ D => adj d₁ = adj D + 119 ∧ D.memory.size ≤ memCap)
        rfl run hs hr hm
        (fun hs hr hm run => by
          rcases admit_gas hs hr hm run with ⟨D, ho, h1, h2, h3, h4, h5⟩ | ⟨D, ho, -, h5, h6⟩
          · exact .inl ⟨D, ho, h1, h2, h3, h4, h5⟩
          · exact .inr ⟨D, ho, h5, h6⟩)
      clear run hs hr hm
      rcases h' with ⟨d₁, d, h8, ⟨hcap, hs, hr, hm, hc⟩, run⟩ | ⟨d₁, D, h8, rfl, hc, hsz⟩
      swap
      · refine ⟨D, ?_, .inl ⟨rfl, hsz⟩⟩
        unfold layerMax
        omega
      replace hg := acc_call hg h8 hc
      clear h8 hc
      -- the address words at fp, and the free pointer past them
      repeat ystep0
      rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hF] at hs
      obtain ⟨fpN, hq⟩ : ∃ v : B256, Bytes.toB256 [192] + fp = v := ⟨_, rfl⟩
      rw [hq] at hs
      have hfpN : fpN.toNat = fp.toNat + 0xc0 := by
        rw [← hq, toNat_add_small (by rw [show (Bytes.toB256 [192]).toNat = 0xc0 by decide]; omega),
          show (Bytes.toB256 [192]).toNat = 0xc0 by decide]
        omega
      have h' := ys_mstore run hs hr hm
      clear run hs hr hm
      obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
      rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide] at hm
      obtain ⟨img, hm, hF, k1, k2⟩ : ∃ img', MemOk d.memory img' ∧ ImgWord img' 0x40 fpN ∧
          Keep 0 0x40 img0 img' ∧ Keep 0x60 lo img0 img' :=
        ⟨_, hm, ImgWord.write_self _ _ _, k1.write (.inl (Nat.le_refl _)),
          k2.write (.inr (by rw [B256.length_toBytes]))⟩
      repeat ystep0
      lstore
      repeat ystep0
      lstore
      repeat ystep0
      lstore
      repeat ystep0
      have h' := l1_mstore run hs hr hm hF k1 k2 (by xtac) (by xtac) (by xtac)
      clear run hs hr hm hF k1 k2
      obtain ⟨d, img, hs, hc, hr, hm, hF, hI, k1, k2, run⟩ := h'; xfin
      replace hI := hI.addr (o' := fp.toNat + 0x60) (by xtac)
      repeat ystep0
      lstore2
      repeat ystep0
      lstore2
      -- the signature offset, checked
      repeat ystep0
      hmul
      repeat ystep0
      hadd
      repeat ystep0
      -- the layer
      have h' := yn_callS (P := fun d₁ D => ∃ w, D.stack = w :: _ ∧ Ready D ∧
          (∃ img', MemOk D.memory img' ∧ Keep 0 (fp.toNat + 0x40) img img' ∧
            Keep (fp.toNat + 0xc0) fpN.toNat img img') ∧
          ∃ i, adj d₁ = adj D + (687009 +
            ((List.range 51).map fun c => chainGas (startNibble (lengthsW root) c)).sum +
            11 * authBits i 9))
        rfl run hs hr hm
        (fun hs hr hm run => by
          obtain ⟨D, w, ho, hD, hrD, hK, hgD⟩ :=
            xmss_frame hpre hfork hs hr hm hF hI (by omega) (by omega) (by omega) run
              (k2.imgWord hST (by omega) (by omega)) hstp hh40 (by omega)
          exact ⟨D, ho, w, hD, hrD, hK, _, hgD⟩)
      clear run hs hr hm
      obtain ⟨d₁, d, h8, ⟨w, hs, hr, ⟨img', hm, hK1, -⟩, i, hc⟩, run⟩ := h'
      replace hg := acc_call hg h8 hc
      clear h8 hc
      replace hF := hK1.imgWord hF (Nat.zero_le _) (by omega)
      replace k1 := k1.trans (hK1.mono (Nat.zero_le _) (by omega))
      replace k2 := k2.trans (hK1.mono (Nat.zero_le _) (by omega))
      clear hK1 hI
      repeat ystep0
      fjump
      have h1 : (Bytes.toB256 [1] + layer).toNat = layer.toNat + 1 := by
        rw [toNat_add_small] <;> rw [lit1] <;> omega
      have hcw := capWord_toNat (lengthsW root) T hT
      obtain ⟨D, hgD, hD⟩ := ih (by rw [h1]; omega) hcap hs hr hm hF k1 k2 (by omega) (by omega)
        (by omega) hhsh hST hstp hh40 hhl run
      refine ⟨D, ?_, ?_⟩
      · have hch := chains_le (lengthsW root)
        have hwk : walkSteps (lengthsW root) = layerSteps (lengthsW root) := by
          rw [lengthsW_eq]
          exact walkSteps_lengthsWord root
        have hab := authBits_le i 9
        unfold layerMax at hgD ⊢
        omega
      · rcases hD with h | ⟨w', fp', ho, hs', hr', hfp', img'', hm', hF', k1', k2'⟩
        · exact .inl h
        · exact .inr ⟨w', fp', ho, hs', hr', by omega, img'', hm', hF', k1', k2'⟩
    · have := ge_of_iszero_lt hw
      rw [and255_toNat (by omega), show (Bytes.toB256 [7]).toNat = 7 by decide] at this
      omega

/-- `_layers`' bound: its entry, seven layers at `layerMax`, 325 for each of the 3,300 steps the
cap allows, and the exit. -/
def layersMax : Nat := 6039521

theorem layersMax_eq : layersMax = 7 + 7 * layerMax + 325 * 3300 + 66 := rfl

set_option maxRecDepth 100000 in
/-- **`_layers` from its entry** (0x0682): with the free pointer `fp` at 0x40, every run, ending
at the step cap with `RETURN false` or returning, lowers `adj` by at most `layersMax`, which is
6,039,521.  A returning run leaves one word, moves the free pointer by 0x540 (seven blocks of
address words) and keeps every byte below 0x40 and from 0x60 up to `fp`. -/
theorem layers_gas (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork) {d : Devm} {a1 a2 a3 a4 a5 a6 r fp pst : B256}
    {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hF : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + 0x3800 ≤ memCap)
    (run : RunX prog sevm d t_0682_c73 o) (hST : ImgWord img (a4.toNat + 0x20) pst)
    (hstp : pst.toNat + 64 ≤ memCap) (hh40 : 0x40 ≤ a4.toNat) (hhl : a4.toNat + 0x40 ≤ fp.toNat)
    (hhsh : a4.toNat + 0x40 ≤ memCap := by ztac) :
    ∃ D, adj d ≤ adj D + layersMax ∧
      ((o = .halted D ∧ D.memory.size ≤ memCap) ∨ ∃ w fp', o = .returned D ∧ D.stack = w :: S ∧
        Ready D ∧
        fp'.toNat = fp.toNat + 0x540 ∧
        ∃ img', MemOk D.memory img' ∧ ImgWord img' 0x40 fp' ∧ Keep 0 0x40 img img' ∧
          Keep 0x60 fp.toNat img img') := by
  have hg : adj d = adj d + 0 := rfl
  ywalk_to t_0686_c73
  obtain ⟨D, hgD, hD⟩ := layers_loop_gas hpre hfork 7 (layer := Bytes.toB256 [])
    (T := Bytes.toB256 []) (by decide) (by decide) hs hr hm hF (Keep.refl _ _ _)
    (Keep.refl _ _ _) (Nat.le_refl _) h60 (by omega) (by ztac) hST hstp hh40 hhl run
  refine ⟨D, ?_, ?_⟩
  · rw [show (Bytes.toB256 []).toNat = 0 by decide] at hgD
    unfold layersMax
    unfold layerMax at hgD
    omega
  · rcases hD with h | ⟨w, fp', ho, hs', hr', hfp', img', hm', hF', k1, k2⟩
    · exact .inl h
    · exact .inr ⟨w, fp', ho, hs', hr', by omega, img', hm', hF', k1, k2⟩

end Blanc.Lift.BrainChain.SlhGas
