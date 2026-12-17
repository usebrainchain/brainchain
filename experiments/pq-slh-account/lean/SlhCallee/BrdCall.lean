import Blanc.Lift.BrainChain.SlhCallee.BrdFn
import Blanc.Lift.BrainChain.Query

/-!
# The board's calls to the token

The board calls the token three times in `post`: `balanceOf` before and after, and
`transferFrom` in between. Each call is priced by the token's budget proved from its bytes, the
access charge (2,600 cold, 100 once the token is warm) and the board's own memory. Across each
call the board keeps what its walk carries: the two codes `brdK` names at their addresses, its warm
keys and its guard's potential, all of which the token's frame leaves (`CalleeKeepK`).
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct
  Blanc.Lift.BrainChain.SlhBrdLift

/-- The codes the board's walk relies on: the token's at `tokenAdr`, the board's own at
`boardAdr`. -/
def brdK : List (Adr × ByteArray) := [(tokenAdr, SlhTokLift.code), (boardAdr, SlhBrdLift.code)]

theorem tok_code_ne : SlhTokLift.code.toList ≠ [] := by decide +kernel

theorem brd_code_ne : SlhBrdLift.code.toList ≠ [] := by decide +kernel

theorem brdK_ne : NonEmptyK brdK := by
  intro q hq
  simp only [brdK, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact tok_code_ne
  · exact brd_code_ne

theorem tok_ne_brd : tokenAdr ≠ boardAdr := by decide +kernel

theorem brd_nd : getDelegatedCodeAddress SlhBrdLift.code = none := by decide +kernel

theorem tokNd : getDelegatedCodeAddress SlhTokLift.code = none := by decide +kernel

/-- The account's world names the two codes, so the board's does. -/
theorem brdK_of {K : List (Adr × ByteArray)} {s : State} (h : CodesAt K s)
    (ht : (tokenAdr, SlhTokLift.code) ∈ K) (hb : (boardAdr, SlhBrdLift.code) ∈ K) :
    CodesAt brdK s := by
  intro q hq
  simp only [brdK, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact h _ ht
  · exact h _ hb

section Ext

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f : SFunc} {o : OutE}
  {img : Bytes} {W : Nat} {I : Devm → Prop}
  (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img) (ho : d.output = [])
include hIs hI hm ho

/-- `EXTCODESIZE` of `V` as in `es_extcodesize`, the invariant needed only where `V` is accessed. -/
theorem es_extcodesize' {V : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hIa : I (temporalAccountAccessBase d V.toAdr))
    (run : RunE fs sevm d (.next (.reg .extcodesize) f) o) (hs : d.stack = V :: S)
    (hS : S.length < 1024) :
    Stopped W 2600 (adj d) o ∨ ∃ d' w, d'.stack = w :: S ∧
      adj d = adj d' + sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧
      (∀ a, a ∈ d.accessedAddresses → a ∈ d'.accessedAddresses) ∧
      SameStor sevm d d' ∧ RunE fs sevm d' f o := by
  have hle := SlhAcct.accessCost_le hfork V.toAdr d.accessedAddresses
  have h0 := codeReadSurcharge_zero hfork
  have hcost : temporalAccountAccessCost d V.toAdr =
      sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses := by
    unfold temporalAccountAccessCost GasSchedule.accessCost
    rw [hfork.rules_coldAccountAccess]
  rcases es_gen (c := sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses)
      (P := fun d' => ∃ w G', d' = St (temporalAccountAccessBase d V.toAdr) (w :: S) d.memory G' ∧
        adj d = adj d' + sevm.benvStat.rules.gas.accessCost V.toAdr d.accessedAddresses)
      ho run (fun _ h => h)
      (fun G hG => by
        have e : d = d.setMach ⟨V :: S, d.memory, G + temporalAccountAccessCost d V.toAdr,
            d.stateGas⟩ := by
          rw [hcost, ← hG]
          exact St.self hs rfl
        rw [e]
        exact ⟨_, temporal_extcodesize_runCompiled hfork rfl hS⟩)
      (fun h => by
        rw [St.self hs rfl] at h
        have hc := cost_extcodesize_St rfl hfork h
        rw [← St.self hs rfl, h0, Nat.add_zero] at hc
        obtain ⟨G', hd⟩ := ri_extcodesize hfork h
        exact ⟨_, G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨w, G', rfl, hc⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, w, rfl, hc, hIs _ _ (sameC_St _ _ _ _) hIa, hm,
      (temporalAccountAccessBase_output _ _).trans ho, fun a ha => ?_, ?_, run'⟩
    · show a ∈ (temporalAccountAccessBase d V.toAdr).accessedAddresses
      unfold temporalAccountAccessBase
      split
      · exact ha
      · exact (addAccessedAddress_accGrow d V.toAdr) a ha
    · refine ⟨fun k => ?_, fun k => ?_⟩
      · show _ = (temporalAccountAccessBase d V.toAdr).getStorVal _ _
        unfold Devm.getStorVal Devm.getAcct
        rw [temporalAccountAccessBase_state]
      · show _ = (temporalAccountAccessBase d V.toAdr).getOrigStorVal _ _ _
        unfold temporalAccountAccessBase
        split <;> rfl

end Ext

theorem tab_self {b : Devm} {A : Adr} (h : A ∈ b.accessedAddresses) :
    temporalAccountAccessBase b A = b := by
  unfold temporalAccountAccessBase
  simp [h]

theorem goal_cont {a x K B B' n : Nat} {R R' : Devm → Prop} {o : OutE} (hg : a ≤ x + K)
    (h : Goal x B' n R' o) (hB : K + B' ≤ B) (hR : ∀ D, R' D → R D) : Goal a B n R o := by
  cases o with
  | done ex =>
    intro hx
    obtain ⟨h1, h2⟩ := h hx
    exact ⟨by omega, h2⟩
  | returned D => exact hR D h

variable {sevm : Sevm} {d : Devm} {o : OutE} {fs : List SFunc} {f : SFunc} {W : Nat} {img : Bytes}

/-- Folds two literal charges into one when the running charge ends in an unknown `K`. Without
the fold the charge nests one level per step, and `omega` slows down by half again each time. -/
theorem acc_fold {a x c n K : Nat} (hg : a ≤ x + (c + (n + K))) : a ≤ x + (c + n + K) := by
  omega

set_option hygiene false in
macro_rules | `(tactic| cfin) => `(tactic| (
  first | replace hg := acc_eq' hg hc | replace hg := acc_le' hg hc
  clear hc
  try simp only [Nat.reduceAdd, Nat.reduceMul, litToNat, ceilDiv_eq, Nat.reduceDiv] at hg
  try (replace hg := acc_fold hg; simp only [Nat.reduceAdd] at hg)))

theorem invC_warmA (A : Adr) : InvC fun d : Devm => A ∈ d.accessedAddresses :=
  fun _ b h ha => by
    show A ∈ b.accessedAddresses
    rw [← h.1.2.1]
    exact ha

theorem invC_rd (R : Bytes) : InvC fun d : Devm => d.returnData = R :=
  fun _ b h ha => by
    show b.returnData = R
    rw [← h.1.2.2.2]
    exact ha

theorem acc_tok {a x y c K : Nat} (hg : a ≤ x + K) (hc : x ≤ y + c) (hac : c ≤ 2600 + n) :
    a ≤ y + (2600 + n + K) := by omega

set_option hygiene false in
/-- `RETURNDATASIZE` under an invariant whose last part names the return data `R`: the word
pushed is `R`'s length. -/
macro "crds" : tactic => `(tactic| (
  have hR := hI.2
  have h' := es_returndatasize hIs hI hm ho run hs (by croom)
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, run⟩
  · cstop
  cfin
  rw [hR] at hs
  clear hR))

set_option hygiene false in
/-- `RETURNDATACOPY` of all of the return data `R`, whose length `hR1` reads off its word. -/
macro "crdc" : tactic => `(tactic| (
  have h' := es_returndatacopy hIs hI hm ho run hs
    (by rw [hI.2]; simp only [litToNat, hR1]; omega) (by (try simp only [hR1]); awtac)
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, run⟩
  · first
    | exact goal_stop hg hx (by simp only [litToNat, hR1, ceilDiv_eq]; omega)
    | exact goal_stopP hg hx (Nat.le_add_right _ _)
        (by simp only [litToNat, hR1, ceilDiv_eq]; omega)
  simp only [litToNat, hR1] at hc
  cfin))

set_option hygiene false in
/-- `REVERT` of the return data `R` just copied out. -/
macro "crevR" : tactic => `(tactic|
  first
  | exact goal_end hg (el_out (.inr rfl) run hs hm ho
      (by (try simp only [hR1]); awtac))
      (by (try simp only [ceilDiv_eq] at *); omega) (by (try simp only [hR1]); omega)
  | exact goal_endP hg (el_out (.inr rfl) run hs hm ho
      (by (try simp only [hR1]); awtac))
      (by (try simp only [ceilDiv_eq] at *); omega) (by (try simp only [hR1]); omega))

set_option hygiene false in
/-- Folds the running charge until it reads `N + K`. -/
macro "cnorm" : tactic => `(tactic|
  repeat (replace hg := acc_fold hg; simp only [Nat.reduceAdd] at hg))

set_option hygiene false in
/-- `ccallp`, then the running charge folded. -/
macro "ccallq " t:term : tactic => `(tactic| (ccallp $t; cnorm))

set_option hygiene false in
/-- Forgets the memory image down to the free pointer at 0x40, the word written there shown equal
to `v` by evaluation. -/
macro "cforgetD " v:term : tactic => `(tactic| (
  have hnew : ∃ img, AMem W d.memory img ∧ ImgWord img 64 $v := ⟨_, hm, by
    unfold ImgWord
    simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self, B256.length_toBytes]
    first | exact hfp | rfl | (congr 1; decide +kernel)⟩
  clear hm hfp
  obtain ⟨img, hm, hfp⟩ := hnew))

set_option hygiene false in
/-- `cforgetD`, keeping the zero word at 0x60 as well. -/
macro "cforgetZ " v:term : tactic => `(tactic| (
  have hnew : ∃ img, AMem W d.memory img ∧ ImgWord img 64 $v ∧ ImgWord img 96 0 := ⟨_, hm, by
    unfold ImgWord
    simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self, B256.length_toBytes]
    all_goals first | exact hfp | rfl | (congr 1; decide +kernel) | (congr 1; congr 1; decide +kernel), by
    unfold ImgWord
    simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, B256.length_toBytes]
    all_goals exact hz6⟩
  clear hm hfp hz6
  obtain ⟨img, hm, hfp, hz6⟩ := hnew))

theorem lt32_of_gt {r : Nat} (h : B256.gtCheck (Bytes.toB256 [0x20]) r.toB256 ≠ 0)
    (hr : r ≤ 100) : r < 32 := by
  have e : (r.toB256).toNat = r := B256.toNat_toB256_of_lt (by omega)
  refine Nat.lt_of_not_le fun h32 => h (B256.gtCheck_eq_zero_of_toNat_le ?_)
  rw [e]
  exact h32

theorem gt_small {r : Nat} {m : B256} (hr : r ≤ 100) (hm : 100 ≤ m.toNat)
    (h : B256.gtCheck r.toB256 m ≠ 0) : False := by
  refine h (B256.gtCheck_eq_zero_of_toNat_le ?_)
  rw [B256.toNat_toB256_of_lt (by omega)]
  omega

theorem ge32_of_slt {x : B256} (h : B256.sltCheck x (Bytes.toB256 [0x20]) = 0) : 32 ≤ x.toNat :=
  le_toNat_of_not_slt (not_slt_of_sltCheck h)

theorem toNat_add_sub_self {a : B256} {r : Nat} (h : a.toNat + r < 2 ^ 256) :
    (a + r.toB256 - a).toNat = r := by
  rw [B256.toNat_sub, B256.toNat_add_toB256_of_lt h]
  unfold Nat.lo
  rw [show 2 ^ 256 + (a.toNat + r) - a.toNat = r + 2 ^ 256 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

set_option hygiene false in
/-- `EXTCODESIZE` of an address the invariant keeps warm (`hwarm`): 100. -/
macro "cextw" : tactic => `(tactic| (
  have hwd := hwarm _ hI
  have h' := es_extcodesize' hIs hI hm ho hfork (by rw [tab_self hwd]; exact hI) run hs (by croom)
  rw [accessCost_warm hwd] at h'
  clear run hs hI hm ho hwd
  rcases h' with hx | ⟨d, w, hs, hc, hI, hm, ho, -, -, run⟩
  · cstop
  cfin))

theorem notMask31 : ~~~Bytes.toB256 [31] = Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 224] := by decide +kernel

theorem and_not31_toNat (x : B256) : (x &&& ~~~Bytes.toB256 [31]).toNat = x.toNat / 32 * 32 := by
  rw [notMask31]
  exact maskE0_toNat x

theorem not31_and_toNat (x : B256) : (~~~Bytes.toB256 [31] &&& x).toNat = x.toNat / 32 * 32 := by
  rw [B256.and_comm]
  exact and_not31_toNat x

theorem toNat_sub_le {a b : B256} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [B256.toNat_sub]
  unfold Nat.lo
  have := B256.toNat_lt a
  rw [show 2 ^ 256 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 256 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem le_of_gt0 {x y : B256} (h : B256.gtCheck x y = 0) : x.toNat ≤ y.toNat := by
  refine Nat.le_of_not_lt fun e => ?_
  have e' : y < x := by rw [B256.lt_iff_toNat_lt_toNat]; exact e
  unfold B256.gtCheck at h
  simp only [e', ↓reduceIte] at h
  exact absurd h (by decide)

/-- The URI's length as the board's decoder bounds it, its offset at 0x80: within the data less
the head, and below `2 ^ 64`. -/
theorem str_len {L : B256} {n Lm : Nat} (h1 : B256.gtCheck L mask64 = 0)
    (h2 : B256.gtCheck (Bytes.toB256 [4] + Bytes.toB256 [128] + L + Bytes.toB256 [32])
      (Nat.toB256 n) = 0)
    (hn : n ≤ 0xa4 + Lm) : L.toNat ≤ Lm ∧ L.toNat ≤ 2 ^ 64 := by
  have a1 := le_of_gt0 h1
  have hm : mask64.toNat = 2 ^ 64 - 1 := by decide +kernel
  rw [hm] at a1
  refine ⟨?_, by omega⟩
  rcases Nat.lt_or_ge n (2 ^ 256) with hn' | hn'
  · have a2 := le_of_gt0 h2
    rw [B256.toNat_toB256_of_lt hn'] at a2
    simp (disch := omega) only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow,
      Nat.mod_eq_of_lt] at a2
    omega
  · have : 2 ^ 64 < 2 ^ 256 - 0xa4 := by decide
    omega

/-- Fewer warm keys. -/
theorem accS_sub {sevm : Sevm} {Kc : List (Adr × ByteArray)} {d : Devm} {ks ks' : List B256}
    (h : AccS sevm Kc ks d) (hsub : ∀ k ∈ ks', k ∈ ks) : AccS sevm Kc ks' d :=
  ⟨h.1, fun k hk => h.2 k (hsub k hk)⟩

/-- The walk's invariant with fewer warm keys and the known values dropped. -/
theorem inv_sub {sevm : Sevm} {Kc : List (Adr × ByteArray)} {d : Devm} {ks ks' : List B256}
    {vs : List (B256 × B256)} {Φ : Devm → Nat} {p : Nat}
    (hI : (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Φ d ≤ p) (hsub : ks' ⊆ ks) :
    (AccS sevm Kc ks' d ∧ ValS sevm [] d) ∧ Φ d ≤ p :=
  ⟨⟨accS_sub hI.1.1 hsub, valS_nil d⟩, hI.2⟩

/-- Closes `ks' ⊆ ks` for literal lists by matching entries syntactically. -/
macro "csubt" : tactic => `(tactic|
  simp only [List.cons_subset, List.nil_subset, List.mem_cons, eq_self_iff_true, true_or, or_true,
    and_true, and_self])

/-- The free pointer after `functionCall` copies `r ≤ 100` bytes of return data. -/
theorem fp_rd {r : Nat} (hr : r ≤ 100) :
    0x2a0 ≤ (Bytes.toB256 [2, 160] + ((Nat.toB256 r + Bytes.toB256 [31] &&& ~~~Bytes.toB256 [31]) +
      Bytes.toB256 [32] + Bytes.toB256 [31] &&& ~~~Bytes.toB256 [31])).toNat ∧
    (Bytes.toB256 [2, 160] + ((Nat.toB256 r + Bytes.toB256 [31] &&& ~~~Bytes.toB256 [31]) +
      Bytes.toB256 [32] + Bytes.toB256 [31] &&& ~~~Bytes.toB256 [31])).toNat ≤ 0x340 := by
  have e : (Nat.toB256 r).toNat = r := B256.toNat_toB256_of_lt (by omega)
  simp (disch := omega) only [B256.toNat_add, and_not31_toNat, litToNat, Jaune.Nat.lo,
    Nat.reducePow, Nat.mod_eq_of_lt, e]
  omega

/-- Names the stack's top word, so that a long literal stays out of the walk's terms. -/
theorem stack_gen {x : B256} {S : List B256} (hs : d.stack = x :: S) :
    ∃ y, y = x ∧ d.stack = y :: S := ⟨x, rfl, hs⟩

theorem toB256_nil : Bytes.toB256 [] = 0 := by decide +kernel

theorem imgWord_keep {img img' : Bytes} {o c : Nat} {w : B256} (hk : Keep 0 c img img')
    (h : ImgWord img o w) (hc : o + 32 ≤ c) : ImgWord img' o w :=
  (Keep.sliceD hk (Nat.zero_le _) hc).trans h

theorem accessCost_warm {A : Adr} {s : AdrSet} (h : A ∈ s) :
    sevm.benvStat.rules.gas.accessCost A s = 100 := by
  unfold GasSchedule.accessCost
  simp [h, gasWarmAccess]

/-- A call keeps the board's codes, warm keys and guard potential. -/
theorem inv_call {A : Adr} {ks : List B256} {d' : Devm} {p : Nat}
    (hI : AccS sevm brdK ks d ∧ Psi sevm d ≤ p) (hck : CodeKeep d d') (hk : CallKept sevm A d d') :
    AccS sevm brdK ks d' ∧ Psi sevm d' ≤ p := by
  refine ⟨⟨codesAt_keep brdK_ne hI.1.1 hck, fun k hk' => hk.keys k (hI.1.2 k hk')⟩, ?_⟩
  have : Psi sevm d' = Psi sevm d := by
    unfold Psi Clean
    rw [hk.stor 0, hk.orig 0]
  rw [this]
  exact hI.2

theorem tok_code_at (h : AccS sevm brdK ks d) : d.getCode tokenAdr = SlhTokLift.code :=
  h.1 (tokenAdr, SlhTokLift.code) (by simp [brdK])

theorem brd_code_at (htgt : sevm.currentTarget = boardAdr) (h : AccS sevm brdK ks d) :
    (d.getCode sevm.currentTarget).toList ≠ [] := by
  have e : d.getCode boardAdr = SlhBrdLift.code := h.1 (boardAdr, SlhBrdLift.code) (by simp [brdK])
  rw [htgt, e]
  exact brd_code_ne

/-- **A `balanceOf` call to the token**: at most the access charge plus 2,546, 32 bytes back, the
walk's invariant kept and the token warm after. -/
theorem bs_bal {g T ii is oi os : B256} {S : List B256} {ks : List B256} {p : Nat}
    (hT : T.toAdr = tokenAdr) (hfork : CoveredFork sevm.benvStat.fork)
    (htgt : sevm.currentTarget = boardAdr) (hI : AccS sevm brdK ks d ∧ Psi sevm d ≤ p)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (run : RunE fs sevm d (.next (.exec .staticcall) f) o)
    (hs : d.stack = g :: T :: ii :: is :: oi :: os :: S) (hS : S.length ≤ 1000)
    (h4 : 4 ≤ is.toNat) (hD : img.sliceD ii.toNat 4 0 = balanceOfSel)
    (hzi : ii.toNat + is.toNat ≤ 32 * W) (hzo : oi.toNat + os.toNat ≤ 32 * W) :
    Stopped W 2600 (adj d) o ∨ (∃ e, o = .done (.error e) ∧ ¬ Ordinary (.error e)) ∨
      ∃ d' w img', d'.stack = w :: S ∧
        adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost tokenAdr d.accessedAddresses + 2546) ∧
        d'.returnData.length ≤ 32 ∧ (AccS sevm brdK ks d' ∧ Psi sevm d' ≤ p) ∧
        tokenAdr ∈ d'.accessedAddresses ∧ AMem W d'.memory img' ∧ d'.output = [] ∧
        Keep 0 oi.toNat img img' ∧ (∀ c, Keep (oi.toNat + os.toNat) c img img') ∧
        RunE fs sevm d' f o := by
  rcases es_staticKeep hT hfork (tok_balGas brdK true) (tok_balOut brdK true)
      (tok_keep brdK true _) hI.1.1 (tok_code_at hI.1) tokNd (htgt ▸ tok_ne_brd)
      (brd_code_at htgt hI.1) hm ho run hs hS (selIs_of h4 hD) hzi hzo with
    hx | hx | ⟨d', w, img', hs', hc, hr, hck, hm', ho', hk1, hk2, hkk, run'⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr ⟨d', w, img', hs', hc, hr, inv_call hI hck hkk, hkk.warmA, hm', ho', hk1,
      hk2, run'⟩)

/-- **A `transferFrom` call to the token**: at most the access charge plus 35,037, 100 bytes back,
the walk's invariant kept and the token warm after. -/
theorem bs_tf {g T ii is oi os : B256} {S : List B256} {ks : List B256} {p : Nat}
    (hT : T.toAdr = tokenAdr) (hfork : CoveredFork sevm.benvStat.fork)
    (hst : sevm.isStatic = false)
    (htgt : sevm.currentTarget = boardAdr) (hI : AccS sevm brdK ks d ∧ Psi sevm d ≤ p)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (run : RunE fs sevm d (.next (.exec .call) f) o)
    (hs : d.stack = g :: T :: Bytes.toB256 [] :: ii :: is :: oi :: os :: S) (hS : S.length ≤ 1000)
    (h4 : 4 ≤ is.toNat) (hD : img.sliceD ii.toNat 4 0 = transferFromSel)
    (hzi : ii.toNat + is.toNat ≤ 32 * W) (hzo : oi.toNat + os.toNat ≤ 32 * W) :
    Stopped W 2600 (adj d) o ∨ (∃ e, o = .done (.error e) ∧ ¬ Ordinary (.error e)) ∨
      ∃ d' w img', d'.stack = w :: S ∧
        adj d ≤ adj d' + (sevm.benvStat.rules.gas.accessCost tokenAdr d.accessedAddresses + 35037) ∧
        d'.returnData.length ≤ 100 ∧ (AccS sevm brdK ks d' ∧ Psi sevm d' ≤ p) ∧
        tokenAdr ∈ d'.accessedAddresses ∧ AMem W d'.memory img' ∧ d'.output = [] ∧
        Keep 0 oi.toNat img img' ∧ (∀ c, Keep (oi.toNat + os.toNat) c img img') ∧
        RunE fs sevm d' f o := by
  rw [toB256_nil] at hs
  rcases es_callKeep hT hfork (tok_tfGas brdK) (tok_tfOut brdK)
      (tok_keep brdK false _) hI.1.1 (tok_code_at hI.1) tokNd hst (htgt ▸ tok_ne_brd)
      (brd_code_at htgt hI.1) hm ho run hs hS (selIs_of h4 hD) hzi hzo with
    hx | hx | ⟨d', w, img', hs', hc, hr, hck, hm', ho', hk1, hk2, hkk, run'⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr ⟨d', w, img', hs', hc, hr, inv_call hI hck hkk, hkk.warmA, hm', ho', hk1,
      hk2, run'⟩)

end Blanc.Lift.BrainChain.SlhCallee
