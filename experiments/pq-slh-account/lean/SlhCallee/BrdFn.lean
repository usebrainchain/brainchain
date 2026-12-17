import Blanc.Lift.BrainChain.SlhCallee.Keep
import Blanc.Lift.BrainChain.SlhCallee.More
import Blanc.Lift.BrainChain.SlhCallee.Bits
import Blanc.Lift.BrainChain.SlhBrdLift.Check
import Blanc.Lift.BrainChain.SlhBrdLift.CheckTries

/-!
# The TaskBoard's internal functions on the post path

Each spec starts at a function's entry with its arguments and return address on the stack and
follows every path the certificate allows to the return or to a revert, a panic or a stop.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct
  Blanc.Lift.BrainChain.SlhBrdLift

/-- The TaskBoard's lifted program. -/
abbrev brdProg : List SFunc := SlhBrdLift.cert.prog

/-- `post(uint128,uint64,bytes32,string)`, `0xff6a51ce`, as a word. -/
def postW : B256 := Bytes.toB256 [0xff, 0x6a, 0x51, 0xce]

set_option hygiene false in
macro_rules | `(tactic| cstop) => `(tactic| exact goal_stop hg hx (by omega))

set_option hygiene false in
/-- A stop under a potential `p` in the running charge `a + p ≤ adj d + K`. -/
macro_rules | `(tactic| cstop) => `(tactic| exact goal_stopP hg hx (Nat.le_add_right _ _) (by omega))

set_option hygiene false in
macro_rules | `(tactic| cstop) => `(tactic| exact goal_stopP hg hx (Nat.le_add_right _ _)
  (by (try simp only [litToNat, Jaune.ceilDiv, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceSub, ↓reduceIte]); omega))

set_option hygiene false in
macro_rules | `(tactic| cout) => `(tactic| first
  | exact goal_end hg (el_out (.inl rfl) run hs hm ho (by awtac)) (by omega)
      (by first | decide +kernel | simp [litToNat] | omega)
  | exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by omega)
      (by first | decide +kernel | simp [litToNat] | omega))

set_option hygiene false in
macro_rules | `(tactic| cout) => `(tactic| first
  | exact goal_endP hg (el_out (.inl rfl) run hs hm ho (by awtac)) (by omega)
      (by first | decide +kernel | simp [litToNat] | omega)
  | exact goal_endP hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by omega)
      (by first | decide +kernel | simp [litToNat] | omega))

set_option hygiene false in
/-- An internal call to a literal entry whose callee meets `spec`, under a running charge that may
carry a potential. -/
macro "ccallp " t:term : tactic => `(tactic| (
  have h' := ec_call hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
    (fun hs hI hm ho run => $t)
  clear run hs hI hm ho
  rcases h' with hx | ⟨ex, rfl, hf⟩ | ⟨d₁, d, hc1, ⟨hs, hc, hI, hm, ho⟩, run⟩
  · cstop
  · first
    | (refine goal_fineP hg ⟨_, rfl, hf⟩ ?_; omega)
    | (refine goal_fine hg ⟨_, rfl, hf⟩ ?_; omega)
  replace hg := acc_call hg hc1 hc
  clear hc1 hc
  try simp only [Nat.reduceAdd] at hg))

set_option hygiene false in
/-- Forgets the memory image down to the free pointer `v` at 0x40, read through the writes. -/
macro "cforget " v:term : tactic => `(tactic| (
  have hnew : ∃ img, AMem W d.memory img ∧ ImgWord img 64 $v := ⟨_, hm, by
    unfold ImgWord
    simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self, B256.length_toBytes]
    try exact hfp⟩
  clear hm
  try clear hfp
  obtain ⟨img, hm, hfp⟩ := hnew))

set_option hygiene false in
/-- Reads the words in `hs` through the writes, down to the free pointer. -/
macro "cread" : tactic => `(tactic| (
  try simp (disch := rtac) only [litToNat, rd_before, rd_afterW, rd_after, rd_self,
    B256.toB256_toBytes, B256.length_toBytes, ImgWord.read hfp] at hs))

set_option hygiene false in
/-- Rebuilds the walk's invariant facts from `hI` and the potential's `hP`. -/
macro "cpack" : tactic => `(tactic| (
  try clear hIs
  try clear hIl
  obtain ⟨hIs, hIl⟩ := inv_pack_of hI hP.sameC hP.sload))

set_option hygiene false in
/-- `SLOAD` of a key among the warm keys of `hI`: 100. -/
macro "csloadw" : tactic => `(tactic| (
  have h' := es_sloadWV hIs hI hm ho hfork hIl (hI.1.1.2 _ (by simp)) run hs (by croom)
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, hwm, run⟩
  · cstop
  cfin))

set_option hygiene false in
/-- After `csload`: the loaded key joins the warm keys and its value the known values. -/
macro "caddk" : tactic => `(tactic| (
  replace hI := inv_addk hI hwm
  clear hwm
  cpack))

set_option hygiene false in
/-- `SSTORE` priced `c0` by `ham` against the potential; `ham` may use `hI0`, the invariant
before the known values drop. -/
macro "csto " c0:term:max ham:term : tactic => `(tactic| (
  have hI0 := hI
  replace hI := inv_dropv hI
  have h' := es_sstoreR (c0 := $c0)
    (by first | exact potFn_psi | exact potFn_pot _ _) hI hm ho hfork hst run hs $ham hg
  clear run hs hI hm ho hIs hIl hP hI0
  rcases h' with hx | ⟨d, p, hs, hg, hI, hP, hm, ho, run⟩
  · exact goal_stopP (q := $c0 + 2301) hg hx (by omega) (by omega)
  try simp only [Nat.reduceAdd] at hg
  cpack))

set_option hygiene false in
/-- Any write at the key just read, between blocks: 20,000. -/
macro "cpw" : tactic => `(tactic| csto 20000 (psi_writeH hI0))

set_option hygiene false in
/-- Any write between blocks: 22,100. -/
macro "cpwc" : tactic => `(tactic| csto 22100 (psi_write _ _ _))

set_option hygiene false in
/-- Closes the bit equations of a field write; `hbit` may hold facts about inputs' bits. -/
macro "cboolh" : tactic => `(tactic| (
  simp only [dec_if]
  split_ifs <;> (try simp (disch := omega) only [hbit]) <;>
    first | omega | (simp; done) | (simp; omega) | (simp (disch := omega) [hbit]; done)))

set_option hygiene false in
/-- A block's first field write at the key just read: `F` the field, 20,000. -/
macro "cfw1 " F:term:max : tactic => `(tactic| csto 20000 (pot_writeFirst (F := $F) hI0
  (by cbits; cboolh)))

set_option hygiene false in
/-- A later field write of the block, at the key just read: 100. -/
macro "cfw " F:term:max : tactic => `(tactic| csto 100 (pot_writeH (F := $F) hI0
  (by cbits; cboolh) (by cbits; cboolh)))

set_option hygiene false in
/-- A later field write of the block whose disjointness is the hypothesis `hd`. -/
macro "cfwd " F:term:max hd:term:max : tactic => `(tactic| csto 100 (pot_writeH (F := $F) hI0
  (by cbits; cboolh) $hd))

set_option hygiene false in
/-- A call to a function that writes a field of the open block: `spec` closes the callee, which
leaves the potential at `Φ'` and the warm keys as they were. -/
macro "ccallw " spec:term : tactic => `(tactic| (
  have h' := ec_call hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
    (fun hs hI hm ho run => $spec hs hI hm ho run)
  clear run hs hI hm ho
  clear hP
  rcases h' with hx | ⟨ex, rfl, hf⟩ | ⟨d₁, d, hc1, ⟨hs, hc, hI, hP, hm, ho⟩, run⟩
  · cstop
  · exact goal_fineQ' hg ⟨_, rfl, hf⟩ (by omega)
  replace hg := acc_callQ hg hc1 hc
  clear hc1 hc
  try simp only [Nat.reduceAdd] at hg
  cpack))
macro "cother" : tactic => `(tactic| csto 22100 (pot_other _ _ _
  (add_ne_add (by decide +kernel) (by decide +kernel) (by decide +kernel))))

set_option hygiene false in
/-- A block closes for free. -/
macro "cclose" : tactic => `(tactic| (
  replace hI := inv_close hI
  clear hP
  have hP := potFn_psi (sevm := sevm)
  cpack))

variable {sevm : Sevm} {d : Devm} {o : OutE} {I : Devm → Prop} {img : Bytes}

/-- The mask `(1 << 64) - 1` as the board computes it. -/
abbrev mask64 : B256 := Bytes.toB256 [1] <<< (Bytes.toB256 [64]).toNat - Bytes.toB256 [1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x2ee6, the calldata string whose head is at `x` (its offset plus 4) in data of size `c`: it
returns the length and the position of the bytes, or reverts with nothing. -/
theorem brd_str {x c t : B256} {X : List B256} {n W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = x :: c :: t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (ho : d.output = []) (run : RunE brdProg sevm d t_2ee6_c122 o) :
    Goal (adj d) (126 + memW W) n (fun D => D.stack = Sevm.dataWord sevm x :: (x + Bytes.toB256 [32]) :: X ∧
      adj d ≤ adj D + 126 ∧ I D ∧ AMem W D.memory img ∧ D.output = [] ∧
      B256.gtCheck (Sevm.dataWord sevm x) mask64 = 0 ∧
      B256.gtCheck (x + Sevm.dataWord sevm x + Bytes.toB256 [32]) c = 0) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalk
      cbranch
      · cwalk
        have h' := ec_ret hIs hI hm ho run hs hj
        clear run hs hI hm ho
        rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
        · cstop
        · exact ⟨hs, by omega, hI, hm, ho, by assumption, hw⟩
      · cwalk
        exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by omega) (by simp [litToNat])
    · cwalk
      exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by omega) (by simp [litToNat])
  · cwalk
    exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by omega) (by simp [litToNat])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x36db, the reentrancy guard's entry: it reverts if slot 0 holds 2, else writes 2 there.  The
write is charged against the guard's potential it leaves. -/
theorem brd_guard {t : B256} {X : List B256} {W : Nat} {J : Devm → Prop}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hst : sevm.isStatic = false) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = t :: X) (hJs : InvC J) (hJ : J d)
    (hJl : ∀ b k, J b → J (afterSload sevm b k)) (hJt : ∀ b k v, J b → J (afterSstore sevm b k v))
    (hm : AMem W d.memory img) (hW : 1 ≤ W) (ho : d.output = [])
    (run : RunE brdProg sevm d t_36db_c107 o) :
    Goal (adj d) (24500 + memW W) 100 (fun D => D.stack = X ∧ adj d + Psi sevm D ≤ adj D + 22135 ∧
      J D ∧ Acc sevm 0 D ∧ AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  have hIs := hJs
  have hI := hJ
  have hIl := hJl
  cwalk
  csload
  have e0 : (Bytes.toB256 [] : B256) = 0 := rfl
  have hA : Acc sevm 0 d := e0 ▸ hwm.1
  clear hwm
  obtain ⟨hIs, hI⟩ : InvC (fun d => J d ∧ Acc sevm 0 d) ∧ (J d ∧ Acc sevm 0 d) :=
    ⟨invC_and hIs (invC_acc _), hI, hA⟩
  clear hA hIl
  cwalk
  cbranch
  · cwalk
    rw [e0] at hs
    have h' := es_sstoreP (Φ := fun _ => 0) (Φ' := Psi sevm) (p := 0) (c0 := 20000) hIs hI hm ho
      hfork hst (fun b k v h => ⟨hJt b k v h.1, acc_sstore k v h.2⟩) run hs (le_refl 0)
      (fun x y h => psi_sameC h) (psi_first _ hI.2) (by omega)
    clear run hs hI hm ho
    rcases h' with hx | ⟨d, hs, hg, hI, hm, ho, run⟩
    · exact goal_stopP (p := 0) (q := 22301) (by omega) hx (by omega) (by omega)
    generalize hp : Psi sevm d = p at hg
    obtain ⟨hIs, hI⟩ : InvC (fun d => (J d ∧ Acc sevm 0 d) ∧ Psi sevm d ≤ p) ∧
        ((J d ∧ Acc sevm 0 d) ∧ Psi sevm d ≤ p) :=
      ⟨invC_and hIs (invC_psi _), hI, hp.le⟩
    clear hp
    have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · exact goal_stopP (p := p) (q := 8) (by omega) hx (by omega) (by omega)
    · exact ⟨hs, by omega, hI.1.1, hI.1.2, hm, ho⟩
  · cwalkm
    cout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x2f35, a 0x120-byte allocation at `x`: it moves the free pointer to `x + 0x120`, or panics. -/
theorem brd_f137 {x t : B256} {X : List B256} {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = x :: t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (hW : 3 ≤ W) (ho : d.output = [])
    (run : RunE brdProg sevm d t_2f35_c137 o) :
    Goal (adj d) (200 + memW W) 100 (fun D => D.stack = X ∧ adj d ≤ adj D + 70 ∧ I D ∧
      AMem W D.memory (Bytes.writeAt img (Bytes.toB256 [64]).toNat (x + Bytes.toB256 [1, 32]).toBytes) ∧
      D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cbranch
  · cwalkm
    have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · cstop
    · exact ⟨hs, by omega, hI, hm, ho⟩
  · cwalkm
    cout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x2fd9, checked addition: it returns `x + y`, or panics. -/
theorem brd_f108 {x y t : B256} {X : List B256} {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = x :: y :: t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (hW : 2 ≤ W) (ho : d.output = [])
    (run : RunE brdProg sevm d t_2fd9_c108 o) :
    Goal (adj d) (200 + memW W) 100 (fun D => D.stack = (x + y) :: X ∧ adj d ≤ adj D + 43 ∧ I D ∧
      AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cbranchTo
  · cwalk
    have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · cstop
    · exact ⟨hs, by omega, hI, hm, ho⟩
  · cwalkm
    cout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x3225, checked subtraction: it returns `x - y`, or panics. -/
theorem brd_f141 {x y t : B256} {X : List B256} {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = x :: y :: t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (hW : 2 ≤ W) (ho : d.output = [])
    (run : RunE brdProg sevm d t_3225_c141 o) :
    Goal (adj d) (200 + memW W) 100 (fun D => D.stack = (x - y) :: X ∧ adj d ≤ adj D + 43 ∧ I D ∧
      AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cbranchTo
  · cwalk
    have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · cstop
    · exact ⟨hs, by omega, hI, hm, ho⟩
  · cwalkm
    cout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x2fb8, the allocation of `y` bytes at `x`: it moves the free pointer to `x` plus `y` rounded up
to a word, or panics. -/
theorem brd_f142 {x y t : B256} {X : List B256} {W : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhBrdLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = x :: y :: t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (hW : 3 ≤ W) (ho : d.output = [])
    (run : RunE brdProg sevm d t_2fb8_c142 o) :
    Goal (adj d) (200 + memW W) 100 (fun D => D.stack = X ∧ adj d ≤ adj D + 88 ∧ I D ∧
      AMem W D.memory (Bytes.writeAt img (Bytes.toB256 [64]).toNat
        (x + (y + Bytes.toB256 [31] &&& ~~~Bytes.toB256 [31])).toBytes) ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  cwalk
  cbranch
  · cwalkm
    have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · cstop
    · exact ⟨hs, by omega, hI, hm, ho⟩
  · cwalkm
    cout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x046f, the write of a 16-bit field at bits `[208, 224)` of the word at key `k`, its value
read from memory at `x` and masked by `m`. It costs 100 against the open block on `k`. -/
theorem brd_f138 {x m k t : B256} {X : List B256} {W p : Nat} {Kc : List (Adr × ByteArray)} {ks : List B256} {M : B256}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hst : sevm.isStatic = false) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hd : Bytes.toB256 [255, 255] <<< 208 &&& M = 0)
    (hxw : x.toNat + 32 ≤ 32 * W)
    (hs : d.stack = x :: m :: k :: t :: X)
    (hI : (AccS sevm Kc (k :: ks) d ∧ ValS sevm [] d) ∧ Pot sevm k M d ≤ p)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (run : RunE brdProg sevm d t_046f_c138 o) :
    Goal (adj d) (3000 + p + memW W) 100 (fun D => D.stack = X ∧
      adj d + Pot sevm k (M ||| Bytes.toB256 [255, 255] <<< 208) D ≤ adj D + (300 + p) ∧
      ((AccS sevm Kc (k :: ks) D ∧ ValS sevm [] D) ∧ Pot sevm k (M ||| Bytes.toB256 [255, 255] <<< 208) D ≤
        Pot sevm k (M ||| Bytes.toB256 [255, 255] <<< 208) D) ∧
      PotFn sevm (Pot sevm k (M ||| Bytes.toB256 [255, 255] <<< 208)) ∧ AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d + p ≤ adj d + p := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  have hP := potFn_pot (sevm := sevm) k M
  have hbit : True := trivial
  cpack
  cwalkBm
  csloadw
  caddk
  cwalkBm
  cfwd (Bytes.toB256 [255, 255] <<< 208) hd
  have h' := ec_ret hIs hI hm ho run hs hj
  clear run hs hm ho
  rcases h' with hx | ⟨D, rfl, hs, hc, hI', hm, ho⟩
  · exact goal_stopP (q := 8) hg hx (by omega) (by omega)
  · refine ⟨hs, ?_, ⟨⟨⟨hI'.1.1.1, ?_⟩, valS_nil _⟩, le_refl _⟩, potFn_pot _ _, hm, ho⟩
    · have := hI'.2
      omega
    · intro j hj
      exact hI'.1.1.2 j (List.mem_cons_of_mem _ hj)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x04c4, the write of a 64-bit field at bits `[128, 192)` of the word at key `k`, its value
read from memory at `x` and masked by `m`. It costs 100 against the open block on `k`. -/
theorem brd_f139 {x m k t : B256} {X : List B256} {W p : Nat} {Kc : List (Adr × ByteArray)} {ks : List B256} {M : B256}
    (hfork : CoveredFork sevm.benvStat.fork) (hcode : sevm.code = SlhBrdLift.code)
    (hst : sevm.isStatic = false) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hd : Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] <<< 128 &&& M = 0)
    (hxw : x.toNat + 32 ≤ 32 * W)
    (hs : d.stack = x :: m :: k :: t :: X)
    (hI : (AccS sevm Kc (k :: ks) d ∧ ValS sevm [] d) ∧ Pot sevm k M d ≤ p)
    (hm : AMem W d.memory img) (ho : d.output = [])
    (run : RunE brdProg sevm d t_04c4_c139 o) :
    Goal (adj d) (3000 + p + memW W) 100 (fun D => D.stack = X ∧
      adj d + Pot sevm k (M ||| Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] <<< 128) D ≤ adj D + (300 + p) ∧
      ((AccS sevm Kc (k :: ks) D ∧ ValS sevm [] D) ∧ Pot sevm k (M ||| Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] <<< 128) D ≤
        Pot sevm k (M ||| Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] <<< 128) D) ∧
      PotFn sevm (Pot sevm k (M ||| Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] <<< 128)) ∧ AMem W D.memory img ∧ D.output = []) o := by
  have hg : adj d + p ≤ adj d + p := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhBrdLift.codeTries hcode (k := k)
  have hP := potFn_pot (sevm := sevm) k M
  have hbit : True := trivial
  cpack
  cwalkBm
  csloadw
  caddk
  cwalkBm
  cfwd (Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] <<< 128) hd
  have h' := ec_ret hIs hI hm ho run hs hj
  clear run hs hm ho
  rcases h' with hx | ⟨D, rfl, hs, hc, hI', hm, ho⟩
  · exact goal_stopP (q := 8) hg hx (by omega) (by omega)
  · refine ⟨hs, ?_, ⟨⟨⟨hI'.1.1.1, ?_⟩, valS_nil _⟩, le_refl _⟩, potFn_pot _ _, hm, ho⟩
    · have := hI'.2
      omega
    · intro j hj
      exact hI'.1.1.2 j (List.mem_cons_of_mem _ hj)

end Blanc.Lift.BrainChain.SlhCallee
