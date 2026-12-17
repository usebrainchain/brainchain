import Blanc.Lift.BrainChain.SlhCallee.Fine
import Blanc.Lift.BrainChain.SlhAcct.RevokeAll
import Blanc.Forward
import Blanc.Lift.WalkSteps
import Blanc.Lift.InvWalkWorld
import Blanc.CodeTrie
import Blanc.BytesWrite
import Blanc.AddressSlotProofs

/-!
# The callee walk

A callee's budget has to hold however its frame ends, so its walk follows `RunE`: at every node
the frame may stop, and every stop has to be paid for.  Each lemma here takes one node, as the
account's walk (`SlhAcct.Kit`) does, and returns either the next state with the step's exact
charge in `adj`, or a stop.  A stop is cheap to bound: it can only be the step running out of gas,
because with the gas the step costs it succeeds (Blanc's liveness lemmas, `Blanc.Forward`) and
steps are deterministic (`Step.Run.unique_of_filled`).  So a stop at a step of charge `c` comes with
`adj d < c + memW W`, and the frame hands back nothing (`backGas` is zero or the frame's own,
`backOut` zero since a stopped frame keeps its empty output).

The walk's goal is `Goal a B n R o`: if the frame ends, it spent at most `B` from the gas `a` it
started with and returned at most `n` bytes; if the internal function the walk is in returns,
the state it returns meets `R`.  The running charge is `hg : a ≤ adj d + K`.

Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

/-- `Same`, and the same created accounts: what every step of a walk but a storage step, a log or a
call keeps. A walk's invariant closed under it may read original storage values. -/
def SameC (a b : Devm) : Prop := Same a b ∧ a.createdAccounts = b.createdAccounts

/-- A walk invariant: closed under `SameC`. -/
def InvC (I : Devm → Prop) : Prop := ∀ a b, SameC a b → I a → I b

theorem invC_of {I : Devm → Prop} (h : Inv I) : InvC I := fun a b hab => h a b hab.1

theorem invC_true : InvC fun _ => True := fun _ _ _ h => h

theorem invC_and {I J : Devm → Prop} (hI : InvC I) (hJ : InvC J) : InvC fun d => I d ∧ J d :=
  fun a b h hab => ⟨hI a b h hab.1, hJ a b h hab.2⟩

theorem sameC_St (b : Devm) (S : List B256) (M : Mem) (G : Nat) : SameC b (St b S M G) :=
  ⟨same_St b S M G, rfl⟩

theorem sameC_burnBy {c : Nat} {a b : Devm} (h : Devm.BurnBy c a b) : SameC a b :=
  ⟨same_burnBy h, h.createdAccounts⟩

theorem sameC_popBurnBy {c : Nat} {ws : List B256} {a b : Devm} (h : Devm.PopBurnBy ws c a b) :
    SameC a b :=
  ⟨same_popBurnBy h, h.createdAccounts⟩

/-- The memory price of `32 * W` bytes: what a walk whose memory stays within `32 * W` bytes pays
for memory at most. -/
abbrev memW (W : Nat) : Nat := calculateMemoryGasCost (32 * W)

theorem phi_le_W {W : Nat} {d : Devm} {img : Bytes} (hm : AMem W d.memory img) : phi d ≤ memW W :=
  calculateMemoryGasCost_mono hm.2.2

/-- The walk's goal: a frame that ends spends at most `B` from `a` and returns at most `n` bytes;
an internal function that returns leaves a state meeting `R`. -/
def Goal (a B n : Nat) (R : Devm → Prop) : OutE → Prop
  | .done ex => Fine a B n ex
  | .returned D => R D

/-- The frame stopped at a step that charges `c`, from a state whose `adj` is `x`. -/
def Stopped (W c x : Nat) (o : OutE) : Prop :=
  x < c + memW W ∧ ∃ e : EvmError × Devm, o = .done (.error e) ∧ e.2.output = []

theorem backOut_error {e : EvmError × Devm} (h : e.2.output = []) : backOut (.error e) = 0 := by
  rcases e with ⟨k, d⟩
  cases k <;> simp only [backOut]
  simp only at h
  simp only [h, List.length_nil]

theorem goal_stop {a x K W c B n : Nat} {R : Devm → Prop} {o : OutE} (hg : a ≤ x + K)
    (h : Stopped W c x o) (hB : K + c + memW W ≤ B) : Goal a B n R o := by
  obtain ⟨hx, e, rfl, he⟩ := h
  intro _
  rw [backOut_error he]
  exact ⟨by omega, Nat.zero_le _⟩

theorem goal_of_le {a a' B B' n : Nat} {R : Devm → Prop} {o : OutE} (ha : a ≤ a' + (B' - B'))
    (hB : B' ≤ B) (h : Goal a' B' n R o) : Goal a B n R o := by
  cases o with
  | done ex =>
    intro ho
    obtain ⟨h1, h2⟩ := h ho
    exact ⟨by omega, h2⟩
  | returned D => exact h

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f g : SFunc} {o : OutE}
  {img : Bytes} {W : Nat} {I : Devm → Prop}

/-! ## A step that may stop -/

theorem re_next {n : Ninst} (run : RunE fs sevm d (.next n f) o) :
    (∃ e, o = .done (.error e) ∧ NodeStop sevm d e (.next n f) ∧ StopOut d e (.next n f)) ∨
      ∃ d', Ninst.Run sevm d n d' ∧ RunE fs sevm d' f o := by
  cases run with
  | next h r => exact .inr ⟨_, h, r⟩
  | stop hs ho => exact .inl ⟨_, rfl, hs, ho⟩

/-- A step that succeeds from `d` does not also fail from `d`. -/
theorem stop_absurd {n : Ninst} {e : EvmError × Devm} {d' : Devm}
    (hs : NodeStop sevm d e (.next n f)) (lv : Ninst.RunCompiled sevm d n d') : False := by
  obtain ⟨xl, hf, pc, hr⟩ := hs
  obtain ⟨xl', hf', hall⟩ := lv
  have := (Step.Run.unique_of_filled hf hf' hr (hall pc)).2
  cases this

/-- **The generic step.**  `hlive`: with `c` gas the step succeeds; `h`: what a successful step
leaves.  Either the frame stopped with less than `c` gas, or the step went through. -/
theorem es_gen {n : Ninst} {c : Nat} {P : Devm → Prop} (ho : d.output = [])
    (run : RunE fs sevm d (.next n f) o)
    (hso : ∀ e, StopOut d e (.next n f) → e.2.output = d.output)
    (hlive : ∀ G, d.gasLeft = G + c → ∃ d', Ninst.RunCompiled sevm d n d')
    (h : ∀ {d'}, Ninst.Run sevm d n d' → P d') :
    (d.gasLeft < c ∧ ∃ e : EvmError × Devm, o = .done (.error e) ∧ e.2.output = []) ∨
      ∃ d', P d' ∧ RunE fs sevm d' f o := by
  rcases re_next run with ⟨e, rfl, hst, hout⟩ | ⟨d', h1, run'⟩
  · left
    refine ⟨?_, e, rfl, (hso e hout).trans ho⟩
    by_contra hlt
    obtain ⟨d', lv⟩ := hlive (d.gasLeft - c) (by omega)
    exact stop_absurd hst lv
  · exact .inr ⟨d', h h1, run'⟩

/-- A step that keeps the memory, the base and the output: stopped, or the next state. -/
theorem es_of {n : Ninst} {S' : List B256} {c : Nat} (hIs : InvC I) (hI : I d)
    (hm : AMem W d.memory img) (ho : d.output = []) (run : RunE fs sevm d (.next n f) o)
    (hso : ∀ e, StopOut d e (.next n f) → e.2.output = d.output)
    (hlive : ∀ G, d.gasLeft = G + c → ∃ d', Ninst.RunCompiled sevm d n d')
    (h : ∀ {d'}, Ninst.Run sevm d n d' → adj d = adj d' + c ∧ ∃ G', d' = St d S' d.memory G') :
    Stopped W c (adj d) o ∨ ∃ d', d'.stack = S' ∧ adj d = adj d' + c ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  rcases es_gen ho run hso hlive h with ⟨hlt, e, he⟩ | ⟨d', ⟨hc, G', rfl⟩, run'⟩
  · have hp := phi_le_W hm
    left
    exact ⟨by unfold adj; omega, e, he⟩
  · exact .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) hI, hm, ho, run'⟩

section Ops

variable (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img) (ho : d.output = [])
include hIs hI hm ho

theorem es_pushn {b : UInt8} {bs : Bytes} {le : (b :: bs).length ≤ 32}
    (run : RunE fs sevm d (.next (.push (b :: bs) le) f) o) (hs : d.stack = S)
    (hS : S.length < 1024) :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = Bytes.toB256 (b :: bs) :: S ∧ adj d = adj d' + 3 ∧
      I d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_pushBytes rfl hG (hs ▸ hS) (fun h => by cases h)⟩)
    fun h => by
      have hc := cost_push h
      simp only [reduceCtorEq, ↓reduceIte] at hc
      rw [St.self hs rfl] at h
      exact ⟨hc, ri_push h⟩

theorem es_push0 {le : ([] : Bytes).length ≤ 32} (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunE fs sevm d (.next (.push [] le) f) o) (hs : d.stack = S) (hS : S.length < 1024) :
    Stopped W 2 (adj d) o ∨ ∃ d', d'.stack = Bytes.toB256 [] :: S ∧ adj d = adj d' + 2 ∧
      I d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_pushBytes rfl hG (hs ▸ hS)
      (fun _ => hfork.rules_push0)⟩)
    fun h => by
      have hc := cost_push h
      simp only [↓reduceIte] at hc
      rw [St.self hs rfl] at h
      exact ⟨hc, ri_push h⟩

theorem es_dup {k : Fin 16} {w : B256} (run : RunE fs sevm d (.next (.reg (.dup k)) f) o)
    (hs : d.stack = S) (hget : S[k.val]? = some w) (hS : S.length < 1024) :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = w :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_dup (hs ▸ hget) hG (hs ▸ hS)⟩)
    fun h => by
      have hc := cost_dup h
      rw [St.self hs rfl] at h
      exact ⟨hc, ri_dup hget h⟩

theorem es_swap {k : Fin 16} {S' : List B256} (run : RunE fs sevm d (.next (.reg (.swap k)) f) o)
    (hs : d.stack = S) (hsw : Jaune.List.swap S k.val = some S') :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = S' ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_swap (hs ▸ hsw) hG⟩)
    fun h => by
      have hc := cost_swap h
      rw [St.self hs rfl] at h
      exact ⟨hc, ri_swap hsw h⟩

theorem es_pop {x : B256} (run : RunE fs sevm d (.next (.reg .pop) f) o)
    (hs : d.stack = x :: S) :
    Stopped W 2 (adj d) o ∨ ∃ d', d'.stack = S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_pop hs hG⟩)
    fun h => by
      have hc := cost_pop h
      rw [St.self hs rfl] at h
      exact ⟨hc, ri_pop h⟩

/-- A binary operation priced 3 whose result is `v`. -/
theorem es_bin3 {r : Rinst} {fn : B256 → B256 → B256} {x y v : B256}
    (run : RunE fs sevm d (.next (.reg r) f) o) (hs : d.stack = x :: y :: S) (hS : S.length < 1024)
    (hne : r ≠ .pc) (hdef : ∀ pc d, Rinst.runCore pc d sevm r = applyBinary fn gVerylow d)
    (hv : fn x y = v) :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = v :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_binary hne (hdef 0 d) hs hv hG hS⟩)
    fun h => by
      have hc : adj d = adj _ + 3 := cost_bin h fun pc r => (hdef pc d).symm.trans r
      refine ⟨hc, ?_⟩
      rw [St.self hs rfl] at h
      rcases of_run_reg h with ⟨pc, run⟩
      simp only [Rinst.run] at run
      rw [hdef] at run
      obtain ⟨G', e⟩ := St.of_diff (v := fn) (Devm.diffBurn_of_applyBinary run)
      exact ⟨G', hv ▸ e⟩

/-- A unary operation priced 3 whose result is `v`. -/
theorem es_un3 {r : Rinst} {fn : B256 → B256} {x v : B256}
    (run : RunE fs sevm d (.next (.reg r) f) o) (hs : d.stack = x :: S) (hS : S.length < 1024)
    (hne : r ≠ .pc) (hdef : ∀ pc d, Rinst.runCore pc d sevm r = applyUnary fn gVerylow d)
    (hv : fn x = v) :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = v :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_unary hne (hdef 0 d) hs hv hG hS⟩)
    fun h => by
      have hc : adj d = adj _ + 3 := cost_un h fun pc r => (hdef pc d).symm.trans r
      refine ⟨hc, ?_⟩
      rw [St.self hs rfl] at h
      rcases of_run_reg h with ⟨pc, run⟩
      simp only [Rinst.run] at run
      rw [hdef] at run
      obtain ⟨G', e⟩ := St.of_diff1 (v := fn) (Devm.diffBurn_of_applyUnary run)
      exact ⟨G', hv ▸ e⟩

/-- An instruction that pushes `x` for 2 gas. -/
theorem es_item2 {r : Rinst} {x : B256} (run : RunE fs sevm d (.next (.reg r) f) o)
    (hs : d.stack = S) (hS : S.length < 1024) (hne : r ≠ .pc)
    (hdef : ∀ pc d, Rinst.runCore pc d sevm r = pushItem x gBase d)
    (hri : ∀ {d'}, Ninst.Run sevm (St d S d.memory d.gasLeft) (.reg r) d' →
      ∃ G', d' = St d (x :: S) d.memory G') :
    Stopped W 2 (adj d) o ∨ ∃ d', d'.stack = x :: S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_pushItem hne (hdef 0 d) hG (hs ▸ hS)⟩)
    fun h => by
      have hc : adj d = adj _ + 2 := cost_item h fun pc r => (hdef pc d).symm.trans r
      refine ⟨hc, ?_⟩
      rw [St.self hs rfl] at h
      exact hri h

end Ops

/-! ## Charges that fail only for want of gas -/

theorem chargeGas_err {c : Nat} {e : EvmError × Devm} (h : chargeGas c d = .error e) :
    d.gasLeft < c ∧ e.2.output = d.output := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    rw [chargeGas_eq_ok (by omega)] at h
    cases h
  · have hc := chargeGas_machFrame c d
    rw [h] at hc
    exact hc.output.symm

theorem jumpdest_err {pc : Nat} {e : EvmError × Devm}
    (h : Jinst.runCore pc d sevm .jumpdest = .error e) : d.gasLeft < 1 := by
  by_contra hlt
  unfold Jinst.runCore at h
  rw [chargeGas_eq_ok (by simp only [gJumpdest]; omega)] at h
  cases h

theorem jump_err {pc : Nat} {e : EvmError × Devm} {x : B256} {s : List B256}
    (hs : d.stack = x :: s) (hj : jumpable sevm.code x.toNat = true)
    (h : Jinst.runCore pc d sevm .jump = .error e) : d.gasLeft < 8 := by
  by_contra hlt
  unfold Jinst.runCore at h
  rw [Devm.pop_eq_ok hs] at h
  simp only [bind, Except.bind] at h
  rw [chargeGas_eq_ok (devm := d.setMach ⟨s, d.memory, d.gasLeft, d.stateGas⟩)
    (by simp only [Devm.gasLeft_setMach, gMid]; omega)] at h
  simp only [Except.assert, hj, ↓reduceIte] at h
  cases h

theorem jumpi_err {pc : Nat} {e : EvmError × Devm} {x w : B256} {s : List B256}
    (hs : d.stack = x :: w :: s) (hj : w ≠ 0 → jumpable sevm.code x.toNat = true)
    (h : Jinst.runCore pc d sevm .jumpi = .error e) : d.gasLeft < 10 := by
  by_contra hlt
  unfold Jinst.runCore at h
  rw [Devm.pop_eq_ok hs] at h
  simp only [bind, Except.bind] at h
  rw [Devm.pop_eq_ok (devm := d.setMach ⟨w :: s, d.memory, d.gasLeft, d.stateGas⟩) rfl] at h
  simp only [Devm.setMach_setMach, Devm.memory_setMach, Devm.gasLeft_setMach,
    Devm.stateGas_setMach] at h
  rw [chargeGas_eq_ok (devm := d.setMach ⟨s, d.memory, d.gasLeft, d.stateGas⟩)
    (by simp only [Devm.gasLeft_setMach, gHigh]; omega)] at h
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte] at h
    cases h
  · simp only [hw, ↓reduceIte, Except.assert, hj hw] at h
    cases h

/-! ## Control steps -/

section Ctl

variable (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img) (ho : d.output = [])
include hIs hI hm ho

omit hIs hI in
theorem stopped_of {c : Nat} {e : EvmError × Devm} (hlt : d.gasLeft < c)
    (he : e.2.output = d.output) : Stopped W c (adj d) (.done (.error e)) := by
  have hp := phi_le_W hm
  exact ⟨by unfold adj; omega, e, rfl, he.trans ho⟩

theorem ec_dest (run : RunE fs sevm d (.dest f) o) (hs : d.stack = S) :
    Stopped W 1 (adj d) o ∨ ∃ d', d'.stack = S ∧ adj d = adj d' + 1 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  cases run with
  | dest h k =>
    have e : d.stack = _ := h.stack
    have em : d.memory = _ := h.memory
    have eo : d.output = _ := h.output
    exact .inr ⟨_, e.symm.trans hs, adj_burnBy h, hIs _ _ (sameC_burnBy h) hI, em ▸ hm,
      eo ▸ ho, k⟩
  | stop hst hso =>
    obtain ⟨pc, hr⟩ := hst
    exact .inl (stopped_of hm ho (jumpdest_err hr) hso)

theorem ec_jump {t : B256} {k : Nat} (hk : fs[k]? = some g) (run : RunE fs sevm d (.jump k) o)
    (hs : d.stack = t :: S) (hj : jumpable sevm.code t.toNat = true) :
    Stopped W 8 (adj d) o ∨ ∃ d', d'.stack = S ∧ adj d = adj d' + 8 ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' g o := by
  cases run with
  | jump _ hk' pop k =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    exact .inr ⟨_, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      hIs _ _ (sameC_popBurnBy pop) hI, em ▸ hm, eo ▸ ho, k⟩
  | stop hst hso =>
    obtain ⟨pc, hr⟩ := hst
    exact .inl (stopped_of hm ho (jump_err hs hj hr) hso)

theorem ec_branch {t w : B256} (run : RunE fs sevm d (.branch f g) o)
    (hs : d.stack = t :: w :: S) (hj : w ≠ 0 → jumpable sevm.code t.toNat = true) :
    Stopped W 10 (adj d) o ∨
      (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
        d'.output = [] ∧ RunE fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
        d'.output = [] ∧ RunE fs sevm d' g o) := by
  cases run with
  | zero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    exact .inr (.inl ⟨hw, _, hs', adj_popBurnBy pop, hIs _ _ (sameC_popBurnBy pop) hI, em ▸ hm,
      eo ▸ ho, k⟩)
  | succ _ _ hnz pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    exact .inr (.inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, hIs _ _ (sameC_popBurnBy pop) hI,
      em ▸ hm, eo ▸ ho, k⟩)
  | stop hst hso =>
    obtain ⟨pc, hr⟩ := hst
    exact .inl (stopped_of hm ho (jumpi_err hs hj hr) hso)

theorem ec_branchTo {t w : B256} {k : Nat} (hk : fs[k]? = some g)
    (run : RunE fs sevm d (.branchTo f k) o) (hs : d.stack = t :: w :: S)
    (hj : w ≠ 0 → jumpable sevm.code t.toNat = true) :
    Stopped W 10 (adj d) o ∨
      (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
        d'.output = [] ∧ RunE fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
        d'.output = [] ∧ RunE fs sevm d' g o) := by
  cases run with
  | toZero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    exact .inr (.inl ⟨hw, _, hs', adj_popBurnBy pop, hIs _ _ (sameC_popBurnBy pop) hI, em ▸ hm,
      eo ▸ ho, k⟩)
  | toSucc _ _ hnz hk' pop k =>
    rw [hk] at hk'
    cases hk'
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    exact .inr (.inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, hIs _ _ (sameC_popBurnBy pop) hI,
      em ▸ hm, eo ▸ ho, k⟩)
  | stop hst hso =>
    obtain ⟨pc, hr⟩ := hst
    exact .inl (stopped_of hm ho (jumpi_err hs hj hr) hso)

theorem ec_ret {t : B256} (run : RunE fs sevm d .ret o) (hs : d.stack = t :: S)
    (hj : jumpable sevm.code t.toNat = true) :
    Stopped W 8 (adj d) o ∨ ∃ D, o = .returned D ∧ D.stack = S ∧ adj d = adj D + 8 ∧ I D ∧
      AMem W D.memory img ∧ D.output = [] := by
  cases run with
  | ret _ pop =>
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    exact .inr ⟨_, rfl, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs,
      adj_popBurnBy pop, hIs _ _ (sameC_popBurnBy pop) hI, em ▸ hm, eo ▸ ho⟩
  | stop hst hso =>
    obtain ⟨pc, hr⟩ := hst
    exact .inl (stopped_of hm ho (jump_err hs hj hr) hso)

/-- An internal call whose callee, from the state the jump leaves, meets its goal. -/
theorem ec_call {t : B256} {k Bg n : Nat} {R : Devm → Devm → Prop} (hk : fs[k]? = some g)
    (run : RunE fs sevm d (.callNext k f) o) (hs : d.stack = t :: S)
    (hj : jumpable sevm.code t.toNat = true)
    (spec : ∀ {d₁ : Devm} {o' : OutE}, d₁.stack = S → I d₁ → AMem W d₁.memory img →
      d₁.output = [] → RunE fs sevm d₁ g o' → Goal (adj d₁) Bg n (R d₁) o') :
    Stopped W 8 (adj d) o ∨ (∃ ex, o = .done ex ∧ Fine (adj d) (Bg + 8) n ex) ∨
      ∃ d₁ D, adj d = adj d₁ + 8 ∧ R d₁ D ∧ RunE fs sevm D f o := by
  cases run with
  | callDone _ hk' pop r =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    have hg := spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (hIs _ _ (sameC_popBurnBy pop) hI) (em ▸ hm) (eo ▸ ho) r
    have ha : adj d = adj _ + 8 := adj_popBurnBy pop
    refine .inr (.inl ⟨_, rfl, fun hord => ?_⟩)
    obtain ⟨h1, h2⟩ := hg hord
    exact ⟨by omega, h2⟩
  | callRet _ hk' pop r k =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    have eo : d.output = _ := pop.output
    have hg := spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (hIs _ _ (sameC_popBurnBy pop) hI) (em ▸ hm) (eo ▸ ho) r
    exact .inr (.inr ⟨_, _, adj_popBurnBy pop, hg, k⟩)
  | stop hst hso =>
    obtain ⟨pc, hr⟩ := hst
    exact .inl (stopped_of hm ho (jump_err hs hj hr) hso)

end Ctl

/-! ## Storage, memory and the rest -/

theorem memExt_le_W {s i z W : Nat} (hs : s ≤ 32 * W) (hz : i + z ≤ 32 * W) :
    calculateMemoryGasCost (memExtSize s i z) ≤ memW W :=
  calculateMemoryGasCost_mono (memExtSize_W hs hz)

theorem extCost_add {i z : Nat} :
    d.extCost [⟨i, z⟩] + phi d = calculateMemoryGasCost (memExtSize d.memory.size i z) := by
  have := calc_memExtSize_ge d.memory.size i z
  unfold Devm.extCost phi
  simp only [memExtsSize]
  omega


/-- The executing contract's slot `k` is warm and holds `v`. -/
def Warm (sevm : Sevm) (k v : B256) (d : Devm) : Prop :=
  (sevm.currentTarget, k) ∈ d.accessedStorageKeys ∧ d.getStorVal sevm.currentTarget k = v

theorem inv_warm (sevm : Sevm) (k v : B256) : Inv (Warm sevm k v) := by
  rintro a b ⟨hs, -, hk, -⟩ ⟨h1, h2⟩
  refine ⟨hk ▸ h1, ?_⟩
  have : b.getStorVal sevm.currentTarget k = a.getStorVal sevm.currentTarget k := by
    unfold Devm.getStorVal Devm.getAcct; rw [hs]
  exact this.trans h2

theorem afterSload_output (b : Devm) (k : B256) : (afterSload sevm b k).output = b.output := by
  unfold afterSload; split <;> rfl

theorem afterSstore_output (b : Devm) (k v : B256) :
    (afterSstore sevm b k v).output = b.output := by
  unfold afterSstore; split <;> rfl

theorem addLog_output (b : Devm) (g : Log) : (b.addLog g).output = b.output := rfl

theorem warm_afterSload (b : Devm) (k : B256) :
    Warm sevm k (b.getStorVal sevm.currentTarget k) (afterSload sevm b k) := by
  refine ⟨?_, afterSload_getStorVal sevm b k _ k⟩
  rw [afterSload_accessedStorageKeys]
  unfold sloadAccessedStorageKeys
  split
  · assumption
  · exact Std.HashSet.mem_insert_self

/-- `SSTORE` to a warm slot is charged at most 20,000. -/
theorem sstoreCost_warm {b : Devm} {k v w : B256} (hw : Warm sevm k w b) :
    sstoreCost sevm b k v ≤ 20000 := by
  unfold sstoreCost sstoreValueCost
  simp only [hw.1, ↓reduceIte]
  split_ifs <;> simp only [gasWarmAccess, gasStorageSet, gasStorageUpdate, gasColdSload] <;> omega

/-- `SSTORE` to a warm slot that holds zero only when the new value is zero is charged at most
2,900: it never sets a zero slot. -/
theorem sstoreCost_warm_dec {b : Devm} {k v w : B256} (hw : Warm sevm k w b) (hz : w = 0 → v = 0) :
    sstoreCost sevm b k v ≤ 2900 := by
  unfold sstoreCost sstoreValueCost
  simp only [hw.1, ↓reduceIte, hw.2]
  split_ifs with h1 h2
  · exfalso
    obtain ⟨ho', hne⟩ := h1
    have hw0 : w = 0 := ho'.symm.trans h2
    exact hne (hw0.trans (hz hw0).symm)
  · simp only [gasStorageUpdate, gasColdSload]; omega
  · simp only [gasWarmAccess]; omega

section Mem

variable (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img) (ho : d.output = [])
include hIs hI hm ho

theorem es_calldataload {x : B256} (run : RunE fs sevm d (.next (.reg .calldataload) f) o)
    (hs : d.stack = x :: S) (hS : S.length < 1024) :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = Sevm.dataWord sevm x :: S ∧ adj d = adj d' + 3 ∧
      I d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o :=
  es_of hIs hI hm ho run (fun _ h => h)
    (fun G hG => ⟨_, Ninst.runCompiled_calldataload hs rfl hG hS⟩)
    fun h => by
      have hc := cost_calldataload h
      rw [St.self hs rfl] at h
      exact ⟨hc, ri_calldataload h⟩

theorem es_sload {k : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hIl : ∀ b k, I b → I (afterSload sevm b k))
    (run : RunE fs sevm d (.next (.reg .sload) f) o) (hs : d.stack = k :: S) (hS : S.length < 1024) :
    Stopped W 2100 (adj d) o ∨ ∃ d', d'.stack = d.getStorVal sevm.currentTarget k :: S ∧
      adj d ≤ adj d' + 2100 ∧ I d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧
      Warm sevm k (d.getStorVal sevm.currentTarget k) d' ∧ RunE fs sevm d' f o := by
  have hle := AccumulatedWalk.sloadCost_le_lit sevm d k
  rcases es_gen (c := sloadCost sevm d k)
      (P := fun d' => ∃ G', d' = St (afterSload sevm d k) (d.getStorVal sevm.currentTarget k :: S)
        d.memory G' ∧ adj d ≤ adj d' + 2100) ho run (fun _ h => h)
      (fun G hG => by
        unfold sloadCost at hG
        split at hG
        · exact ⟨_, Ninst.runCompiled_sload_warm hfork.rules_stateGas_none hfork.rules_access hs
            (by assumption) rfl hG hS⟩
        · exact ⟨_, Ninst.runCompiled_sload_cold hfork.rules_stateGas_none hfork.rules_access hs
            (by assumption) rfl hG hS⟩)
      (fun h => by
        rw [St.self hs rfl] at h
        have hc := cost_sload_St hfork h
        rw [← St.self hs rfl] at hc
        obtain ⟨G', hd⟩ := ri_sload hfork.shanghaiOnwards h
        exact ⟨G', hd, by omega⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) (hIl _ _ hI), hm,
      (afterSload_output _ _).trans ho, (inv_warm sevm k _) _ _ (same_St _ _ _ _)
        (warm_afterSload d k), run'⟩

/-- `SSTORE`, charged at most `c` (at least the 2,301 the stipend check needs). -/
theorem es_sstore {k v : B256} {c : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hst : sevm.isStatic = false) (hIt : ∀ b k v, I b → I (afterSstore sevm b k v))
    (run : RunE fs sevm d (.next (.reg .sstore) f) o) (hs : d.stack = k :: v :: S)
    (hc : sstoreCost sevm d k v ≤ c) (h2301 : 2301 ≤ c) :
    Stopped W c (adj d) o ∨ ∃ d', d'.stack = S ∧ adj d ≤ adj d' + c ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  rcases es_gen (c := c)
      (P := fun d' => ∃ G', d' = St (afterSstore sevm d k v) S d.memory G' ∧
        adj d ≤ adj d' + c) ho run (fun _ h => h)
      (fun G hG => by
        have hc' := hc
        unfold sstoreCost at hc'
        split at hc'
        · exact ⟨_, Ninst.runCompiled_sstore_warm (G := G + c - sstoreCost sevm d k v)
            hfork.rules_stateGas_none hfork.rules_access hfork.rules_sstore hs (by assumption)
            (by simp only [gCallStipend]; omega) hst rfl rfl
            (by unfold sstoreCost; simp only [*, ↓reduceIte]; unfold sstoreCost at hc; omega)⟩
        · exact ⟨_, Ninst.runCompiled_sstore_cold (G := G + c - sstoreCost sevm d k v)
            hfork.rules_stateGas_none hfork.rules_access hfork.rules_sstore hs (by assumption)
            (by simp only [gCallStipend]; omega) hst rfl rfl
            (by unfold sstoreCost; simp only [*, ↓reduceIte]; unfold sstoreCost at hc; omega)⟩)
      (fun h => by
        rw [St.self hs rfl] at h
        have hc := cost_sstore_St hfork h
        rw [← St.self hs rfl] at hc
        obtain ⟨G', hd⟩ := ri_sstore hfork.shanghaiOnwards h
        exact ⟨G', hd, by omega⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc'⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, rfl, hc', hIs _ _ (sameC_St _ _ _ _) (hIt _ _ _ hI), hm,
      (afterSstore_output _ _ _).trans ho, run'⟩

theorem es_mstore {x y : B256} (run : RunE fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hz : x.toNat + 32 ≤ 32 * W) :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img x.toNat y.toBytes) ∧ d'.output = [] ∧
      RunE fs sevm d' f o := by
  have hx := extCost_add (d := d) (i := x.toNat) (z := 32)
  have hW := memExt_le_W (s := d.memory.size) hm.2.2 hz
  rcases es_gen (c := 3 + d.extCost [⟨x.toNat, 32⟩])
      (P := fun d' => ∃ G', d' = St d S (d.memory.write x.toNat y.toBytes) G' ∧ adj d = adj d' + 3)
      ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_mstore_of hs rfl hG rfl⟩)
      (fun h => by
        have hc := cost_mstore h
        rw [St.self hs rfl] at h
        obtain ⟨G', hd⟩ := ri_mstore h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · exact .inl ⟨by unfold adj; omega, e, he⟩
  · exact .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) hI,
      ⟨Mem.Reads.write hm.2.1 hm.1 x.toNat y.toBytes, Mem.Wf.write hm.2.1 x.toNat y.toBytes,
        Mem.size_write_W (n := x.toNat) (xs := y.toBytes) hm.2.2
          (by rw [B256.length_toBytes]; exact hz)⟩, ho, run'⟩

theorem es_mload {x : B256} (run : RunE fs sevm d (.next (.reg .mload) f) o)
    (hs : d.stack = x :: S) (hS : S.length < 1024) (hz : x.toNat + 32 ≤ 32 * W) :
    Stopped W 3 (adj d) o ∨ ∃ d', d'.stack = Bytes.toB256 (img.sliceD x.toNat 32 0) :: S ∧
      adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧
      RunE fs sevm d' f o := by
  have hx := extCost_add (d := d) (i := x.toNat) (z := 32)
  have hW := memExt_le_W (s := d.memory.size) hm.2.2 hz
  rcases es_gen (c := 3 + d.extCost [⟨x.toNat, 32⟩])
      (P := fun d' => ∃ G', d' = St d (Bytes.toB256 (d.memory.read x.toNat 32).1 :: S)
        (d.memory.read x.toNat 32).2 G' ∧ adj d = adj d' + 3)
      ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_mload_of hs rfl rfl rfl hG hS⟩)
      (fun h => by
        have hc := cost_mload h
        rw [St.self hs rfl] at h
        obtain ⟨G', hd⟩ := ri_mload h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, ?_, hc, hIs _ _ (sameC_St _ _ _ _) hI, ⟨Mem.Reads.extend hm.1 _ _,
      Mem.Wf.extend hm.2.1 _ _, memExtSize_W (i := x.toNat) (n := 32) hm.2.2 hz⟩, ho, run'⟩
    show Bytes.toB256 (d.memory.read x.toNat 32).1 :: S = _
    rw [Mem.Reads.read hm.1]

theorem es_keccak {x y : B256} (run : RunE fs sevm d (.next (.reg .keccak256) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) (hz : x.toNat + y.toNat ≤ 32 * W) :
    Stopped W (30 + 6 * ceilDiv y.toNat 32) (adj d) o ∨
      ∃ d', d'.stack = Bytes.keccak (img.sliceD x.toNat y.toNat 0) :: S ∧
        adj d = adj d' + (30 + 6 * ceilDiv y.toNat 32) ∧ I d' ∧ AMem W d'.memory img ∧
        d'.output = [] ∧ RunE fs sevm d' f o := by
  have hx := extCost_add (d := d) (i := x.toNat) (z := y.toNat)
  have hW := memExt_le_W (s := d.memory.size) hm.2.2 hz
  rcases es_gen (c := 30 + 6 * ceilDiv y.toNat 32 + d.extCost [⟨x.toNat, y.toNat⟩])
      (P := fun d' => ∃ G', d' = St d ((d.memory.read x.toNat y.toNat).1.keccak :: S)
        (d.memory.read x.toNat y.toNat).2 G' ∧ adj d = adj d' + (30 + 6 * ceilDiv y.toNat 32))
      ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_keccak256_of hs rfl rfl rfl hG hS⟩)
      (fun h => by
        have hc := (cost_keccak h hs).1
        rw [St.self hs rfl] at h
        obtain ⟨G', hd⟩ := ri_keccak h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, ?_, hc, hIs _ _ (sameC_St _ _ _ _) hI, ⟨Mem.Reads.extend hm.1 _ _,
      Mem.Wf.extend hm.2.1 _ _, memExtSize_W (i := x.toNat) (n := y.toNat) hm.2.2 hz⟩, ho, run'⟩
    show (d.memory.read x.toNat y.toNat).1.keccak :: S = _
    rw [Mem.Reads.read hm.1]

theorem es_log3 {x y t1 t2 t3 : B256} (hst : sevm.isStatic = false)
    (hIg : ∀ b g, I b → I (b.addLog g)) (run : RunE fs sevm d (.next (.reg (.log 3)) f) o)
    (hs : d.stack = x :: y :: t1 :: t2 :: t3 :: S) (hz : x.toNat + y.toNat ≤ 32 * W) :
    Stopped W (375 + 8 * y.toNat + 375 * 3) (adj d) o ∨
      ∃ d', d'.stack = S ∧ adj d = adj d' + (375 + 8 * y.toNat + 375 * 3) ∧ I d' ∧
        AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  have hx := extCost_add (d := d) (i := x.toNat) (z := y.toNat)
  have hW := memExt_le_W (s := d.memory.size) hm.2.2 hz
  rcases es_gen (c := 375 + 8 * y.toNat + 375 * 3 + d.extCost [⟨x.toNat, y.toNat⟩])
      (P := fun d' => ∃ G', d' = St (d.addLog ⟨sevm.currentTarget, [t1, t2, t3],
          (d.memory.read x.toNat y.toNat).1⟩) S (d.memory.read x.toNat y.toNat).2 G' ∧
        adj d = adj d' + (375 + 8 * y.toNat + 375 * 3))
      ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_log_of (topics := [t1, t2, t3]) hs rfl hst rfl rfl rfl
        hG⟩)
      (fun h => by
        have hc := (cost_log (n := 3) h hs).1
        rw [St.self hs rfl] at h
        obtain ⟨G', hd⟩ := ri_log3 h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · exact .inl ⟨by unfold adj; omega, e, he⟩
  · exact .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) (hIg _ _ hI), ⟨Mem.Reads.extend hm.1 _ _,
      Mem.Wf.extend hm.2.1 _ _, memExtSize_W (i := x.toNat) (n := y.toNat) hm.2.2 hz⟩, ho, run'⟩

end Mem

/-! ## The named steps -/

section Named

variable (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img) (ho : d.output = [])
include hIs hI hm ho

/-- A binary step's conclusion. -/
abbrev BinE (fs : List SFunc) (sevm : Sevm) (I : Devm → Prop) (W : Nat) (img : Bytes) (d : Devm)
    (S : List B256) (f : SFunc) (o : OutE) (c : Nat) (v : B256) : Prop :=
  Stopped W c (adj d) o ∨ ∃ d', d'.stack = v :: S ∧ adj d = adj d' + c ∧ I d' ∧
    AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o

theorem es_add {x y : B256} (run : RunE fs sevm d (.next (.reg .add) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) : BinE fs sevm I W img d S f o 3 (x + y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_sub {x y : B256} (run : RunE fs sevm d (.next (.reg .sub) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) : BinE fs sevm I W img d S f o 3 (x - y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_and {x y : B256} (run : RunE fs sevm d (.next (.reg .and) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) : BinE fs sevm I W img d S f o 3 (x &&& y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_or {x y : B256} (run : RunE fs sevm d (.next (.reg .or) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) : BinE fs sevm I W img d S f o 3 (x ||| y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_lt {x y : B256} (run : RunE fs sevm d (.next (.reg .lt) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 3 (B256.ltCheck x y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_gt {x y : B256} (run : RunE fs sevm d (.next (.reg .gt) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 3 (B256.gtCheck x y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_slt {x y : B256} (run : RunE fs sevm d (.next (.reg .slt) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 3 (B256.sltCheck x y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_eq {x y : B256} (run : RunE fs sevm d (.next (.reg .eq) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 3 (B256.eqCheck x y) :=
  es_bin3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_shl {x y : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunE fs sevm d (.next (.reg .shl) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 3 (y <<< x.toNat) :=
  es_bin3 (fn := fun x y => y <<< x.toNat) hIs hI hm ho run hs hS (by decide)
    (fun _ _ => by simp only [Rinst.runCore, hfork.rules_shifts, ↓reduceIte]) rfl

theorem es_shr {x y : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunE fs sevm d (.next (.reg .shr) f) o)
    (hs : d.stack = x :: y :: S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 3 (y >>> x.toNat) :=
  es_bin3 (fn := fun x y => y >>> x.toNat) hIs hI hm ho run hs hS (by decide)
    (fun _ _ => by simp only [Rinst.runCore, hfork.rules_shifts, ↓reduceIte]) rfl

theorem es_iszero {x : B256} (run : RunE fs sevm d (.next (.reg .iszero) f) o)
    (hs : d.stack = x :: S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 3 (B256.eqCheck x 0) :=
  es_un3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_not {x : B256} (run : RunE fs sevm d (.next (.reg .not) f) o)
    (hs : d.stack = x :: S) (hS : S.length < 1024) : BinE fs sevm I W img d S f o 3 (~~~ x) :=
  es_un3 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) rfl

theorem es_callvalue (run : RunE fs sevm d (.next (.reg .callvalue) f) o) (hs : d.stack = S)
    (hS : S.length < 1024) : BinE fs sevm I W img d S f o 2 sevm.value :=
  es_item2 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) ri_callvalue

theorem es_calldatasize (run : RunE fs sevm d (.next (.reg .calldatasize) f) o)
    (hs : d.stack = S) (hS : S.length < 1024) :
    BinE fs sevm I W img d S f o 2 sevm.data.length.toB256 :=
  es_item2 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) ri_calldatasize

theorem es_caller (run : RunE fs sevm d (.next (.reg .caller) f) o) (hs : d.stack = S)
    (hS : S.length < 1024) : BinE fs sevm I W img d S f o 2 sevm.caller.toB256 :=
  es_item2 hIs hI hm ho run hs hS (by decide) (fun _ _ => rfl) ri_caller

end Named

/-! ## Charges -/

theorem acc_eq' {a x y c K : Nat} (hg : a ≤ x + K) (hc : x = y + c) : a ≤ y + (c + K) := by omega

theorem acc_le' {a x y c K : Nat} (hg : a ≤ x + K) (hc : x ≤ y + c) : a ≤ y + (c + K) := by omega

theorem acc_call {a x y z c K : Nat} (hg : a ≤ x + K) (h1 : x = y + 8) (h2 : y ≤ z + c) :
    a ≤ z + (c + (8 + K)) := by omega

/-- Closing at a frame end reached through `ec_call`'s `done` case or an end lemma. -/
theorem goal_fine {a K c B n x : Nat} {R : Devm → Prop} {o : OutE} (hg : a ≤ x + K)
    (h : ∃ ex, o = .done ex ∧ Fine x c n ex) (hB : K + c ≤ B) : Goal a B n R o := by
  obtain ⟨ex, rfl, hf⟩ := h
  intro hord
  obtain ⟨h1, h2⟩ := hf hord
  exact ⟨by omega, h2⟩

/-- A function spec closes at its `RET`. -/
theorem goal_ret {a B n : Nat} {R : Devm → Prop} {D : Devm} (h : R D) :
    Goal a B n R (.returned D) := h

/-! ## Frame ends -/


/-- `RETURN` or `REVERT` over `sz` bytes at `i`, within `32 * W` bytes. -/
theorem el_out {l : Linst} {i sz : B256} (hl : l = .return_ ∨ l = .revert)
    (run : RunE fs sevm d (.last l) o) (hs : d.stack = i :: sz :: S)
    (hm : AMem W d.memory img) (ho : d.output = []) (hz : i.toNat + sz.toNat ≤ 32 * W) :
    ∃ ex, o = .done ex ∧ Fine (adj d) (memW W) sz.toNat ex := by
  cases run with
  | stop hst _ => exact hst.elim
  | last h =>
    refine ⟨_, rfl, fun _ => ?_⟩
    have hx := extCost_add (d := d.withStack S) (i := i.toNat) (z := sz.toNat)
    have hW := memExt_le_W (s := d.memory.size) hm.2.2 hz
    have hp : phi (d.withStack S) = phi d := rfl
    have hsz : (d.withStack S).memory.size = d.memory.size := rfl
    rw [hsz] at hx
    have hg' : (d.withStack S).gasLeft = d.gasLeft := rfl
    unfold Linst.Run at h
    rcases hl with rfl | rfl
    · simp only [Linst.run, Devm.popToNat_cons hs, bind, Except.bind] at h
      rw [Devm.popToNat_cons (d := d.withStack (sz :: S)) rfl] at h
      simp only at h
      have e1 : (d.withStack (sz :: S)).withStack S = d.withStack S := rfl
      rw [e1] at h
      cases hc : chargeGas ((d.withStack S).extCost [(i.toNat, sz.toNat)]) (d.withStack S) with
      | error e' =>
        rw [hc] at h
        simp only at h
        subst h
        obtain ⟨hlt, heo⟩ := chargeGas_err hc
        rw [hg'] at hlt
        have hb : backOut (.error e') = 0 := backOut_error (heo.trans ho)
        rw [hb]
        refine ⟨?_, Nat.zero_le _⟩
        unfold adj
        rw [← hp]
        omega
      | ok d3 =>
        rw [hc] at h
        simp only at h
        subst h
        have hg3 := Devm.gasLeft_of_chargeGas hc
        simp only [backGas, backOut]
        refine ⟨?_, ?_⟩
        · show adj d ≤ d3.gasLeft + memW W
          rw [hg'] at hg3
          unfold adj
          rw [← hp]
          omega
        · show ((d3.memRead i.toNat sz.toNat).1).length ≤ sz.toNat
          simp only [Devm.memRead, Mem.read, Array.length_sliceD', le_refl]
    · simp only [Linst.run, Devm.popToNat_cons hs, bind, Except.bind] at h
      rw [Devm.popToNat_cons (d := d.withStack (sz :: S)) rfl] at h
      simp only at h
      have e1 : (d.withStack (sz :: S)).withStack S = d.withStack S := rfl
      rw [e1] at h
      cases hc : chargeGas ((d.withStack S).extCost [(i.toNat, sz.toNat)]) (d.withStack S) with
      | error e' =>
        rw [hc] at h
        simp only at h
        subst h
        obtain ⟨hlt, heo⟩ := chargeGas_err hc
        rw [hg'] at hlt
        have hb : backOut (.error e') = 0 := backOut_error (heo.trans ho)
        rw [hb]
        refine ⟨?_, Nat.zero_le _⟩
        unfold adj
        rw [← hp]
        omega
      | ok d3 =>
        rw [hc] at h
        simp only at h
        subst h
        have hg3 := Devm.gasLeft_of_chargeGas hc
        simp only [backGas, backOut]
        refine ⟨?_, ?_⟩
        · show adj d ≤ d3.gasLeft + memW W
          rw [hg'] at hg3
          unfold adj
          rw [← hp]
          omega
        · show ((d3.memRead i.toNat sz.toNat).1).length ≤ sz.toNat
          simp only [Devm.memRead, Mem.read, Array.length_sliceD', le_refl]

theorem el_stop (run : RunE fs sevm d (.last .stop) o) (hm : AMem W d.memory img)
    (ho : d.output = []) : ∃ ex, o = .done ex ∧ Fine (adj d) (memW W) 0 ex := by
  cases run with
  | stop hst _ => exact hst.elim
  | last h =>
    refine ⟨_, rfl, fun _ => ?_⟩
    unfold Linst.Run at h
    simp only [Linst.run] at h
    subst h
    have hp := phi_le_W hm
    simp only [backGas, backOut, ho, List.length_nil, le_refl, and_true]
    unfold adj
    omega

/-- Closing a walk at a frame end. -/
theorem goal_end {a K c m B n x : Nat} {R : Devm → Prop} {o : OutE} (hg : a ≤ x + K)
    (h : ∃ ex, o = .done ex ∧ Fine x c m ex) (hB : K + c ≤ B) (hn : m ≤ n) : Goal a B n R o := by
  obtain ⟨ex, rfl, hf⟩ := h
  intro hord
  obtain ⟨h1, h2⟩ := hf hord
  exact ⟨by omega, by omega⟩

/-- A jump target of the frame's code, read from the code's tries (a few kernel steps a target). -/
theorem jumpable_of_T {code : ByteArray} {dp : Nat} (T : CodeTries code dp) {sevm : Sevm}
    (hcode : sevm.code = code) {k : Nat} (h : jumpdestOkT code dp T k = true) :
    jumpable sevm.code k = true := by
  rw [hcode, jumpable_eq_jumpdestOk, ← jumpdestOkT_eq T]; exact h

/-- A word written at `n` reads back at `n`. -/
theorem sliceD_word (bs : Bytes) (n : Nat) (w : B256) :
    (Bytes.writeAt bs n w.toBytes).sliceD n 32 0 = w.toBytes := by
  have h := Bytes.sliceD_writeAt bs w.toBytes n
  rwa [B256.length_toBytes] at h


/-- A balance that is not below the amount is zero only when the amount is. -/
theorem sub_zero_of_nlt {a b : B256} (h : B256.ltCheck a b = 0) (ha : a = 0) : a - b = 0 := by
  subst ha
  have h1 := B256.not_lt_of_ltCheck_eq_zero h
  rw [B256.lt_iff_toNat_lt_toNat, B256.toNat_zero] at h1
  have hb : b = 0 := B256.toNat_inj _ _ (by rw [B256.toNat_zero]; omega)
  subst hb
  decide


/-- The low-160-bit mask as the token computes it, `(1 << 160) - 1`. -/
theorem mask160_eq : Bytes.toB256 [1] <<< 160 - Bytes.toB256 [1] = ~~~ addressMask := by
  decide +kernel

/-- Masking with `(1 << 160) - 1` is the address projection. -/
theorem mask160_and (x : B256) : (Bytes.toB256 [1] <<< 160 - Bytes.toB256 [1]) &&& x =
    x.toAdr.toB256 := by
  rw [mask160_eq, ← Blanc.ff20_eq]
  exact Blanc.ff20_and_word x


theorem mask160_and' (x : B256) : x &&& (Bytes.toB256 [1] <<< 160 - Bytes.toB256 [1]) =
    x.toAdr.toB256 := by
  rw [B256.and_comm]; exact mask160_and x

/-! ## Tactics

The walk's hypotheses are named `run hs hIs hI hm ho hg`, with `hfork` and `hcode` (the frame's
code) in context.  A stop closes by `goal_stop` against the walk's budget, decided. -/

/-- The stack below a step has room. -/
macro "croom" : tactic => `(tactic| first
  | (simp only [List.length_cons, List.length_nil]; omega)
  | omega)

set_option hygiene false in
/-- Adds the step's charge `hc` to the running charge `hg`. -/
macro "cfin" : tactic => `(tactic| (
  first | replace hg := acc_eq' hg hc | replace hg := acc_le' hg hc
  clear hc
  try simp only [Nat.reduceAdd, Nat.reduceMul, litToNat, ceilDiv_eq, Nat.reduceDiv] at hg))

set_option hygiene false in
/-- Closes a stop against the budget. -/
macro "cstop" : tactic => `(tactic| exact goal_stop hg hx (by decide +kernel))

set_option hygiene false in
macro "cnext " t:term : tactic => `(tactic| (
  have h' := $t
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, run⟩
  · cstop
  cfin))

set_option hygiene false in
/-- Reads the stack's memory words through the writes above and below them, and the two-word
mapping key out of a staged pair. -/
macro "cmem" : tactic => `(tactic| (
  try simp only [litToNat, Blanc.Bytes.sliceD_stagedPair, mask160_and, mask160_and',
    toAdr_toB256] at hs
  try simp (disch := ((try simp only [B256.length_toBytes]); omega)) only [sliceD_word,
    Blanc.Bytes.sliceD_writeAt_after, Blanc.Bytes.sliceD_writeAt_before, B256.toB256_toBytes] at hs
  try simp only [ImgWord.read hfp] at hs))

set_option hygiene false in
/-- One step that keeps memory: a push, a stack or arithmetic step, an environment read, a
`JUMPDEST`. -/
macro "cstep" : tactic => `(tactic| first
  | cnext es_pushn hIs hI hm ho run hs (by croom)
  | cnext es_push0 hIs hI hm ho hfork run hs (by croom)
  | (cnext es_dup hIs hI hm ho run hs rfl (by croom))
  | (cnext es_swap hIs hI hm ho run hs rfl
     try dsimp only [Fin.val, List.set] at hs)
  | cnext es_pop hIs hI hm ho run hs
  | cnext es_add hIs hI hm ho run hs (by croom)
  | cnext es_sub hIs hI hm ho run hs (by croom)
  | cnext es_and hIs hI hm ho run hs (by croom)
  | cnext es_or hIs hI hm ho run hs (by croom)
  | cnext es_lt hIs hI hm ho run hs (by croom)
  | cnext es_gt hIs hI hm ho run hs (by croom)
  | cnext es_slt hIs hI hm ho run hs (by croom)
  | cnext es_eq hIs hI hm ho run hs (by croom)
  | cnext es_shl hIs hI hm ho hfork run hs (by croom)
  | cnext es_shr hIs hI hm ho hfork run hs (by croom)
  | cnext es_iszero hIs hI hm ho run hs (by croom)
  | cnext es_not hIs hI hm ho run hs (by croom)
  | cnext es_callvalue hIs hI hm ho run hs (by croom)
  | cnext es_calldatasize hIs hI hm ho run hs (by croom)
  | cnext es_caller hIs hI hm ho run hs (by croom)
  | cnext es_calldataload hIs hI hm ho run hs (by croom)
  | cnext ec_dest hIs hI hm ho run hs
  | (cnext es_mload hIs hI hm ho run hs (by croom) (by awtac)
     try cmem))

/-- Walk steps that keep memory. -/
macro "cwalk" : tactic => `(tactic| repeat cstep)

set_option hygiene false in
/-- `MSTORE`. -/
macro "cstore" : tactic => `(tactic| cnext es_mstore hIs hI hm ho run hs (by awtac))

set_option hygiene false in
/-- `KECCAK256`. -/
macro "ckec" : tactic => `(tactic| (
  cnext es_keccak hIs hI hm ho run hs (by croom) (by awtac)
  try cmem))

set_option hygiene false in
/-- `SLOAD`; the slot read is named warm in `hwm`. -/
macro "csload" : tactic => `(tactic| (
  have h' := es_sload hIs hI hm ho hfork hIl run hs (by croom)
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, hwm, run⟩
  · cstop
  cfin))

set_option hygiene false in
/-- `SSTORE` charged at most `c`, from `hsc : sstoreCost … ≤ c` proved by `t`. -/
macro "csstore " c:term:max t:term : tactic => `(tactic| (
  have h' := es_sstore (c := $c) hIs hI hm ho hfork hst hIt run hs $t (by decide +kernel)
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, run⟩
  · cstop
  cfin))

set_option hygiene false in
/-- `LOG3`. -/
macro "clog3" : tactic => `(tactic| cnext es_log3 hIs hI hm ho hst hIg run hs (by awtac))

set_option hygiene false in
/-- A `JUMPI` whose target is a literal of the code. -/
macro "cbranch" : tactic => `(tactic| (
  have h' := ec_branch hIs hI hm ho run hs (fun _ => by exact jt (by decide +kernel))
  clear run hs hI hm ho
  rcases h' with hx | h'
  · cstop
  rcases h' with ⟨hw, d, hs, hc, hI, hm, ho, run⟩ | ⟨hw, d, hs, hc, hI, hm, ho, run⟩ <;> cfin))

set_option hygiene false in
macro "cbranchTo" : tactic => `(tactic| (
  have h' := ec_branchTo hIs hI hm ho rfl run hs (fun _ => by exact jt (by decide +kernel))
  clear run hs hI hm ho
  rcases h' with hx | h'
  · cstop
  rcases h' with ⟨hw, d, hs, hc, hI, hm, ho, run⟩ | ⟨hw, d, hs, hc, hI, hm, ho, run⟩ <;> cfin))

set_option hygiene false in
macro "cjump" : tactic => `(tactic| (
  have h' := ec_jump hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
  clear run hs hI hm ho
  rcases h' with hx | ⟨d, hs, hc, hI, hm, ho, run⟩
  · cstop
  cfin))

set_option hygiene false in
/-- `RETURN` or `REVERT` closes the walk. -/
macro "cout" : tactic => `(tactic| first
  | exact goal_end hg (el_out (.inl rfl) run hs hm ho (by awtac)) (by decide +kernel) (by decide +kernel)
  | exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by decide +kernel) (by decide +kernel))

set_option hygiene false in
/-- A function's `RET` to a literal of the code. -/
macro "cret" : tactic => `(tactic| (
  have h' := ec_ret hIs hI hm ho run hs (by exact jt (by decide +kernel))
  clear run hs hI hm ho
  rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
  · cstop))

set_option hygiene false in
/-- An internal call to a literal entry whose callee meets `spec` (a term in `hs hI hm ho run`). -/
macro "ccall " t:term : tactic => `(tactic| (
  have h' := ec_call hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
    (fun hs hI hm ho run => $t)
  clear run hs hI hm ho
  rcases h' with hx | ⟨ex, rfl, hf⟩ | ⟨d₁, d, hc1, ⟨hs, hc, hI, hm, ho⟩, run⟩
  · cstop
  · exact goal_fine hg ⟨_, rfl, hf⟩ (by decide +kernel)
  replace hg := acc_call hg hc1 hc
  clear hc1 hc
  try simp only [Nat.reduceAdd] at hg))



/-- Walk steps, memory stores included. -/
macro "cwalkm" : tactic => `(tactic| repeat (first | cstep | cstore))

/-- Carries a warm slot through the steps up to its `SSTORE`. -/
theorem inv_push {sevm : Sevm} {I : Devm → Prop} {d : Devm} {k v : B256} (hIs : InvC I) (hI : I d)
    (hw : Warm sevm k v d) :
    InvC (fun d => I d ∧ Warm sevm k v d) ∧ (fun d => I d ∧ Warm sevm k v d) d :=
  ⟨invC_and hIs (invC_of (inv_warm sevm k v)), hI, hw⟩

set_option hygiene false in
/-- Puts the slot `csload` named warm into the invariant. -/
macro "cwarm" : tactic => `(tactic| (
  have hIs0 := hIs
  obtain ⟨hIs, hI⟩ := inv_push hIs hI hwm
  clear hwm))

set_option hygiene false in
/-- Takes the warm slot back out of the invariant, before its `SSTORE`. -/
macro "cunwarm" : tactic => `(tactic| (
  obtain ⟨hI, hwm⟩ := hI
  replace hIs := hIs0
  clear hIs0))

set_option hygiene false in
/-- The free-pointer word, through the writes above and below it. -/
macro "cfp" : tactic => `(tactic| (
  unfold ImgWord
  simp (disch := ((try simp only [B256.length_toBytes]); omega)) only [litToNat, sliceD_word,
    Blanc.Bytes.sliceD_writeAt_after, Blanc.Bytes.sliceD_writeAt_before]
  try exact hfp))

set_option hygiene false in
/-- `ccall` for a callee that hands back memory as any image keeping the free pointer (`UpdR`). -/
macro "ccallu " t:term : tactic => `(tactic| (
  have h' := ec_call hIs hI hm ho rfl run hs (by exact jt (by decide +kernel))
    (fun hs hI hm ho run => $t)
  clear run hs hI hm ho
  rcases h' with hx | ⟨ex, rfl, hf⟩ | ⟨d₁, d, hc1, ⟨hs, hc, hI, ⟨img, hm, hfp⟩, ho⟩, run⟩
  · cstop
  · exact goal_fine hg ⟨_, rfl, hf⟩ (by decide +kernel)
  replace hg := acc_call hg hc1 hc
  clear hc1 hc
  try simp only [Nat.reduceAdd] at hg))

end Blanc.Lift.BrainChain.SlhCallee
