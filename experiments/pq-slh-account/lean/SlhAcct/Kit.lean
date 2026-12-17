import Blanc.Lift.BrainChain.SlhAcct.Cost
import Blanc.Lift.BrainChain.SlhAcct.RunQ
import Blanc.Lift.WalkSteps
import Blanc.Lift.RunPWalk

/-!
# The account's walk

The verifier's walk (`SlhGas.Kit`, `SlhGas.Mem`) carries `Ready`, which its SHA-256 calls need,
through every step, and bounds memory by the fixed 32 KiB `memCap`.  The account needs `Ready`
only up to its one call to the verifier, and after that call nothing proves it again; and its
memory grows with the brief it posts.  So the account's walk carries instead:

* `hI : I d` for a frame invariant `I` closed under `Same` (same world state, accessed accounts,
  accessed storage keys and return data), which every stack, memory and control step keeps:
  `Ready` together with the verifier's code up to the verifier call, the last call's return data
  after it;
* `hm : AMem W d.memory img`, the memory read as a byte image `img`, well formed and at most
  `32 * W` bytes, for a word bound `W` the caller picks.

Each lemma reads one step's exact charge in `adj` (the gas left plus the price of the memory so
far) off `SlhGas.Cost` and `SlhAcct.Cost`.  Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas

/-! ## Memory within `32 * W` bytes -/

/-- The memory reads as the image `img`, is well formed, and holds at most `32 * W` bytes. -/
def AMem (W : Nat) (M : Mem) (img : Bytes) : Prop :=
  Mem.Reads M img ∧ Mem.Wf M ∧ M.size ≤ 32 * W

theorem ceil32_le_W {n W : Nat} (h : n ≤ 32 * W) : ceil32 n ≤ 32 * W := by
  unfold ceil32
  split <;> omega

theorem Mem.size_write_W {μ : Mem} {n W : Nat} {xs : Bytes} (h : μ.size ≤ 32 * W)
    (hx : n + xs.length ≤ 32 * W) : (μ.write n xs).size ≤ 32 * W := by
  cases xs with
  | nil => exact h
  | cons y ys =>
    simp only [Mem.write]
    split_ifs
    · exact h
    · exact h
    · exact ceil32_le_W hx

theorem memExtSize_W {s i n W : Nat} (h : s ≤ 32 * W) (hx : i + n ≤ 32 * W) :
    memExtSize s i n ≤ 32 * W := by
  unfold memExtSize
  split
  · exact h
  · rw [ceilDiv_eq, ceilDiv_eq, Nat.max_def]
    split <;> omega

/-- Proves that a memory window ends at or below `32 * W`. -/
syntax "awtac" : tactic

macro_rules
  | `(tactic| awtac) => `(tactic| first
      | with_reducible assumption
      | ((try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, B256.toNat_sub,
           SlhCount.mask32_toNat, SlhCount.b256_toNat_shl, Jaune.Nat.lo, Nat.shiftLeft_eq,
           maskE0_toNat, litToNat, Nat.reducePow, Nat.mod_eq_of_lt])
         omega))

/-! ## Frame invariants -/

/-- Two frames with the same world state, accessed accounts, accessed storage keys and return
data. -/
def Same (a b : Devm) : Prop :=
  a.state = b.state ∧ a.accessedAddresses = b.accessedAddresses ∧
    a.accessedStorageKeys = b.accessedStorageKeys ∧ a.returnData = b.returnData

/-- A frame invariant a walk can carry: closed under `Same`. -/
def Inv (I : Devm → Prop) : Prop := ∀ a b, Same a b → I a → I b

theorem same_St (b : Devm) (S : List B256) (M : Mem) (G : Nat) : Same b (St b S M G) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem inv_true : Inv fun _ => True := fun _ _ _ h => h

/-- `Ready` and the verifier's code at `A`: the frame the account's verifier call needs. -/
def VReady (A : Adr) (d : Devm) : Prop := Ready d ∧ d.getCode A = SlhCap.code

theorem inv_vready (A : Adr) : Inv (VReady A) := by
  rintro a b ⟨hs, ha, -, -⟩ ⟨hr, hc⟩
  exact ⟨ready_of_rel hs ha hr, (getCode_eq_of_state_eq hs A).symm.trans hc⟩

/-! ## Code the walk carries

The account's calls to the token and the TaskBoard are charged under hypotheses about the code each
callee runs, so the walk carries the code at a list of addresses from the frame's entry to each call
(`CodesAt`).  Every step keeps the code of an account that has some: only `CREATE` installs code,
and only at a fresh account. -/

/-- The world's code at each address of `K` is as `K` says. -/
def CodesAt (K : List (Adr × ByteArray)) (s : State) : Prop := ∀ p ∈ K, s.getCode p.1 = p.2

/-- Every code `K` names is nonempty. -/
def NonEmptyK (K : List (Adr × ByteArray)) : Prop := ∀ p ∈ K, p.2.toList ≠ []

/-- A call frame keeps every nonempty code. -/
def CodeKeep (a b : Devm) : Prop := ∀ x, (a.getCode x).toList ≠ [] → b.getCode x = a.getCode x

/-- Every step keeps the code of an account whose code is nonempty (only `CREATE` installs code,
at a fresh account). -/
theorem codeKeep_run {sevm : Sevm} {pre post : Devm} {n : Ninst} (run : Ninst.Run sevm pre n post) :
    CodeKeep pre post := by
  intro a nonempty
  obtain ⟨xl, filled, pc, steps⟩ := run
  have slotCode : Xlot.Rel Devm.CodePreserve xl := by
    rcases xl with _ | ⟨evm, raw⟩
    · trivial
    · obtain ⟨childRun⟩ := filled
      cases raw <;> exact Exec.preserves_getCode childRun
  exact Ninst.codePreserve_effectRec n slotCode steps a nonempty

theorem codesAt_keep {K : List (Adr × ByteArray)} {a b : Devm} (hK : NonEmptyK K)
    (ha : CodesAt K a.state) (h : CodeKeep a b) : CodesAt K b.state := by
  intro p hp
  have hc : a.getCode p.1 = p.2 := ha p hp
  have := h p.1 (by rw [hc]; exact hK p hp)
  exact this.trans hc

theorem inv_codes (K : List (Adr × ByteArray)) : Inv fun d => CodesAt K d.state := by
  intro a b h ha p hp
  rw [← h.1]
  exact ha p hp


/-- Two invariants together. -/
theorem inv_and {I J : Devm → Prop} (hI : Inv I) (hJ : Inv J) : Inv fun d => I d ∧ J d :=
  fun a b h hab => ⟨hI a b h hab.1, hJ a b h hab.2⟩

section Steps

variable {Q : Devm → Ninst → Prop} {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f g : SFunc} {o : Outcome}
  {img : Bytes} {W : Nat} {I : Devm → Prop}

theorem same_popBurnBy {c : Nat} {ws : List B256} {a b : Devm} (h : Devm.PopBurnBy ws c a b) :
    Same a b := ⟨h.state, h.accessedAddresses, h.accessedStorageKeys, h.returnData⟩

theorem same_burnBy {c : Nat} {a b : Devm} (h : Devm.BurnBy c a b) : Same a b :=
  ⟨h.state, h.accessedAddresses, h.accessedStorageKeys, h.returnData⟩

/-- A step whose inversion keeps the base and the memory. -/
theorem as_of {n : Ninst} {S' : List B256} {c : Nat} (hIs : Inv I) (hI : I d)
    (hm : AMem W d.memory img) (run : RunXQ Q fs sevm d (.next n f) o)
    (h : ∀ {d'}, Ninst.Run sevm d n d' → adj d = adj d' + c ∧ ∃ G', d' = St d S' d.memory G') :
    ∃ d', d'.stack = S' ∧ adj d = adj d' + c ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h1, run'⟩ := rxq_next run
  obtain ⟨hc, G', rfl⟩ := h h1
  exact ⟨_, rfl, hc, hIs _ _ (same_St _ _ _ _) hI, hm, run'⟩

theorem as_pushn {b : UInt8} {bs : Bytes} {le : (b :: bs).length ≤ 32}
    (run : RunXQ Q fs sevm d (.next (.push (b :: bs) le) f) o) (hs : d.stack = S) (hIs : Inv I)
    (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = Bytes.toB256 (b :: bs) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_push h
    simp only [reduceCtorEq, ↓reduceIte] at hc
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_push h⟩

theorem as_push0 {le : ([] : Bytes).length ≤ 32} (run : RunXQ Q fs sevm d (.next (.push [] le) f) o)
    (hs : d.stack = S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = Bytes.toB256 [] :: S ∧ adj d = adj d' + 2 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_push h
    simp only [↓reduceIte] at hc
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_push h⟩

theorem as_dup {k : Fin 16} {w : B256} (run : RunXQ Q fs sevm d (.next (.reg (.dup k)) f) o)
    (hs : d.stack = S) (hget : S[k.val]? = some w) (hIs : Inv I) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d', d'.stack = w :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_dup h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_dup hget h⟩

theorem as_swap {k : Fin 16} {S' : List B256} (run : RunXQ Q fs sevm d (.next (.reg (.swap k)) f) o)
    (hs : d.stack = S) (hsw : Jaune.List.swap S k.val = some S') (hIs : Inv I) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d', d'.stack = S' ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_swap h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_swap hsw h⟩

/-- The binary operations whose inversion names the result. -/
theorem as_add {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .add) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (x + y) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_add h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_add h⟩

theorem as_sub {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .sub) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (x - y) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_sub h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_sub h⟩

theorem as_mul {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .mul) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (x * y) :: S ∧ adj d = adj d' + 5 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_mul h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_mul h⟩

theorem as_div {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .div) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (x / y) :: S ∧ adj d = adj d' + 5 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_div h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_div h⟩

theorem as_and {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .and) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (x &&& y) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_and h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_and h⟩

theorem as_or {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .or) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (x ||| y) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_or h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_or h⟩

theorem as_xor {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .xor) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (x ^^^ y) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_xor h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_xor h⟩

theorem as_shl {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .shl) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (y <<< x.toNat) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_shl h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_shl h⟩

theorem as_shr {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .shr) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (y >>> x.toNat) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_shr h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_shr h⟩

theorem as_lt {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .lt) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = B256.ltCheck x y :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_lt h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_lt h⟩

theorem as_gt {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .gt) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = B256.gtCheck x y :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_gt h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_gt h⟩

theorem as_eq {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .eq) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = B256.eqCheck x y :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_eq h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_eq h⟩

/-- `SLT`, its value forgotten. -/
theorem as_slt {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .slt) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d' z, d'.stack = z :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := cost_slt h
  rw [St.self hs rfl] at h
  obtain ⟨z, G', rfl⟩ := ri_slt h
  exact ⟨_, z, rfl, hc, hIs _ _ (same_St _ _ _ _) hI, hm, run'⟩

theorem cost_sgt {d' : Devm} (h : Ninst.Run sevm d (.reg .sgt) d') : adj d = adj d' + 3 :=
  cost_bin h fun _ r => r

theorem ri_sgt' {b d' : Devm} {M : Mem} {G : Nat} {x y : B256}
    (h : Ninst.Run sevm (St b (x :: y :: S) M G) (.reg .sgt) d') :
    ∃ z G', d' = St b (z :: S) M G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  obtain ⟨G', e⟩ := St.of_diff (Devm.diffBurn_of_applyBinary run)
  exact ⟨_, G', e⟩

/-- `SGT`, its value forgotten. -/
theorem as_sgt {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .sgt) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d' z, d'.stack = z :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := cost_sgt h
  rw [St.self hs rfl] at h
  obtain ⟨z, G', rfl⟩ := ri_sgt' h
  exact ⟨_, z, rfl, hc, hIs _ _ (same_St _ _ _ _) hI, hm, run'⟩

theorem as_iszero {x : B256} (run : RunXQ Q fs sevm d (.next (.reg .iszero) f) o)
    (hs : d.stack = x :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = B256.eqCheck x 0 :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_iszero h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_iszero h⟩

theorem as_not {x : B256} (run : RunXQ Q fs sevm d (.next (.reg .not) f) o)
    (hs : d.stack = x :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = (~~~ x) :: S ∧ adj d = adj d' + 3 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_not h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_not h⟩

theorem as_pop {x : B256} (run : RunXQ Q fs sevm d (.next (.reg .pop) f) o)
    (hs : d.stack = x :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 2 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_pop h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_pop h⟩

theorem as_calldataload {x : B256} (run : RunXQ Q fs sevm d (.next (.reg .calldataload) f) o)
    (hs : d.stack = x :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = Sevm.dataWord sevm x :: S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_calldataload h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_calldataload h⟩

theorem as_calldatasize (run : RunXQ Q fs sevm d (.next (.reg .calldatasize) f) o)
    (hs : d.stack = S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = sevm.data.length.toB256 :: S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_calldatasize h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_calldatasize h⟩

theorem as_callvalue (run : RunXQ Q fs sevm d (.next (.reg .callvalue) f) o)
    (hs : d.stack = S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = sevm.value :: S ∧ adj d = adj d' + 2 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_callvalue h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_callvalue h⟩

theorem as_returndatasize (run : RunXQ Q fs sevm d (.next (.reg .returndatasize) f) o)
    (hs : d.stack = S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = d.returnData.length.toB256 :: S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_returndatasize h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_returndatasize h⟩

theorem as_gas (run : RunXQ Q fs sevm d (.next (.reg .gas) f) o)
    (hs : d.stack = S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + 2 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := cost_gas h
  rw [St.self hs rfl] at h
  obtain ⟨w, G', rfl⟩ := ri_gas h
  exact ⟨_, w, rfl, hc, hIs _ _ (same_St _ _ _ _) hI, hm, run'⟩

theorem as_address (run : RunXQ Q fs sevm d (.next (.reg .address) f) o)
    (hs : d.stack = S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = sevm.currentTarget.toB256 :: S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_address h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_address h⟩

theorem as_timestamp (run : RunXQ Q fs sevm d (.next (.reg .timestamp) f) o)
    (hs : d.stack = S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = sevm.benvStat.time :: S ∧ adj d = adj d' + 2 ∧ I d' ∧
      AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o :=
  as_of hIs hI hm run fun h => by
    have hc := cost_timestamp h
    rw [St.self hs rfl] at h
    exact ⟨hc, ri_timestamp h⟩

/-! ## Memory steps -/

theorem as_mload {x : B256} (run : RunXQ Q fs sevm d (.next (.reg .mload) f) o)
    (hs : d.stack = x :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hz : x.toNat + 32 ≤ 32 * W := by awtac) :
    ∃ d', d'.stack = Bytes.toB256 (img.sliceD x.toNat 32 0) :: S ∧ adj d = adj d' + 3 ∧
      I d' ∧ AMem W d'.memory img ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := cost_mload h
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_mload h
  refine ⟨_, ?_, hc, hIs _ _ (same_St _ _ _ _) hI, ⟨Mem.Reads.extend hm.1 _ _,
    Mem.Wf.extend hm.2.1 _ _, memExtSize_W (i := x.toNat) (n := 32) hm.2.2 hz⟩, run'⟩
  rw [Mem.Reads.read hm.1]
  rfl

theorem as_mstore {x y : B256} (run : RunXQ Q fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hz : x.toNat + 32 ≤ 32 * W := by awtac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 3 ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img x.toNat y.toBytes) ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := cost_mstore h
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_mstore h
  exact ⟨_, rfl, hc, hIs _ _ (same_St _ _ _ _) hI,
    ⟨Mem.Reads.write hm.2.1 hm.1 x.toNat y.toBytes, Mem.Wf.write hm.2.1 x.toNat y.toBytes,
      Mem.size_write_W (n := x.toNat) (xs := y.toBytes) hm.2.2
        (by rw [B256.length_toBytes]; exact hz)⟩, run'⟩

theorem as_calldatacopy {x y z : B256} (run : RunXQ Q fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img)
    (hz : x.toNat + z.toNat ≤ 32 * W := by awtac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ I d' ∧
      AMem W d'.memory (Bytes.writeAt img x.toNat (sevm.data.sliceD y.toNat z.toNat 0)) ∧
      RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rxq_next run
  have hc := cost_calldatacopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_calldatacopy h
  exact ⟨_, rfl, hc, hIs _ _ (same_St _ _ _ _) hI, ⟨Mem.Reads.write hm.2.1 hm.1 _ _,
    Mem.Wf.write hm.2.1 _ _, Mem.size_write_W (n := x.toNat)
      (xs := sevm.data.sliceD y.toNat z.toNat 0) hm.2.2 (by rw [sliceD_length']; exact hz)⟩,
    run'⟩

/-! ## Control steps -/

theorem an_dest (run : RunXQ Q fs sevm d (.dest f) o) (hs : d.stack = S) (hIs : Inv I) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 1 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o := by
  cases run with
  | dest h k =>
    have e : d.stack = _ := h.stack
    have em : d.memory = _ := h.memory
    exact ⟨_, e.symm.trans hs, adj_burnBy h, hIs _ _ (same_burnBy h) hI, em ▸ hm, k⟩

theorem an_jump {t : B256} {k : Nat} (hk : fs[k]? = some g) (run : RunXQ Q fs sevm d (.jump k) o)
    (hs : d.stack = t :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 8 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' g o := by
  cases run with
  | jump _ hk' pop k =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    exact ⟨_, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      hIs _ _ (same_popBurnBy pop) hI, em ▸ hm, k⟩

theorem an_branch {t w : B256} (run : RunXQ Q fs sevm d (.branch f g) o)
    (hs : d.stack = t :: w :: S) (hIs : Inv I) (hI : I d) (hm : AMem W d.memory img) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
        RunXQ Q fs sevm d' g o) := by
  cases run with
  | zero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inl ⟨hw, _, hs', adj_popBurnBy pop, hIs _ _ (same_popBurnBy pop) hI, em ▸ hm, k⟩
  | succ _ _ hnz pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, hIs _ _ (same_popBurnBy pop) hI,
      em ▸ hm, k⟩

theorem an_branchTo {t w : B256} {k : Nat} (hk : fs[k]? = some g)
    (run : RunXQ Q fs sevm d (.branchTo f k) o) (hs : d.stack = t :: w :: S) (hIs : Inv I)
    (hI : I d) (hm : AMem W d.memory img) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
      RunXQ Q fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ I d' ∧ AMem W d'.memory img ∧
        RunXQ Q fs sevm d' g o) := by
  cases run with
  | toZero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inl ⟨hw, _, hs', adj_popBurnBy pop, hIs _ _ (same_popBurnBy pop) hI, em ▸ hm, k⟩
  | toSucc _ _ hnz hk' pop k =>
    rw [hk] at hk'
    cases hk'
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, hIs _ _ (same_popBurnBy pop) hI,
      em ▸ hm, k⟩

/-- An internal call whose callee, from the state the jump leaves, returns meeting `P`. -/
theorem an_call {t : B256} {k : Nat} {P : Devm → Devm → Prop} (hk : fs[k]? = some g)
    (run : RunXQ Q fs sevm d (.callNext k f) o) (hs : d.stack = t :: S) (hIs : Inv I) (hI : I d)
    (hm : AMem W d.memory img)
    (spec : ∀ {d₁ : Devm} {o' : Outcome}, d₁.stack = S → I d₁ → AMem W d₁.memory img →
      RunXQ Q fs sevm d₁ g o' → ∃ D, o' = .returned D ∧ P d₁ D) :
    ∃ d₁ D, adj d = adj d₁ + 8 ∧ P d₁ D ∧ RunXQ Q fs sevm D f o := by
  cases run with
  | callHalt _ hk' pop r =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    obtain ⟨D', hD, -⟩ := spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (hIs _ _ (same_popBurnBy pop) hI) (em ▸ hm) r
    cases hD
  | callRet _ hk' pop r k =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    obtain ⟨D', hD, hP⟩ := spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (hIs _ _ (same_popBurnBy pop) hI) (em ▸ hm) r
    injection hD with hD
    subst hD
    exact ⟨_, _, adj_popBurnBy pop, hP, k⟩

theorem an_ret {t : B256} (run : RunXQ Q fs sevm d .ret o) (hs : d.stack = t :: S) (hIs : Inv I)
    (hI : I d) (hm : AMem W d.memory img) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d = adj D + 8 ∧ I D ∧ AMem W D.memory img := by
  cases run with
  | ret _ pop =>
    have em : d.memory = _ := pop.memory
    exact ⟨_, rfl, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      hIs _ _ (same_popBurnBy pop) hI, em ▸ hm⟩

/-! ## Dead paths

A path that can only end in `REVERT` has no successful run; nothing about its states matters. -/

theorem rx_next' {n : Ninst} (run : RunXQ Q fs sevm d (.next n f) o) : ∃ d', RunXQ Q fs sevm d' f o := by
  cases run with
  | next _ _ k => exact ⟨_, k⟩

theorem rx_dest' (run : RunXQ Q fs sevm d (.dest f) o) : ∃ d', RunXQ Q fs sevm d' f o := by
  cases run with
  | dest _ k => exact ⟨_, k⟩

theorem rx_jump' {k : Nat} (hk : fs[k]? = some g) (run : RunXQ Q fs sevm d (.jump k) o) :
    ∃ d', RunXQ Q fs sevm d' g o := by
  cases run with
  | jump _ hk' _ k =>
    rw [hk] at hk'
    cases hk'
    exact ⟨_, k⟩

theorem rx_revert (run : RunXQ Q fs sevm d (.last .revert) o) : False := xnq_revert run

/-! ## Stack-only steps

For a stretch where nothing is known about memory (after a call whose flag is zero), the stack
alone decides which way a branch goes. -/

theorem ks_of {n : Ninst} {S' : List B256} (run : RunXQ Q fs sevm d (.next n f) o)
    (h : ∀ {d'}, Ninst.Run sevm d n d' → d'.stack = S') :
    ∃ d', d'.stack = S' ∧ RunXQ Q fs sevm d' f o := by
  obtain ⟨d', h1, run'⟩ := rxq_next run
  exact ⟨d', h h1, run'⟩

theorem ks_swap {k : Fin 16} {S' : List B256} (run : RunXQ Q fs sevm d (.next (.reg (.swap k)) f) o)
    (hs : d.stack = S) (hsw : Jaune.List.swap S k.val = some S') :
    ∃ d', d'.stack = S' ∧ RunXQ Q fs sevm d' f o :=
  ks_of run fun h => by
    rw [St.self hs rfl] at h
    obtain ⟨_, rfl⟩ := ri_swap hsw h
    rfl

theorem ks_dup {k : Fin 16} {w : B256} (run : RunXQ Q fs sevm d (.next (.reg (.dup k)) f) o)
    (hs : d.stack = S) (hget : S[k.val]? = some w) :
    ∃ d', d'.stack = w :: S ∧ RunXQ Q fs sevm d' f o :=
  ks_of run fun h => by
    rw [St.self hs rfl] at h
    obtain ⟨_, rfl⟩ := ri_dup hget h
    rfl

theorem ks_iszero {x : B256} (run : RunXQ Q fs sevm d (.next (.reg .iszero) f) o)
    (hs : d.stack = x :: S) :
    ∃ d', d'.stack = B256.eqCheck x 0 :: S ∧ RunXQ Q fs sevm d' f o :=
  ks_of run fun h => by
    rw [St.self hs rfl] at h
    obtain ⟨_, rfl⟩ := ri_iszero h
    rfl

theorem ks_push {xs : Bytes} {le : xs.length ≤ 32} (run : RunXQ Q fs sevm d (.next (.push xs le) f) o)
    (hs : d.stack = S) :
    ∃ d', d'.stack = xs.toB256 :: S ∧ RunXQ Q fs sevm d' f o :=
  ks_of run fun h => by
    rw [St.self hs rfl] at h
    obtain ⟨_, rfl⟩ := ri_push h
    rfl

theorem kn_branch {t w : B256} (run : RunXQ Q fs sevm d (.branch f g) o)
    (hs : d.stack = t :: w :: S) :
    (w = 0 ∧ ∃ d', RunXQ Q fs sevm d' f o) ∨ (w ≠ 0 ∧ ∃ d', RunXQ Q fs sevm d' g o) := by
  cases run with
  | zero _ pop k =>
    obtain ⟨hw, -⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    exact .inl ⟨hw, _, k⟩
  | succ _ _ hnz pop k =>
    obtain ⟨hw, -⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    exact .inr ⟨hw ▸ hnz, _, k⟩

end Steps

/-! ## Tactics -/

set_option hygiene false in
/-- One stack, memory-read or control-free step of the account's walk; the running charge `hg`
grows by the step's charge `hc`. -/
macro "astep0" : tactic => `(tactic| first
  | (have h' := as_pushn run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_push0 run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_dup run hs rfl hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_swap run hs rfl hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin
     dsimp only [Fin.val, List.set] at hs)
  | (have h' := an_dest run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_add run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_sub run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_mul run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_div run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_and run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_or run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_xor run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_shl run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_shr run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_lt run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_gt run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_eq run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_slt run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, _, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_sgt run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, _, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_iszero run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_not run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_pop run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_calldataload run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_calldatasize run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_callvalue run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_returndatasize run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_gas run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, _, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_address run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_timestamp run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_mload run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option hygiene false in
/-- A store, keeping only the memory bound and the image it lays. -/
macro "astore" : tactic => `(tactic| first
  | (have h' := as_mstore run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin)
  | (have h' := as_calldatacopy run hs hIs hI hm
     clear run hs hI hm; obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

/-- Walk stack and memory-read steps. -/
macro "awalk" : tactic => `(tactic| repeat astep0)

set_option hygiene false in
macro "ajump" : tactic => `(tactic| (
  have h' := an_jump rfl run hs hIs hI hm
  clear run hs hI hm
  obtain ⟨d, hs, hc, hI, hm, run⟩ := h'; xfin))

set_option hygiene false in
macro "abranch" : tactic => `(tactic| (
  have h' := an_branch run hs hIs hI hm
  clear run hs hI hm
  rcases h' with ⟨hw, d, hs, hc, hI, hm, run⟩ | ⟨hw, d, hs, hc, hI, hm, run⟩ <;> xfin))

set_option hygiene false in
macro "abranchTo" : tactic => `(tactic| (
  have h' := an_branchTo rfl run hs hIs hI hm
  clear run hs hI hm
  rcases h' with ⟨hw, d, hs, hc, hI, hm, run⟩ | ⟨hw, d, hs, hc, hI, hm, run⟩ <;> xfin))

set_option hygiene false in
macro "aret" : tactic => `(tactic| (
  have h' := an_ret run hs hIs hI hm
  clear run hs hI hm
  obtain ⟨D, rfl, hD, hc, hI, hm⟩ := h'; xfin))

set_option hygiene false in
/-- One stack-only step. -/
macro "kstep" : tactic => `(tactic| first
  | (obtain ⟨d, hs, run⟩ := ks_push run hs)
  | (obtain ⟨d, hs, run⟩ := ks_dup run hs rfl)
  | (obtain ⟨d, hs, run⟩ := ks_swap run hs rfl
     dsimp only [Fin.val, List.set] at hs)
  | (obtain ⟨d, hs, run⟩ := ks_iszero run hs))

set_option hygiene false in
/-- A path that can only revert: no successful run takes it. -/
macro "adead" : tactic => `(tactic| (
  repeat (first
    | (obtain ⟨_, run⟩ := rx_next' run)
    | (obtain ⟨_, run⟩ := rx_dest' run)
    | (obtain ⟨_, run⟩ := rx_jump' rfl run))
  exact (rx_revert run).elim))

end Blanc.Lift.BrainChain.SlhAcct
