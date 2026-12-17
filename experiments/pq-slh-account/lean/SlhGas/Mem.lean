import Blanc.Lift.BrainChain.SlhGas.Kit
import Blanc.Lift.BrainChain.SlhCount.Chain
import Blanc.Lift.BrainChain.SlhCount.Lengths

/-!
# Walks that carry memory

The walk of `Kit.lean` forgets memory.  Here a walk carries the memory as a byte image
(`MemOk`, `ImgWord`), reads loads off it and lays stores over it, so a callee's effect on its
caller's memory can be stated.  A frame (`Keep`, `Fr`) is the part of the image a stretch of code
leaves alone: every store of a frame walk (`fstep`) must lie at or above the frame's bound, which
`addr_tac` proves from the address on the stack.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm}

/-! ## Memory-carrying steps

`_hash` reads its message length from memory after laying the 80 round constants above the free
pointer.  The walk below carries the memory as a byte image (`Mem.Reads`, `Mem.Wf`) and one word
fact across those stores. -/

/-- The image's 32-byte word at `o` is `w`. -/
def ImgWord (img : Bytes) (o : Nat) (w : B256) : Prop := img.sliceD o 32 0 = w.toBytes

theorem ImgWord.read {img : Bytes} {o : Nat} {w : B256} (h : ImgWord img o w) :
    Bytes.toB256 (img.sliceD o 32 0) = w := by
  rw [h]
  exact B256.toB256_toBytes w

theorem ImgWord.write_other {img xs : Bytes} {o n : Nat} {w : B256} (h : ImgWord img o w)
    (hd : o + 32 ≤ n) : ImgWord (Bytes.writeAt img n xs) o w := by
  unfold ImgWord at h ⊢
  rw [Bytes.sliceD_writeAt_before _ _ _ _ _ hd, h]

theorem ImgWord.write_below {img xs : Bytes} {o n : Nat} {w : B256} (h : ImgWord img o w)
    (hd : n + xs.length ≤ o) : ImgWord (Bytes.writeAt img n xs) o w := by
  unfold ImgWord at h ⊢
  rw [Bytes.sliceD_writeAt_after _ _ _ _ _ hd, h]

theorem ImgWord.write_self (img : Bytes) (o : Nat) (w : B256) :
    ImgWord (Bytes.writeAt img o w.toBytes) o w := by
  unfold ImgWord
  rw [show (32 : Nat) = w.toBytes.length from (B256.length_toBytes w).symm, Bytes.sliceD_writeAt]

/-! ## The memory bound

Every walk keeps the memory size at or below `memCap`.  A step that touches memory has to show
that the window it touches ends at or below `memCap`; `ztac` proves that from the address on the
stack and the bound on the frame's base pointer in context. -/

/-- The bound every walk keeps the memory size at or below: 32 KiB.  It is notation for the
literal, so `omega` reads it. -/
notation "memCap" => (32768 : Nat)

/-- The memory reads as the image `img`, is well formed, and is at most `memCap` bytes. -/
def MemOk (M : Mem) (img : Bytes) : Prop := Mem.Reads M img ∧ Mem.Wf M ∧ M.size ≤ memCap

/-- The free-pointer word survives a write at or above 0x60; `MemOk` names the write. -/
theorem ImgWord.of_writeAt {M : Mem} {img xs : Bytes} {n : Nat} {w : B256}
    (_hm : MemOk M (Bytes.writeAt img n xs)) (hF : ImgWord img 0x40 w) (hn : 0x60 ≤ n) :
    ImgWord (Bytes.writeAt img n xs) 0x40 w :=
  hF.write_other (by omega)

theorem ImgWord.congr {img : Bytes} {o o' : Nat} {w : B256} (h : ImgWord img o w) (ho : o = o') :
    ImgWord img o' w := ho ▸ h

/-- A word read at `x + c`, known at `x + c`. -/
theorem ImgWord.read_rc {img : Bytes} {o : Nat} {w : B256} (x c : B256) (h : ImgWord img o w)
    (ho : x.toNat + c.toNat = o) (hx : o < 2 ^ 64) :
    Bytes.toB256 (img.sliceD (x + c).toNat 32 0) = w := by
  rw [SlhCount.toNat_add_small (by omega), ho]
  exact ImgWord.read h

/-- A word read at `c + x`, known at `x + c`. -/
theorem ImgWord.read_lc {img : Bytes} {o : Nat} {w : B256} (x c : B256) (h : ImgWord img o w)
    (ho : x.toNat + c.toNat = o) (hx : o < 2 ^ 64) :
    Bytes.toB256 (img.sliceD (c + x).toNat 32 0) = w := by
  rw [SlhCount.toNat_add_small (by omega), Nat.add_comm, ho]
  exact ImgWord.read h

set_option hygiene false in
/-- Reads `hashes.prefix`, the word at `hsh + 0x20`, off the stack from a fact `h` about it. -/
macro "strw " h:term : tactic => `(tactic| first
  | rw [ImgWord.read_rc hsh (Bytes.toB256 [32]) $h (by simp only [litToNat]) (by omega)] at hs
  | rw [ImgWord.read_lc hsh (Bytes.toB256 [32]) $h (by simp only [litToNat]) (by omega)] at hs)

theorem ceil32_le_cap {n : Nat} (h : n ≤ memCap) : ceil32 n ≤ memCap := by
  unfold ceil32
  split <;> omega

/-- A write whose window ends at or below `memCap` keeps the size at or below it. -/
theorem Mem.size_write_cap {μ : Mem} {n : Nat} {xs : Bytes} (h : μ.size ≤ memCap)
    (hx : n + xs.length ≤ memCap) : (μ.write n xs).size ≤ memCap := by
  cases xs with
  | nil => exact h
  | cons y ys =>
    simp only [Mem.write]
    split_ifs
    · exact h
    · exact h
    · exact ceil32_le_cap hx

/-- An expansion over a window ending at or below `memCap` keeps the size at or below it. -/
theorem memExtSize_cap {s i n : Nat} (h : s ≤ memCap) (hx : i + n ≤ memCap) :
    memExtSize s i n ≤ memCap := by
  unfold memExtSize
  split
  · exact h
  · rw [ceilDiv_eq, ceilDiv_eq, Nat.max_def]
    split <;> omega

theorem sliceD_length' (xs : Bytes) (m n : Nat) : (xs.sliceD m n 0).length = n :=
  List.takeD_length _ _ _

/-- The low five bits cleared. -/
theorem maskE0_toNat (x : B256) : (x &&& Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 224]).toNat = x.toNat / 32 * 32 := by
  rw [B256.toNat_and, show (Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 224]).toNat = 2 ^ 256 - 32 by decide]
  have ha := B256.toNat_lt x
  generalize x.toNat = a at ha ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show a / 32 * 32 = (a >>> 5) <<< 5 by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,
    show 2 ^ 256 - 32 = (2 ^ 251 - 1) <<< 5 by rw [Nat.shiftLeft_eq]; norm_num,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h5 : 5 ≤ i
  · by_cases h256 : i < 256
    · simp [h5, show i - 5 < 251 by omega, show 5 + (i - 5) = i by omega]
    · have : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h5, this, show ¬ i - 5 < 251 by omega, show 5 + (i - 5) = i by omega]
  · simp [h5]

open _root_.Lean _root_.Lean.Meta _root_.Lean.Meta.Simp in
/-- Evaluates `(Bytes.toB256 l).toNat` for a literal byte list `l`; the kernel checks the value
by `decide`. -/
simproc litToNat (B256.toNat (Bytes.toB256 _)) := fun e => do
  unless e.isApp && e.appArg!.isApp do return .continue
  let l := e.appArg!.appArg!
  let some (_, xs) := l.listLit? | return .continue
  if xs.length > 32 then return .continue
  let mut n : Nat := 0
  for x in xs do
    unless x.isAppOfArity ``OfNat.ofNat 3 do return .continue
    let some k := (x.getArg! 1).rawNatLit? | return .continue
    if k ≥ 256 then return .continue
    n := n * 256 + k
  let rhs := mkNatLit n
  let pf ← mkDecideProof (← mkEq e rhs)
  return .done { expr := rhs, proof? := some pf }

/-- Proves that a memory window ends at or below `memCap`. -/
syntax "ztac" : tactic

macro_rules
  | `(tactic| ztac) => `(tactic| first
      | with_reducible assumption
      | ((try simp (disch := omega) only [B256.toNat_add, B256.toNat_mul, B256.toNat_sub,
           SlhCount.mask32_toNat, SlhCount.b256_toNat_shl, Jaune.Nat.lo, Nat.shiftLeft_eq,
           maskE0_toNat, litToNat, Nat.reducePow, Nat.mod_eq_of_lt])
         omega))

section MemSteps

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}

theorem ys_push {xs : Bytes} {le : xs.length ≤ 32} (run : RunX fs sevm d (.next (.push xs le) f) o)
    (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = xs.toB256 :: S ∧ adj d = adj d' + (if xs = [] then 2 else 3) ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_push h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_push h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_dup {k : Fin 16} {w : B256} (run : RunX fs sevm d (.next (.reg (.dup k)) f) o)
    (hs : d.stack = S) (hget : S[k.val]? = some w) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = w :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_dup h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_dup hget h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_swap {k : Fin 16} {S' : List B256} (run : RunX fs sevm d (.next (.reg (.swap k)) f) o)
    (hs : d.stack = S) (hsw : Jaune.List.swap S k.val = some S') (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = S' ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_swap h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_swap hsw h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_add {x y : B256} (run : RunX fs sevm d (.next (.reg .add) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (x + y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_add h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_add h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_sub {x y : B256} (run : RunX fs sevm d (.next (.reg .sub) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (x - y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_sub h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_sub h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_mul {x y : B256} (run : RunX fs sevm d (.next (.reg .mul) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (x * y) :: S ∧ adj d = adj d' + 5 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mul h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_mul h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_div {x y : B256} (run : RunX fs sevm d (.next (.reg .div) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (x / y) :: S ∧ adj d = adj d' + 5 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_div h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_div h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_and {x y : B256} (run : RunX fs sevm d (.next (.reg .and) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (x &&& y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_and h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_and h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_or {x y : B256} (run : RunX fs sevm d (.next (.reg .or) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (x ||| y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_or h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_or h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_xor {x y : B256} (run : RunX fs sevm d (.next (.reg .xor) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (x ^^^ y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_xor h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_xor h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_shl {x y : B256} (run : RunX fs sevm d (.next (.reg .shl) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (y <<< x.toNat) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_shl h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_shl h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_shr {x y : B256} (run : RunX fs sevm d (.next (.reg .shr) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (y >>> x.toNat) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_shr h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_shr h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_lt {x y : B256} (run : RunX fs sevm d (.next (.reg .lt) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = B256.ltCheck x y :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_lt h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_lt h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_gt {x y : B256} (run : RunX fs sevm d (.next (.reg .gt) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = B256.gtCheck x y :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_gt h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_gt h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_eq {x y : B256} (run : RunX fs sevm d (.next (.reg .eq) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = B256.eqCheck x y :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_eq h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_eq h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_iszero {x : B256} (run : RunX fs sevm d (.next (.reg .iszero) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = B256.eqCheck x 0 :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_iszero h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_iszero h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_not {x : B256} (run : RunX fs sevm d (.next (.reg .not) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = (~~~ x) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_not h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_not h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_pop {x : B256} (run : RunX fs sevm d (.next (.reg .pop) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_pop h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_pop h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_gas  (run : RunX fs sevm d (.next (.reg .gas) f) o)
    (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_gas h
  rw [St.self hs rfl] at h
  obtain ⟨_, _, rfl⟩ := ri_gas h
  exact ⟨_, _, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_returndatasize  (run : RunX fs sevm d (.next (.reg .returndatasize) f) o)
    (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_returndatasize h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_returndatasize h
  exact ⟨_, _, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_push0 {le : ([] : Bytes).length ≤ 32} (run : RunX fs sevm d (.next (.push [] le) f) o)
    (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = Bytes.toB256 [] :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', e, hc, hr', hm', run'⟩ := ys_push run hs hr hm
  exact ⟨d', e, by simpa only [↓reduceIte] using hc, hr', hm', run'⟩

theorem ys_pushn {b : UInt8} {bs : Bytes} {le : (b :: bs).length ≤ 32}
    (run : RunX fs sevm d (.next (.push (b :: bs) le) f) o) (hs : d.stack = S) (hr : Ready d)
    (hm : MemOk d.memory img) :
    ∃ d', d'.stack = Bytes.toB256 (b :: bs) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧
      MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', e, hc, hr', hm', run'⟩ := ys_push run hs hr hm
  simp only [reduceCtorEq, ↓reduceIte] at hc
  exact ⟨d', e, hc, hr', hm', run'⟩

theorem yn_dest (run : RunX fs sevm d (.dest f) o) (hs : d.stack = S) (hr : Ready d)
    (hm : MemOk d.memory img) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 1 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o := by
  cases run with
  | dest h k =>
    have e : d.stack = _ := h.stack
    have em : d.memory = _ := h.memory
    exact ⟨_, e.symm.trans hs, adj_burnBy h, ready_burnBy h hr, em ▸ hm, k⟩

/-- A load reads the image. -/
theorem ys_mload {x : B256} (run : RunX fs sevm d (.next (.reg .mload) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d', d'.stack = Bytes.toB256 (img.sliceD x.toNat 32 0) :: S ∧ adj d = adj d' + 3 ∧
      Ready d' ∧ MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mload h
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_mload h
  refine ⟨_, ?_, hc, ready_St hr, ⟨Mem.Reads.extend hm.1 _ _, Mem.Wf.extend hm.2.1 _ _,
    memExtSize_cap (i := x.toNat) (n := 32) hm.2.2 hz⟩, run'⟩
  rw [Mem.Reads.read hm.1]
  rfl

/-- A store at or above `m + 32` keeps the word at `m`. -/
theorem zs_mstore {x y w : B256} {m : Nat} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img) (hw : ImgWord img m w)
    (hd : m + 32 ≤ x.toNat) (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' m w ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mstore h
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_mstore h
  exact ⟨_, Bytes.writeAt img x.toNat y.toBytes, rfl, hc, ready_St hr,
    ⟨Mem.Reads.write hm.2.1 hm.1 x.toNat y.toBytes, Mem.Wf.write hm.2.1 x.toNat y.toBytes,
      Mem.size_write_cap (n := x.toNat) (xs := y.toBytes) hm.2.2 (by rw [B256.length_toBytes]; exact hz)⟩,
    ImgWord.write_other hw hd, run'⟩

theorem ys_calldatasize (run : RunX fs sevm d (.next (.reg .calldatasize) f) o)
    (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = sevm.data.length.toB256 :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧
      MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_calldatasize h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_calldatasize h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

/-- A store lays its word over the image. -/
theorem ys_mstore {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧
      MemOk d'.memory (Bytes.writeAt img x.toNat y.toBytes) ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mstore h
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_mstore h
  exact ⟨_, rfl, hc, ready_St hr,
    ⟨Mem.Reads.write hm.2.1 hm.1 x.toNat y.toBytes, Mem.Wf.write hm.2.1 x.toNat y.toBytes,
      Mem.size_write_cap (n := x.toNat) (xs := y.toBytes) hm.2.2 (by rw [B256.length_toBytes]; exact hz)⟩, run'⟩

/-- A calldata copy lays the calldata slice over the image. -/
theorem ys_calldatacopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory (Bytes.writeAt img x.toNat (sevm.data.sliceD y.toNat z.toNat 0)) ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_calldatacopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_calldatacopy h
  exact ⟨_, rfl, hc, ready_St hr, ⟨Mem.Reads.write hm.2.1 hm.1 _ _, Mem.Wf.write hm.2.1 _ _,
    Mem.size_write_cap (n := x.toNat) (xs := sevm.data.sliceD y.toNat z.toNat 0) hm.2.2
      (by rw [sliceD_length']; exact hz)⟩, run'⟩

/-- `MCOPY`, inverted: the source window is read, the memory extended over it, and the bytes
written at the destination. -/
theorem ri_mcopy {b : Devm} {M : Mem} {G : Nat} {di si sz : B256} {d : Devm}
    (h : Ninst.Run sevm (St b (di :: si :: sz :: S) M G) (.reg .mcopy) d) :
    ∃ G', d = St b S ((M.extend si.toNat sz.toNat).write di.toNat (M.read si.toNat sz.toNat).1)
      G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore] at run
  split at run
  swap
  · cases run
  rcases Except.bind_eq_ok run with ⟨⟨di', s₁⟩, h1, run₁⟩
  rcases Except.bind_eq_ok run₁ with ⟨⟨si', s₂⟩, h2, run₂⟩
  rcases Except.bind_eq_ok run₂ with ⟨⟨sz', s₃⟩, h3, run₃⟩
  rcases Except.bind_eq_ok run₃ with ⟨s₄, h4, h5⟩
  rcases Devm.pop_of_popToNat_val h1 with ⟨x, p1, rfl⟩
  rcases Devm.pop_of_popToNat_val h2 with ⟨y, p2, rfl⟩
  rcases Devm.pop_of_popToNat_val h3 with ⟨z, p3, rfl⟩
  have hb := Devm.burn_of_chargeGas h4
  injection h5 with eq
  have hpb := Devm.popBurn_of_pop_of_burn (Devm.pop_append p1 (Devm.pop_append p2 p3)) hb
  obtain ⟨rfl, rfl, rfl, hs₄⟩ := St.of_pop3 hpb
  rw [hs₄] at eq
  exact ⟨_, eq.symm⟩

/-- A memory copy lays the image's source window over its destination. -/
theorem ys_mcopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .mcopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hz : x.toNat + z.toNat ≤ memCap := by ztac) (hz' : y.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory (Bytes.writeAt img x.toNat (img.sliceD y.toNat z.toNat 0)) ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mcopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_mcopy h
  refine ⟨_, rfl, hc, ready_St hr, ?_, run'⟩
  show MemOk ((d.memory.extend y.toNat z.toNat).write x.toNat (d.memory.read y.toNat z.toNat).1) _
  rw [Mem.Reads.read hm.1]
  exact ⟨Mem.Reads.write (Mem.Wf.extend hm.2.1 _ _) (Mem.Reads.extend hm.1 _ _) _ _,
    Mem.Wf.write (Mem.Wf.extend hm.2.1 _ _) _ _,
    Mem.size_write_cap (memExtSize_cap (i := y.toNat) (n := z.toNat) hm.2.2 hz')
      (by rw [sliceD_length']; exact hz)⟩

/-- A store above two word facts keeps both. -/
theorem zs_mstore2 {x y w₁ w₂ : B256} {m₁ m₂ : Nat}
    (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hw₁ : ImgWord img m₁ w₁) (hw₂ : ImgWord img m₂ w₂) (hd₁ : m₁ + 32 ≤ x.toNat)
    (hd₂ : m₂ + 32 ≤ x.toNat) (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' m₁ w₁ ∧ ImgWord img' m₂ w₂ ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', ImgWord.write_other hw₁ hd₁, ImgWord.write_other hw₂ hd₂, run'⟩

theorem yn_jump {t : B256} {k : Nat} {g : SFunc} (hk : fs[k]? = some g)
    (run : RunX fs sevm d (.jump k) o) (hs : d.stack = t :: S) (hr : Ready d)
    (hm : MemOk d.memory img) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 8 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' g o := by
  cases run with
  | jump _ hk' pop k =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    exact ⟨_, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      ready_popBurnBy pop hr, em ▸ hm, k⟩

theorem yn_branch {t w : B256} {g : SFunc} (run : RunX fs sevm d (.branch f g) o)
    (hs : d.stack = t :: w :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ MemOk d'.memory img ∧
        RunX fs sevm d' g o) := by
  cases run with
  | zero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inl ⟨hw, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, em ▸ hm, k⟩
  | succ _ _ hnz pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, em ▸ hm, k⟩

/-- A call whose callee meets `spec` from a state with the caller's memory image. -/
theorem yn_callS {t : B256} {k : Nat} {g : SFunc} {P : Devm → Devm → Prop}
    (hk : fs[k]? = some g) (run : RunX fs sevm d (.callNext k f) o) (hs : d.stack = t :: S)
    (hr : Ready d) (hm : MemOk d.memory img)
    (spec : ∀ {d₁ : Devm} {o' : Outcome}, d₁.stack = S → Ready d₁ → MemOk d₁.memory img →
      RunX fs sevm d₁ g o' → ∃ D, o' = .returned D ∧ P d₁ D) :
    ∃ d₁ D, adj d = adj d₁ + 8 ∧ P d₁ D ∧ RunX fs sevm D f o := by
  cases run with
  | callHalt _ hk' pop r =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    obtain ⟨D', hD, -⟩ := spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (ready_popBurnBy pop hr) (em ▸ hm) r
    cases hD
  | callRet _ hk' pop r k =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    obtain ⟨D', hD, hP⟩ := spec (SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs)
      (ready_popBurnBy pop hr) (em ▸ hm) r
    injection hD with hD
    subst hD
    exact ⟨_, _, adj_popBurnBy pop, hP, k⟩

theorem ys_calldataload {x : B256} (run : RunX fs sevm d (.next (.reg .calldataload) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = Sevm.dataWord sevm x :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧
      MemOk d'.memory img ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_calldataload h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_calldataload h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

theorem ys_callvalue (run : RunX fs sevm d (.next (.reg .callvalue) f) o)
    (hs : d.stack = S) (hr : Ready d) (hm : MemOk d.memory img) :
    ∃ d', d'.stack = sevm.value :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_callvalue h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_callvalue h
  exact ⟨_, rfl, hc, ready_St hr, hm, run'⟩

/-- A byte store lays its byte over the image. -/
theorem ys_mstore8 {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore8) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hz : x.toNat + 1 ≤ memCap := by ztac) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧
      MemOk d'.memory (Bytes.writeAt img x.toNat [y.2.2.toUInt8]) ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mstore8 h
  rw [St.self hs rfl] at h
  obtain ⟨G', rfl⟩ := ri_mstore8 h
  exact ⟨_, rfl, hc, ready_St hr, ⟨Mem.Reads.write hm.2.1 hm.1 x.toNat [y.2.2.toUInt8],
    Mem.Wf.write hm.2.1 x.toNat [y.2.2.toUInt8],
    Mem.size_write_cap (n := x.toNat) (xs := [y.2.2.toUInt8]) hm.2.2 hz⟩, run'⟩

theorem yn_branchTo {t w : B256} {k : Nat} {g : SFunc} (hk : fs[k]? = some g)
    (run : RunX fs sevm d (.branchTo f k) o) (hs : d.stack = t :: w :: S) (hr : Ready d)
    (hm : MemOk d.memory img) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ MemOk d'.memory img ∧
      RunX fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ MemOk d'.memory img ∧
        RunX fs sevm d' g o) := by
  cases run with
  | toZero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inl ⟨hw, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, em ▸ hm, k⟩
  | toSucc _ _ hnz hk' pop k =>
    rw [hk] at hk'
    cases hk'
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    have em : d.memory = _ := pop.memory
    exact .inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, em ▸ hm, k⟩

theorem yn_ret {t : B256} (run : RunX fs sevm d .ret o) (hs : d.stack = t :: S) (hr : Ready d)
    (hm : MemOk d.memory img) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d = adj D + 8 ∧ Ready D ∧ MemOk D.memory img := by
  cases run with
  | ret _ pop =>
    have em : d.memory = _ := pop.memory
    exact ⟨_, rfl, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      ready_popBurnBy pop hr, em ▸ hm⟩

end MemSteps

theorem addr_above {m : Nat} {h c : B256} (hm : m + 32 ≤ h.toNat) (hh : h.toNat < 2 ^ 64)
    (hc : c.toNat < 2 ^ 64) : m + 32 ≤ (h + c).toNat := by
  rw [toNat_add_small (by omega)]
  omega

set_option hygiene false in
/-- One step of a walk carrying `hm : MemOk d.memory img` through an instruction that writes no
memory. -/
macro "ystep0" : tactic => `(tactic| first
  | (have h' := ys_pushn run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_push0 run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_dup run hs rfl hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_swap run hs rfl hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
     dsimp only [Fin.val, List.set] at hs)
  | (have h' := yn_dest run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_gas run hs hr hm
     clear run hs hr hm; obtain ⟨d, _, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_returndatasize run hs hr hm
     clear run hs hr hm; obtain ⟨d, _, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_add run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_sub run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_mul run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_div run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_and run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_or run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_xor run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_shl run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_shr run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_lt run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_gt run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_eq run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_iszero run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_not run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_pop run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_mload run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_calldatasize run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_calldataload run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin)
  | (have h' := ys_callvalue run hs hr hm
     clear run hs hr hm; obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin))

set_option hygiene false in
/-- One step of a walk carrying `hm : MemOk d.memory img`; a store must lie above the word fact
`hL` at `msg` (as `fp + c` with `hmf : msg.toNat + 32 ≤ fp.toNat` and `hfp : fp.toNat < 2 ^ 64`). -/
macro "ystep" : tactic => `(tactic| first
  | ystep0
  | (have h' := zs_mstore run hs hr hm hL
     replace h' := h' (addr_above hmf hfp (by decide))
     clear run hs hr hm hL; obtain ⟨d, img, hs, hc, hr, hm, hL, run⟩ := h'; xfin))

macro "ywalk" : tactic => `(tactic| repeat ystep)

/-! ## Frames

A frame is what a callee leaves alone.  `Keep a b img0 img` says the image `img` agrees with
`img0` on every byte in `[a, b)`; a walk carries `hkp : Keep 0 lo img0 img` for the bound `lo` its
stores stay at or above, and `Fr lo img0 M` packs that with the image `M` reads as. -/

/-- `img` agrees with `img0` on every byte in `[a, b)`. -/
def Keep (a b : Nat) (img0 img : Bytes) : Prop :=
  ∀ i, a ≤ i → i < b → img.getD i 0 = img0.getD i 0

/-- The memory reads as an image that agrees with `img0` below `lo`. -/
def Fr (lo : Nat) (img0 : Bytes) (M : Mem) : Prop := ∃ img, MemOk M img ∧ Keep 0 lo img0 img

theorem Keep.refl (a b : Nat) (img : Bytes) : Keep a b img img := fun _ _ _ => rfl

theorem Keep.write {a b k : Nat} {img0 img xs : Bytes} (h : Keep a b img0 img)
    (hk : b ≤ k ∨ k + xs.length ≤ a) : Keep a b img0 (Bytes.writeAt img k xs) := by
  intro i h1 h2
  rw [Bytes.getD_writeAt]
  split_ifs
  · omega
  · exact h i h1 h2

theorem Keep.trans {a b : Nat} {img0 img1 img2 : Bytes} (h1 : Keep a b img0 img1)
    (h2 : Keep a b img1 img2) : Keep a b img0 img2 :=
  fun i ha hb => (h2 i ha hb).trans (h1 i ha hb)

theorem Keep.mono {a b a' b' : Nat} {img0 img : Bytes} (h : Keep a b img0 img) (ha : a ≤ a')
    (hb : b' ≤ b) : Keep a' b' img0 img :=
  fun i h1 h2 => h i (by omega) (by omega)

theorem Keep.join {a b c : Nat} {img0 img : Bytes} (h1 : Keep a b img0 img)
    (h2 : Keep b c img0 img) : Keep a c img0 img := fun i h3 h4 =>
  if hi : i < b then h1 i h3 hi else h2 i (by omega) h4

theorem getD_sliceD_cases (bs : Bytes) (a n k : Nat) :
    (bs.sliceD a n 0).getD k 0 = if k < n then bs.getD (a + k) 0 else 0 := by
  split_ifs with h
  · exact Bytes.getD_sliceD_of_lt bs a n k h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [sliceD_length']; omega)]
    rfl

theorem slice_ext {bs bs' : Bytes} {a n : Nat}
    (h : ∀ k, k < n → bs.getD (a + k) 0 = bs'.getD (a + k) 0) :
    bs.sliceD a n 0 = bs'.sliceD a n 0 := by
  apply List.ext_getD' 0 (by rw [sliceD_length', sliceD_length'])
  intro k
  rw [getD_sliceD_cases, getD_sliceD_cases]
  split_ifs with hk
  · exact h k hk
  · rfl

theorem Keep.slice {a b s n : Nat} {img0 img : Bytes} (h : Keep a b img0 img) (h1 : a ≤ s)
    (h2 : s + n ≤ b) : img.sliceD s n 0 = img0.sliceD s n 0 :=
  slice_ext fun k hk => h (s + k) (by omega) (by omega)

theorem Keep.imgWord {a b s : Nat} {img0 img : Bytes} {w : B256} (h : Keep a b img0 img)
    (hw : ImgWord img0 s w) (h1 : a ≤ s) (h2 : s + 32 ≤ b) : ImgWord img s w := by
  unfold ImgWord at hw ⊢
  rw [h.slice h1 h2, hw]

/-- Writing back the word `img0` holds at `s` keeps every byte that agreed. -/
theorem Keep.write_same {a b s : Nat} {img0 img : Bytes} {w : B256} (h : Keep a b img0 img)
    (hw : ImgWord img0 s w) : Keep a b img0 (Bytes.writeAt img s w.toBytes) := by
  intro i h1 h2
  rw [Bytes.getD_writeAt]
  split_ifs with hi
  · rw [B256.length_toBytes] at hi
    unfold ImgWord at hw
    rw [← hw, Bytes.getD_sliceD_of_lt _ _ _ _ (by omega)]
    congr 1
    omega
  · exact h i h1 h2

/-- Writing back, at `s`, the word `img0` holds there joins the frame pieces below `s` and from
`t ≤ s + 32`. -/
theorem Keep.restore {s t b : Nat} {img0 img : Bytes} {w : B256} (h1 : Keep 0 s img0 img)
    (h2 : Keep t b img0 img) (ht : t ≤ s + 32) (hw : ImgWord img0 s w) :
    Keep 0 b img0 (Bytes.writeAt img s w.toBytes) := by
  intro i _ hi
  rw [Bytes.getD_writeAt]
  split_ifs with hin
  · rw [B256.length_toBytes] at hin
    unfold ImgWord at hw
    rw [← hw, Bytes.getD_sliceD_of_lt _ _ _ _ (by omega)]
    congr 1
    omega
  · rw [B256.length_toBytes] at hin
    by_cases hs : i < s
    · exact h1 i (Nat.zero_le _) hs
    · exact h2 i (by omega) hi

/-- A frame below `lo` gives the word form callers read. -/
theorem Keep.words {lo : Nat} {img0 img : Bytes} (h : Keep 0 lo img0 img) :
    ∀ a, a + 32 ≤ lo → img.sliceD a 32 0 = img0.sliceD a 32 0 :=
  fun _ ha => h.slice (Nat.zero_le _) ha

section FrameSteps

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img img0 : Bytes}
  {lo : Nat}

theorem fs_mstore {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkp : Keep 0 lo img0 img) (hx : lo ≤ x.toNat) (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      Keep 0 lo img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkp.write (.inl hx), run'⟩

theorem fs_mstore8 {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore8) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkp : Keep 0 lo img0 img) (hx : lo ≤ x.toNat) (hz : x.toNat + 1 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      Keep 0 lo img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore8 run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkp.write (.inl hx), run'⟩

theorem fs_calldatacopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hkp : Keep 0 lo img0 img) (hx : lo ≤ x.toNat) (hz : x.toNat + z.toNat ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧
      MemOk d'.memory img' ∧ Keep 0 lo img0 img' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_calldatacopy run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', hkp.write (.inl hx), run'⟩

/-- A store of `_h` above its two word facts and its two frame pieces. -/
theorem hs_mstore {x y w₁ w₂ : B256} {m₁ m₂ b : Nat}
    (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) (hm : MemOk d.memory img)
    (hw₁ : ImgWord img m₁ w₁) (hw₂ : ImgWord img m₂ w₂) (k1 : Keep 0 0x40 img0 img)
    (k2 : Keep 0x60 b img0 img) (hd₁ : m₁ + 32 ≤ x.toNat) (hd₂ : m₂ + 32 ≤ x.toNat)
    (h40 : 0x40 ≤ x.toNat) (hb : b ≤ x.toNat) (hz : x.toNat + 32 ≤ memCap := by ztac) :
    ∃ d' img', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ MemOk d'.memory img' ∧
      ImgWord img' m₁ w₁ ∧ ImgWord img' m₂ w₂ ∧ Keep 0 0x40 img0 img' ∧ Keep 0x60 b img0 img' ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', hs', hc, hr', hm', run'⟩ := ys_mstore run hs hr hm hz
  exact ⟨d', _, hs', hc, hr', hm', ImgWord.write_other hw₁ hd₁, ImgWord.write_other hw₂ hd₂,
    k1.write (.inl h40), k2.write (.inl hb), run'⟩

/-- A `STATICCALL` to SHA-256 whose output window starts at or above the frame's bound: once its
flag `w` is known nonzero, the step's charge is exact and the frame holds. -/
theorem fs_sha {g' t ii is oi os : B256} (ht : t = 2)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunX fs sevm d (.next (.exec .staticcall) f) o)
    (hs : d.stack = g' :: t :: ii :: is :: oi :: os :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hkp : Keep 0 lo img0 img) (hx : lo ≤ oi.toNat)
    (hzi : ii.toNat + is.toNat ≤ memCap := by ztac) (hzo : oi.toNat + os.toNat ≤ memCap := by ztac) :
    ∃ d' w, d'.stack = w :: S ∧
      (w ≠ 0 → adj d = adj d' + (100 + shaCost is.toNat) ∧
        ∃ img', MemOk d'.memory img' ∧ Keep 0 lo img0 img') ∧
      Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  rw [ht] at hs
  obtain ⟨w, hw⟩ := SlhCount.sk_staticcall (hfork.rules_stateGas_none) h hs
  refine ⟨d', w, hw, fun hw0 => ⟨(cost_staticcall_sha hr hpre hfork hs h hw hw0).1, ?_⟩,
    ready_staticcall_sha hr hpre hfork hs h, run'⟩
  obtain ⟨out, hd, hlen⟩ := mem_staticcall_sha hr hpre hfork hs h hw hw0
  rw [hd]
  have hext : (d.memory.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).size ≤ memCap := by
    show memExtsSize d.memory.size _ ≤ memCap
    simp only [memExtsSize]
    exact memExtSize_cap (memExtSize_cap hm.2.2 hzi) hzo
  exact ⟨_, ⟨Mem.Reads.write (Mem.Wf.extends _ hm.2.1) (Mem.Reads.extends _ hm.1) oi.toNat out,
    Mem.Wf.write (Mem.Wf.extends _ hm.2.1) oi.toNat out,
    Mem.size_write_cap hext (by omega)⟩, hkp.write (.inl hx)⟩

end FrameSteps

theorem le_add_lit {lo : Nat} {h c : B256} (h1 : lo ≤ h.toNat) (h2 : h.toNat < 2 ^ 64)
    (h3 : c.toNat < 2 ^ 64) : lo ≤ (h + c).toNat := by
  rw [toNat_add_small (by omega)]
  omega

theorem le_lit_add {lo : Nat} {h c : B256} (h1 : lo ≤ h.toNat) (h2 : h.toNat < 2 ^ 64)
    (h3 : c.toNat < 2 ^ 64) : lo ≤ (c + h).toNat := by
  rw [toNat_add_small (by omega)]
  omega

/-- Proves a store address is at least the frame bound: as `h + c` with a literal `c` and the
facts `lo ≤ h.toNat`, `h.toNat < 2 ^ 64` in context, or by normalising the address to
arithmetic and `omega`. -/
macro "addr_tac" : tactic => `(tactic| first
  | with_reducible exact le_add_lit (by assumption) (by assumption) (by decide)
  | with_reducible exact le_lit_add (by assumption) (by assumption) (by decide)
  | ((try simp only [B256.toNat_add, B256.toNat_sub, SlhCount.b256_toNat_shl, Jaune.Nat.lo,
        Nat.shiftLeft_eq, maskE0_toNat, litToNat]); omega))

set_option hygiene false in
/-- A store inside the frame's bound, the side condition by `addr_tac`. -/
macro "fstore" : tactic => `(tactic| first
  | (have h' := fs_mstore run hs hr hm hkp (by addr_tac)
     clear run hs hr hm hkp; obtain ⟨d, img, hs, hc, hr, hm, hkp, run⟩ := h'; xfin)
  | (have h' := fs_mstore8 run hs hr hm hkp (by addr_tac)
     clear run hs hr hm hkp; obtain ⟨d, img, hs, hc, hr, hm, hkp, run⟩ := h'; xfin)
  | (have h' := fs_calldatacopy run hs hr hm hkp (by addr_tac)
     clear run hs hr hm hkp; obtain ⟨d, img, hs, hc, hr, hm, hkp, run⟩ := h'; xfin))

/-- One step of a frame walk. -/
macro "fstep" : tactic => `(tactic| first | ystep0 | fstore)

/-- Repeat `fstep`. -/
macro "fwalk" : tactic => `(tactic| repeat fstep)

set_option hygiene false in
macro "fjump" : tactic => `(tactic| (
  have h' := yn_jump rfl run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin))

set_option hygiene false in
macro "fbranch" : tactic => `(tactic| (
  have h' := yn_branch run hs hr hm
  clear run hs hr hm
  rcases h' with ⟨hw, d, hs, hc, hr, hm, run⟩ | ⟨hw, d, hs, hc, hr, hm, run⟩ <;> xfin))

set_option hygiene false in
macro "fbranchTo" : tactic => `(tactic| (
  have h' := yn_branchTo rfl run hs hr hm
  clear run hs hr hm
  rcases h' with ⟨hw, d, hs, hc, hr, hm, run⟩ | ⟨hw, d, hs, hc, hr, hm, run⟩ <;> xfin))

set_option hygiene false in
macro "fret" : tactic => `(tactic| (
  have h' := yn_ret run hs hr hm
  clear run hs hr hm
  obtain ⟨D, rfl, hD, hc, hr, hm⟩ := h'; xfin))

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic _root_.Lean.Meta in
/-- `fwalk_to t` steps the frame walk until the run's tree is the constant `t`. -/
elab "fwalk_to " c:ident : tactic => do
  let target ← realizeGlobalConstNoOverloadWithInfo c
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "fwalk_to: no fuel left"
    | fuel + 1 => do
      let stop ← withMainContext do
        let decl ← getLocalDeclFromUserName `run
        let ty ← instantiateMVars decl.type
        let args := ty.getAppArgs
        return args.size > 3 && args[3]!.isConstOf target
      if stop then return
      evalTactic (← `(tactic| fstep))
      loop fuel
  loop 100000

end Blanc.Lift.BrainChain.SlhGas
