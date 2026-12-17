import Blanc.Lift.BrainChain.SlhCallee.LKit
import Blanc.CommonProofs.MemImage
import Blanc.WordArithmetic

/-!
# Words bit by bit

A field write is checked bit by bit: `bit x i` is bit `i` of the word `x`, and each word operation
the board's code uses has a rule for it. `bit_ext` turns an equation of words into one equation of
bits per position, which the rules then reduce to booleans over `i`.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

/-- Bit `i` of a word. -/
def bit (x : B256) (i : Nat) : Bool := x.toNat.testBit i

theorem bit_ext {x y : B256} (h : ∀ i < 256, bit x i = bit y i) : x = y := by
  apply B256.toNat_inj
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · exact h i hi
  · have hx := B256.toNat_lt x
    have hy := B256.toNat_lt y
    have hp : (2 : Nat) ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem bit_and (x y : B256) (i : Nat) : bit (x &&& y) i = (bit x i && bit y i) := by
  unfold bit; rw [B256.toNat_and, Nat.testBit_and]

theorem bit_or (x y : B256) (i : Nat) : bit (x ||| y) i = (bit x i || bit y i) := by
  unfold bit; rw [B256.toNat_or, Nat.testBit_or]

theorem u64_not_xor (a : UInt64) : ~~~a = a ^^^ ~~~0 := by
  apply u64_bits
  intro i hi
  simp only [UInt64.toBitVec_not, UInt64.toBitVec_xor, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    UInt64.toBitVec_zero, BitVec.getLsbD_zero]
  cases a.toBitVec.getLsbD i <;> simp [hi]

theorem not_eq_xor (x : B256) : ~~~x = x ^^^ ~~~0 := by
  rcases x with ⟨⟨a, b⟩, ⟨c, e⟩⟩
  show (⟨⟨~~~a, ~~~b⟩, ⟨~~~c, ~~~e⟩⟩ : B256) = ⟨⟨a ^^^ ~~~0, b ^^^ ~~~0⟩, ⟨c ^^^ ~~~0, e ^^^ ~~~0⟩⟩
  rw [u64_not_xor a, u64_not_xor b, u64_not_xor c, u64_not_xor e]

theorem ones_toNat : (~~~(0 : B256)).toNat = 2 ^ 256 - 1 := by decide +kernel

theorem bit_not (x : B256) {i : Nat} (hi : i < 256) : bit (~~~x) i = !bit x i := by
  unfold bit
  rw [not_eq_xor, B256.toNat_xor, Nat.testBit_xor, ones_toNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem bit_shl (x : B256) (n : Nat) {i : Nat} (hi : i < 256) :
    bit (x <<< n) i = (decide (n ≤ i) && bit x (i - n)) := by
  unfold bit
  rw [SlhCount.b256_toNat_shl, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp [hi]

theorem bit_shr (x : B256) (n i : Nat) : bit (x >>> n) i = bit x (n + i) := by
  unfold bit
  rw [SlhCount.b256_toNat_shr, Nat.testBit_shiftRight]

/-- The mask of the low `n` bits, as the code builds it. -/
theorem bit_mask {n : Nat} (hn : n < 256) (i : Nat) :
    bit (Bytes.toB256 [1] <<< n - Bytes.toB256 [1]) i = decide (i < n) := by
  unfold bit
  have h1 : (Bytes.toB256 [1]).toNat = 1 := by decide +kernel
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hQ : 2 ^ n < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) hn
  have hs : (Bytes.toB256 [1] <<< n).toNat = 2 ^ n := by
    rw [SlhCount.b256_toNat_shl, h1, Nat.one_shiftLeft, Nat.mod_eq_of_lt hQ]
  have : (Bytes.toB256 [1] <<< n - Bytes.toB256 [1]).toNat = 2 ^ n - 1 := by
    rw [B256.toNat_sub, hs, h1]
    simp only [Jaune.Nat.lo]
    generalize 2 ^ n = P at hP hQ
    omega
  rw [this, Nat.testBit_two_pow_sub_one]

theorem bit_toNat {x : B256} {n : Nat} (h : x.toNat = n) (i : Nat) : bit x i = n.testBit i := by
  unfold bit; rw [h]

theorem bit_lit (xs : Bytes) (i : Nat) :
    bit (Bytes.toB256 xs) i = (Bytes.toB256 xs).toNat.testBit i := rfl

theorem testBit_ones {n m : Nat} (h : m = 2 ^ n - 1) (i : Nat) : m.testBit i = decide (i < n) := by
  subst h; exact Nat.testBit_two_pow_sub_one n i

theorem testBit_255 (i : Nat) : Nat.testBit 255 i = decide (i < 8) := testBit_ones (n := 8) rfl i
theorem testBit_65535 (i : Nat) : Nat.testBit 65535 i = decide (i < 16) := testBit_ones (n := 16) rfl i
theorem testBit_u32 (i : Nat) : Nat.testBit 4294967295 i = decide (i < 32) := testBit_ones (n := 32) rfl i
theorem testBit_u64 (i : Nat) : Nat.testBit 18446744073709551615 i = decide (i < 64) :=
  testBit_ones (n := 64) rfl i
theorem testBit_1 (i : Nat) : Nat.testBit 1 i = decide (i = 0) := by
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp
theorem testBit_0 (i : Nat) : Nat.testBit 0 i = false := Nat.zero_testBit i

/-- A word below `2 ^ n` has no bit at `n` or above. -/
theorem bit_hi {x : B256} {n i : Nat} (h : x.toNat < 2 ^ n) (hi : n ≤ i) : bit x i = false := by
  unfold bit
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hi))

theorem bit_zero (i : Nat) : bit 0 i = false := by
  unfold bit; rw [show (0 : B256).toNat = 0 by decide +kernel]; exact Nat.zero_testBit i

set_option hygiene false in
/-- Splits a word equation into bits at `i < 256` and rewrites every operation. -/
macro "cbits" : tactic => `(tactic| (
  apply bit_ext
  intro i hi
  simp (disch := omega) only [bit_and, bit_or, bit_not, bit_shl, bit_shr, litToNat, bit_mask, bit_lit, testBit_255, testBit_65535, testBit_u32, testBit_u64,
    testBit_1, testBit_0, bit_zero]))

example (c : B256) :
    (Bytes.toB256 [1] <<< (Bytes.toB256 [192]).toNat |||
        ~~~(Bytes.toB256 [255] <<< (Bytes.toB256 [192]).toNat) &&& c) &&&
      ~~~(Bytes.toB256 [255] <<< (Bytes.toB256 [192]).toNat) =
    c &&& ~~~(Bytes.toB256 [255] <<< (Bytes.toB256 [192]).toNat) := by
  cbits
  by_cases h1 : 192 ≤ i <;> by_cases h2 : i - 192 < 8 <;> by_cases h3 : i - 192 = 0 <;>
    simp [h1, h2, h3]

/-- A word that agrees with `c` outside the field `F` is `c` with its field `F` replaced. -/
theorem fw_split {v c F : B256} (hv : v &&& ~~~F = c &&& ~~~F) : v = (c &&& ~~~F) ||| (v &&& F) := by
  cbits
  have h := congrArg (fun z => bit z i) hv
  simp (disch := omega) only [bit_and, bit_not] at h
  revert h
  cases bit v i <;> cases bit c i <;> cases bit F i <;> simp

theorem fw_low (v F : B256) : (v &&& F) &&& ~~~F = 0 := by
  cbits
  cases bit v i <;> cases bit F i <;> simp

section Pot

variable {sevm : Sevm} {Kc : List (Adr × ByteArray)}

/-- **A field write, stated by what it keeps**: a write at a warm key that leaves every bit
outside `F` as it was costs 100 against the block's potential, `F` disjoint from the block's
mask so far. -/
theorem pot_writeA {d : Devm} {k M F v : B256} (hw : Acc sevm k d)
    (hv : v &&& ~~~F = d.getStorVal sevm.currentTarget k &&& ~~~F) (hd : F &&& M = 0) :
    sstoreCost sevm d k v + Pot sevm k (M ||| F) (afterSstore sevm d k v) ≤ 100 + Pot sevm k M d := by
  have e := fw_split hv
  rw [e]
  exact pot_write hw (fw_low v F) hd

/-- What the walk needs of a potential: states with the same storage agree on it, and a read
leaves it. -/
structure PotFn (sevm : Sevm) (Φ : Devm → Nat) : Prop where
  sameC : ∀ x y, SameC x y → Φ x = Φ y
  sload : ∀ b k, Φ (afterSload sevm b k) = Φ b

theorem potFn_psi : PotFn sevm (Psi sevm) := ⟨fun _ _ h => psi_sameC h, psi_sload⟩

theorem potFn_pot (k M : B256) : PotFn sevm (Pot sevm k M) :=
  ⟨fun _ _ h => pot_sameC k M h, fun b j => pot_sload b k M j⟩

/-- A field write right after the read of its key, which heads the warm keys and the known
values. -/
theorem pot_writeH {d : Devm} {k M F v c : B256} {ks : List B256} {vs : List (B256 × B256)}
    {X : Prop} (hI : (AccS sevm Kc (k :: ks) d ∧ ValS sevm ((k, c) :: vs) d) ∧ X)
    (hv : v &&& ~~~F = c &&& ~~~F) (hd : F &&& M = 0) :
    sstoreCost sevm d k v + Pot sevm k (M ||| F) (afterSstore sevm d k v) ≤ 100 + Pot sevm k M d :=
  pot_writeA (hI.1.1.2 k (List.mem_cons_self ..)) ((hI.1.2 (k, c) (List.mem_cons_self ..)) ▸ hv) hd

/-- A block's first field write: the block opens at 19,900 and the write costs 100. -/
theorem pot_writeFirst {d : Devm} {k F v c : B256} {ks : List B256} {vs : List (B256 × B256)}
    {X : Prop} (hI : (AccS sevm Kc (k :: ks) d ∧ ValS sevm ((k, c) :: vs) d) ∧ X)
    (hv : v &&& ~~~F = c &&& ~~~F) :
    sstoreCost sevm d k v + Pot sevm k (0 ||| F) (afterSstore sevm d k v) ≤ 20000 + Psi sevm d := by
  have h1 := pot_writeH (M := 0) hI hv (and_zero' F)
  have h2 := pot_start (sevm := sevm) d k
  omega

/-- Any write at a warm key between blocks. -/
theorem psi_writeH {d : Devm} {k v c : B256} {ks : List B256} {vs : List (B256 × B256)}
    {X : Prop} (hI : (AccS sevm Kc (k :: ks) d ∧ ValS sevm ((k, c) :: vs) d) ∧ X) :
    sstoreCost sevm d k v + Psi sevm (afterSstore sevm d k v) ≤ 20000 + Psi sevm d :=
  psi_write_warm k v (hI.1.1.2 k (List.mem_cons_self ..))

end Pot

/-- The walk's store step on the invariant `(AccS ks ∧ ValS []) ∧ Φ ≤ p`: the potential moves to
`Φ'` at the charge `c0` of `ham`, which is stated against the state before the known values are
dropped (`hI0`). -/
theorem es_sstoreR {d : Devm} {fs : List SFunc} {f : SFunc} {o : OutE} {W : Nat} {img : Bytes}
    {S : List B256} {k v : B256} {a p K c0 : Nat} {ks : List B256}
    {Φ Φ' : Devm → Nat} (hP' : PotFn sevm Φ')
    (hI : (AccS sevm Kc ks d ∧ ValS sevm [] d) ∧ Φ d ≤ p) (hm : AMem W d.memory img)
    (ho : d.output = []) (hfork : CoveredFork sevm.benvStat.fork) (hst : sevm.isStatic = false)
    (run : RunE fs sevm d (.next (.reg .sstore) f) o) (hs : d.stack = k :: v :: S)
    (ham : sstoreCost sevm d k v + Φ' (afterSstore sevm d k v) ≤ c0 + Φ d)
    (hg : a + p ≤ adj d + K) :
    Stopped W (c0 + p + 2301) (adj d) o ∨ ∃ d' p', d'.stack = S ∧ a + p' ≤ adj d' + (c0 + K) ∧
      ((AccS sevm Kc ks d' ∧ ValS sevm [] d') ∧ Φ' d' ≤ p') ∧ PotFn sevm Φ' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  rcases es_sstoreQ (invC_accS_valS ks) (fun b k v h => accS_valS_sstore k v h)
    (fun b k h => accS_valS_sload k h) hP'.sameC hP'.sload hI hm ho hfork hst run hs ham hg with
    hx | ⟨d', p', hs', hg', hI', -, -, hm', ho', run'⟩
  · exact .inl hx
  · exact .inr ⟨d', p', hs', hg', hI', hP', hm', ho', run'⟩

theorem dec_if (p : Prop) [Decidable p] : decide p = if p then true else false := by
  split <;> simp_all

/-- Closes a bit equation from `cbits` by splitting every comparison of the position. -/
macro "cbool" : tactic => `(tactic| (
  simp only [dec_if]
  split_ifs <;> first | omega | simp | (simp; omega) | skip))

/-- Two offsets from one base differ. -/
theorem add_ne_add {x a b : B256} (ha : a.toNat < 2 ^ 64) (hb : b.toNat < 2 ^ 64)
    (h : a.toNat ≠ b.toNat) : x + a ≠ x + b := by
  intro e
  have := congrArg B256.toNat e
  rw [B256.toNat_add, B256.toNat_add] at this
  have hx := B256.toNat_lt x
  simp only [Jaune.Nat.lo] at this
  omega

theorem add_ne_self {x a : B256} (ha : a.toNat < 2 ^ 64) (h : a.toNat ≠ 0) : x + a ≠ x := by
  intro e
  have := congrArg B256.toNat e
  rw [B256.toNat_add] at this
  have hx := B256.toNat_lt x
  simp only [Jaune.Nat.lo] at this
  omega

end Blanc.Lift.BrainChain.SlhCallee
