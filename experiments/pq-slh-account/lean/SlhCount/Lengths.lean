import Blanc.Lift.BrainChain.SlhCap.Arith
import Blanc.WordArithmetic

/-!
# The `lengths` word of one hypertree layer, and the steps its chains walk

`_lengths` in `SlhDsaSha2192sCapped` packs a layer's 48 message digits (the top 192 bits of the
root word `M`, as `D = M >>> 64`) above a 12-bit checksum `720 - (sum of the digits)`, summing the
digits with a SWAR reduction.  `lengthsWord` is that word, operand for operand as the compiled
layer loop computes it.  `_xmss` then walks chain `c` (for `c < 51`) from start `startNibble L c`
to 15, so a layer hashes `walkSteps L` times.

`walkSteps_lengthsWord`: for every root word, the steps the layer walks equal `layerSteps`, the
count `_admit` adds to the running total before the layer is walked.

The proof reads every word as a natural number.  `toNat_shiftRight` and `toNat_shiftLeft` give the
two shifts; `swar_step` is one round of the SWAR sum: adding the even and the odd digits of each
lane never carries into the next lane, and the digit sum `dsum` is unchanged.  Four rounds and the
final fold give the digit sum of `D`, at most 720, so the checksum does not wrap and sits below
`D` without overlapping it.  Counting each chain's steps digit by digit then gives `layerSteps`.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift.BrainChain.SlhCap

def lane1 : B256 := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def lane2 : B256 := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def lane3 : B256 := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff
def lane4 : B256 := 0xffffffff00000000ffffffff00000000ffffffff
def lane5 : B256 := 0xffffffffffffffff

/-- `_lengths` of the root word `M`, operand for operand as the compiled layer loop computes it. -/
def lengthsWord (M : B256) : B256 :=
  let D := M >>> (64 : Nat)
  let s1 := (D &&& lane1) + ((D >>> (4 : Nat)) &&& lane1)
  let s2 := (s1 &&& lane2) + ((s1 >>> (8 : Nat)) &&& lane2)
  let s3 := (s2 &&& lane3) + ((s2 >>> (16 : Nat)) &&& lane3)
  let s4 := (s3 &&& lane4) + ((s3 >>> (32 : Nat)) &&& lane4)
  let total := ((s4 &&& lane5) + ((s4 >>> (64 : Nat)) &&& lane5)) + (s4 >>> (128 : Nat))
  (D <<< (12 : Nat)) ||| (720 - total)

/-- The start of chain `c`: base-16 digit `50 - c` of `L`. -/
def startNibble (L : B256) (c : Nat) : Nat := L.toNat / 16 ^ (50 - c) % 16

/-- The hashes a layer walks: chain `c` steps from its start to 15. -/
def walkSteps (L : B256) : Nat := ((List.range 51).map fun c => 15 - startNibble L c).sum

/-! ### The shifts of a word, read as natural numbers -/


theorem slh_testBit_hi {w lo j : Nat} (hlo : lo < 2 ^ w) (hj : w ≤ j) : lo.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hj))

theorem limbs_shr {w n hi lo : Nat} (hlo : lo < 2 ^ w) (hn : n < w) :
    ((hi >>> n) <<< w) ||| (((hi <<< (w - n)) % 2 ^ w) ||| (lo >>> n)) =
      ((hi <<< w) ||| lo) >>> n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases h1 : w ≤ i
  · rw [slh_testBit_hi hlo (by omega : w ≤ n + i), show n + (i - w) = n + i - w by omega]
    simp [h1, show ¬ i < w by omega, show w ≤ n + i by omega]
  · by_cases h2 : w ≤ n + i
    · rw [slh_testBit_hi hlo h2, show i - (w - n) = n + i - w by omega]
      simp [h1, h2, show i < w by omega, show w - n ≤ i by omega]
    · simp [h1, h2, show i < w by omega, show ¬ w - n ≤ i by omega]

theorem limbs_shr_ge {w n hi lo : Nat} (hlo : lo < 2 ^ w) (hn : w ≤ n) :
    ((0 : Nat) <<< w) ||| (hi >>> (n - w)) = ((hi <<< w) ||| lo) >>> n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.zero_testBit]
  rw [slh_testBit_hi hlo (by omega : w ≤ n + i), show n - w + i = n + i - w by omega]
  simp [show w ≤ n + i by omega]

theorem limbs_shl {w n hi lo : Nat} (hlo : lo < 2 ^ w) (hn : n < w) :
    ((((hi <<< n) % 2 ^ w) ||| (lo >>> (w - n))) <<< w) ||| ((lo <<< n) % 2 ^ w) =
      (((hi <<< w) ||| lo) <<< n) % 2 ^ (2 * w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases h1 : w ≤ i
  · by_cases h2 : i < 2 * w
    · by_cases h3 : n + w ≤ i
      · rw [slh_testBit_hi hlo (by omega : w ≤ i - n), slh_testBit_hi hlo (by omega : w ≤ w - n + (i - w)),
          show i - w - n = i - n - w by omega]
        simp [h1, h2, show ¬ i < w by omega, show n ≤ i by omega, show i - w < w by omega,
          show n ≤ i - w by omega, show w ≤ i - n by omega]
      · rw [show w - n + (i - w) = i - n by omega]
        simp [h1, h2, show ¬ i < w by omega, show n ≤ i by omega, show i - w < w by omega,
          show ¬ n ≤ i - w by omega, show ¬ w ≤ i - n by omega]
    · rw [slh_testBit_hi hlo (by omega : w ≤ w - n + (i - w))]
      simp [h1, h2, show ¬ i < w by omega, show ¬ i - w < w by omega]
  · by_cases h3 : n ≤ i
    · simp [h1, h3, show i < w by omega, show i < 2 * w by omega, show ¬ w ≤ i - n by omega]
    · simp [h1, h3, show i < w by omega, show i < 2 * w by omega]

theorem limbs_shl_ge {w n hi lo : Nat} (hn : w ≤ n) :
    (((lo <<< (n - w)) % 2 ^ w) <<< w) ||| 0 = (((hi <<< w) ||| lo) <<< n) % 2 ^ (2 * w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.zero_testBit, Bool.or_false]
  by_cases h1 : w ≤ i
  · by_cases h2 : i < 2 * w
    · by_cases h3 : n ≤ i
      · rw [show i - w - (n - w) = i - n by omega]
        simp [h1, h2, h3, show i - w < w by omega, show n - w ≤ i - w by omega, show ¬ w ≤ i - n by omega]
      · simp [h1, h2, h3, show i - w < w by omega, show ¬ n - w ≤ i - w by omega]
    · simp [h1, h2, show ¬ i - w < w by omega]
  · simp [h1, show ¬ n ≤ i by omega]

theorem slh_toUInt64_mod {k : Nat} (hk : k < 64) : k.toUInt64.toNat % 64 = k := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

theorem b128_toNat_shr (x : B128) (n : Nat) : (x >>> n).toNat = x.toNat >>> n := by
  obtain ⟨a, b⟩ := x
  have hb := UInt64.toNat_lt b
  have hx : B128.toNat (a, b) < 2 ^ 128 := B128.toNat_lt
  show (B128.shiftRight (a, b) n).toNat = B128.toNat (a, b) >>> n
  by_cases h0 : n = 0
  · subst h0
    simp [B128.shiftRight]
  by_cases h64 : n < 64
  · have e : B128.shiftRight (a, b) n =
        (a >>> n.toUInt64, (a <<< (64 - n).toUInt64) ||| (b >>> n.toUInt64)) := by
      simp only [B128.shiftRight, h0, h64, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B128.toNat, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      slh_toUInt64_mod h64, slh_toUInt64_mod (by omega : 64 - n < 64)]
    exact limbs_shr hb h64
  by_cases h128 : n < 128
  · have e : B128.shiftRight (a, b) n = (0, a >>> (n - 64).toUInt64) := by
      simp only [B128.shiftRight, h0, h64, h128, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B128.toNat, UInt64.toNat_shiftRight, slh_toUInt64_mod (by omega : n - 64 < 64),
      UInt64.toNat_zero]
    exact limbs_shr_ge hb (by omega)
  · have e : B128.shiftRight (a, b) n = (0, 0) := by
      simp only [B128.shiftRight, h0, h64, h128, ↓reduceIte]
      exact rfl
    rw [e, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

theorem b128_toNat_shl (x : B128) (n : Nat) : (x <<< n).toNat = (x.toNat <<< n) % 2 ^ 128 := by
  obtain ⟨a, b⟩ := x
  have hb := UInt64.toNat_lt b
  have hx : B128.toNat (a, b) < 2 ^ 128 := B128.toNat_lt
  show (B128.shiftLeft (a, b) n).toNat = (B128.toNat (a, b) <<< n) % 2 ^ 128
  by_cases h0 : n = 0
  · subst h0
    simp only [B128.shiftLeft, ↓reduceIte, Nat.shiftLeft_zero]
    exact (Nat.mod_eq_of_lt hx).symm
  by_cases h64 : n < 64
  · have e : B128.shiftLeft (a, b) n =
        ((a <<< n.toUInt64) ||| (b >>> (64 - n).toUInt64), b <<< n.toUInt64) := by
      simp only [B128.shiftLeft, h0, h64, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B128.toNat, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      slh_toUInt64_mod h64, slh_toUInt64_mod (by omega : 64 - n < 64)]
    exact limbs_shl (w := 64) hb h64
  by_cases h128 : n < 128
  · have e : B128.shiftLeft (a, b) n = (b <<< (n - 64).toUInt64, 0) := by
      simp only [B128.shiftLeft, h0, h64, h128, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B128.toNat, UInt64.toNat_shiftLeft, slh_toUInt64_mod (by omega : n - 64 < 64),
      UInt64.toNat_zero]
    exact limbs_shl_ge (w := 64) (by omega)
  · have e : B128.shiftLeft (a, b) n = (0, 0) := by
      simp only [B128.shiftLeft, h0, h64, h128, ↓reduceIte]
      exact rfl
    rw [e, Nat.shiftLeft_eq, Nat.mod_eq_zero_of_dvd
      (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) _)]
    rfl

theorem b256_toNat_shr (x : B256) (n : Nat) : (x >>> n).toNat = x.toNat >>> n := by
  obtain ⟨a, b⟩ := x
  have hb : b.toNat < 2 ^ 128 := B128.toNat_lt
  have hx : B256.toNat (a, b) < 2 ^ 256 := B256.toNat_lt _
  show (B256.shiftRight (a, b) n).toNat = B256.toNat (a, b) >>> n
  by_cases h0 : n = 0
  · subst h0
    simp [B256.shiftRight]
  by_cases h128 : n < 128
  · have e : B256.shiftRight (a, b) n = (a >>> n, (a <<< (128 - n)) ||| (b >>> n)) := by
      simp only [B256.shiftRight, h0, h128, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B256.toNat, B128.toNat_or, b128_toNat_shl, b128_toNat_shr]
    exact limbs_shr hb h128
  by_cases h256 : n < 256
  · have e : B256.shiftRight (a, b) n = (0, a >>> (n - 128)) := by
      simp only [B256.shiftRight, h0, h128, h256, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B256.toNat, b128_toNat_shr, B128.toNat_zero]
    exact limbs_shr_ge hb (by omega)
  · have e : B256.shiftRight (a, b) n = (0, 0) := by
      simp only [B256.shiftRight, h0, h128, h256, ↓reduceIte]
      exact rfl
    rw [e, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

theorem b256_toNat_shl (x : B256) (n : Nat) : (x <<< n).toNat = (x.toNat <<< n) % 2 ^ 256 := by
  obtain ⟨a, b⟩ := x
  have hb : b.toNat < 2 ^ 128 := B128.toNat_lt
  have hx : B256.toNat (a, b) < 2 ^ 256 := B256.toNat_lt _
  show (B256.shiftLeft (a, b) n).toNat = (B256.toNat (a, b) <<< n) % 2 ^ 256
  by_cases h0 : n = 0
  · subst h0
    simp only [B256.shiftLeft, ↓reduceIte, Nat.shiftLeft_zero]
    exact (Nat.mod_eq_of_lt hx).symm
  by_cases h128 : n < 128
  · have e : B256.shiftLeft (a, b) n = ((a <<< n) ||| (b >>> (128 - n)), b <<< n) := by
      simp only [B256.shiftLeft, h0, h128, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B256.toNat, B128.toNat_or, b128_toNat_shl, b128_toNat_shr]
    exact limbs_shl (w := 128) hb h128
  by_cases h256 : n < 256
  · have e : B256.shiftLeft (a, b) n = (b <<< (n - 128), 0) := by
      simp only [B256.shiftLeft, h0, h128, h256, ↓reduceIte]
      exact rfl
    rw [e]
    simp only [B256.toNat, b128_toNat_shl, B128.toNat_zero]
    exact limbs_shl_ge (w := 128) (by omega)
  · have e : B256.shiftLeft (a, b) n = (0, 0) := by
      simp only [B256.shiftLeft, h0, h128, h256, ↓reduceIte]
      exact rfl
    rw [e, Nat.shiftLeft_eq, Nat.mod_eq_zero_of_dvd
      (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) _)]
    rfl

theorem toNat_shiftRight (x : B256) (n : Nat) : (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [b256_toNat_shr, Nat.shiftRight_eq_div_pow]

theorem toNat_shiftLeft (x : B256) (n : Nat) : (x <<< n).toNat = x.toNat * 2 ^ n % 2 ^ 256 := by
  rw [b256_toNat_shl, Nat.shiftLeft_eq]

/-! ### SWAR digit sums on natural numbers -/

/-- The sum of the low `K` base-`2 ^ w` digits of `y`. -/
def dsum (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | K + 1, y => y % 2 ^ w + dsum w K (y / 2 ^ w)

/-- `K` lanes of `w` ones, each above `w` zeros except the lowest. -/
def lmask (w : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => 2 ^ (2 * w) * lmask w K + (2 ^ w - 1)

theorem and_split {n a b c d : Nat} (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (2 ^ n * b + a) &&& (2 ^ n * d + c) = 2 ^ n * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hc)]
  by_cases h : j < n <;> simp [h, Nat.testBit_and]

theorem pow_two_mul (w : Nat) : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by
  rw [two_mul, pow_add]

theorem low_and (w x : Nat) : x % 2 ^ (2 * w) &&& 2 ^ w - 1 = x % 2 ^ w := by
  rw [Nat.and_two_pow_sub_one_eq_mod, pow_two_mul, Nat.mod_mul_right_mod]

/-- One SWAR step: adding the even and the odd `w`-bit digits of `y` lane by lane gives `K`
lanes of `2 w` bits, no carry crosses a lane, and the digit sum is unchanged. -/
theorem swar_step (w : Nat) : ∀ (K J y : Nat), K ≤ J → y < 2 ^ (2 * w * K) →
    (y &&& lmask w J) + (y / 2 ^ w &&& lmask w J) < 2 ^ (2 * w * K) ∧
      dsum (2 * w) K ((y &&& lmask w J) + (y / 2 ^ w &&& lmask w J)) = dsum w (2 * K) y
  | 0, J, y, _, hy => by
    have : y = 0 := by simpa using hy
    subst this
    simp [dsum]
  | K + 1, J, y, hK, hy => by
    obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have hP : 0 < 2 ^ w := Nat.two_pow_pos w
    have hQ : 0 < 2 ^ (2 * w) := Nat.two_pow_pos _
    have hpow : 2 ^ (2 * w * (K + 1)) = 2 ^ (2 * w) * 2 ^ (2 * w * K) := by
      rw [← pow_add]; congr 1; ring
    have hb : y / 2 ^ (2 * w) < 2 ^ (2 * w * K) := by
      rw [Nat.div_lt_iff_lt_mul hQ, Nat.mul_comm, ← hpow]; exact hy
    obtain ⟨ih1, ih2⟩ := swar_step w K J (y / 2 ^ (2 * w)) (by omega) hb
    have hm : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ 2 * w by omega)
      omega
    have e1 : y &&& lmask w (J + 1) =
        2 ^ (2 * w) * (y / 2 ^ (2 * w) &&& lmask w J) + y % 2 ^ w := by
      conv_lhs => rw [← Nat.div_add_mod y (2 ^ (2 * w)), lmask]
      rw [and_split (Nat.mod_lt _ hQ) hm, low_and]
    have e2 : y / 2 ^ w &&& lmask w (J + 1) =
        2 ^ (2 * w) * (y / 2 ^ (2 * w) / 2 ^ w &&& lmask w J) + y / 2 ^ w % 2 ^ w := by
      conv_lhs => rw [← Nat.div_add_mod (y / 2 ^ w) (2 ^ (2 * w)), lmask]
      rw [and_split (Nat.mod_lt _ hQ) hm, low_and, Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ w)]
    have hlow : y % 2 ^ w + y / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 := Nat.mod_lt y hP
      have h2 := Nat.mod_lt (y / 2 ^ w) hP
      rw [pow_two_mul]
      rcases Nat.eq_zero_or_pos w with hw | hw
      · subst hw
        simp [Nat.mod_one]
      · have h2P : 2 ≤ 2 ^ w := by
          simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hw
        calc y % 2 ^ w + y / 2 ^ w % 2 ^ w < 2 ^ w + 2 ^ w := Nat.add_lt_add h1 h2
          _ = 2 * 2 ^ w := by omega
          _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h2P
    rw [e1, e2]
    set zb := (y / 2 ^ (2 * w) &&& lmask w J) + (y / 2 ^ (2 * w) / 2 ^ w &&& lmask w J)
    have ez : 2 ^ (2 * w) * (y / 2 ^ (2 * w) &&& lmask w J) + y % 2 ^ w +
        (2 ^ (2 * w) * (y / 2 ^ (2 * w) / 2 ^ w &&& lmask w J) + y / 2 ^ w % 2 ^ w) =
        2 ^ (2 * w) * zb + (y % 2 ^ w + y / 2 ^ w % 2 ^ w) := by
      simp only [zb]; ring
    rw [ez]
    constructor
    · rw [hpow]
      calc 2 ^ (2 * w) * zb + (y % 2 ^ w + y / 2 ^ w % 2 ^ w) < 2 ^ (2 * w) * zb + 2 ^ (2 * w) :=
            Nat.add_lt_add_left hlow _
        _ = 2 ^ (2 * w) * (zb + 1) := (Nat.mul_succ _ _).symm
        _ ≤ 2 ^ (2 * w) * 2 ^ (2 * w * K) := Nat.mul_le_mul_left _ ih1
    · rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, dsum, dsum, dsum, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlow, Nat.mul_add_div hQ, Nat.div_eq_of_lt hlow, Nat.add_zero, ih2,
        Nat.div_div_eq_div_mul, ← pow_two_mul, Nat.add_assoc]


/-! ### Digit sums -/

theorem dsum_add (w : Nat) : ∀ (a b y : Nat),
    dsum w (a + b) y = dsum w a y + dsum w b (y / 2 ^ (w * a))
  | 0, b, y => by simp [dsum]
  | a + 1, b, y => by
    rw [show a + 1 + b = (a + b) + 1 by omega, dsum, dsum, dsum_add w a b, Nat.div_div_eq_div_mul,
      ← pow_add, show w + w * a = w * (a + 1) by ring, Nat.add_assoc]

theorem dsum4_le : ∀ (K y : Nat), dsum 4 K y ≤ 15 * K
  | 0, _ => by simp [dsum]
  | K + 1, y => by
    have ih := dsum4_le K (y / 2 ^ 4)
    have := Nat.mod_lt y (show 0 < 2 ^ 4 by decide)
    rw [dsum]
    omega

theorem dsum4_three (y : Nat) : dsum 4 3 y = y % 16 + (y / 16 % 16 + y / 256 % 16) := by
  simp [dsum, Nat.div_div_eq_div_mul]

/-- The steps of `k` chains whose starts are the low `k` base-16 digits of `x`, plus those digits,
is `15 k`. -/
theorem walk_dsum : ∀ (k x : Nat),
    ((List.range k).map fun j => 15 - x / 16 ^ j % 16).sum + dsum 4 k x = 15 * k
  | 0, _ => rfl
  | k + 1, x => by
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, dsum]
    have ih := walk_dsum k (x / 16)
    have e : (List.range k).map ((fun j => 15 - x / 16 ^ j % 16) ∘ Nat.succ) =
        (List.range k).map fun j => 15 - x / 16 / 16 ^ j % 16 := by
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]
    rw [e, show (2 : Nat) ^ 4 = 16 from rfl]
    have := Nat.mod_lt x (show 0 < 16 by decide)
    simp only [pow_zero, Nat.div_one]
    omega

theorem sum_reflect : ∀ (n : Nat) (f : Nat → Nat),
    ((List.range n).map fun c => f (n - 1 - c)).sum = ((List.range n).map f).sum
  | 0, _ => rfl
  | n + 1, f => by
    have ih := sum_reflect n (fun x => f (x + 1))
    have e : ((List.range n).map fun c => f (n + 1 - 1 - c)) =
        (List.range n).map fun c => f (n - 1 - c + 1) := by
      apply List.map_congr_left
      intro c hc
      rw [List.mem_range] at hc
      congr 1
      omega
    conv_lhs => rw [List.range_succ, List.map_append, List.sum_append, e, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_sub_cancel,
      Nat.sub_self, Nat.add_zero, Function.comp_def, Nat.succ_eq_add_one]
    omega

/-! ### The compiled word -/

theorem lane1_eq : lane1.toNat = lmask 4 24 := by decide
theorem lane2_eq : lane2.toNat = lmask 8 13 := by decide
theorem lane3_eq : lane3.toNat = lmask 16 6 := by decide
theorem lane4_eq : lane4.toNat = lmask 32 3 := by decide
theorem lane5_eq : lane5.toNat = 2 ^ 64 - 1 := by decide

/-- One SWAR step on words, with no overflow. -/
theorem bstep (w K J v L n : Nat) (y m : B256) (hm : m.toNat = lmask w J) (hKJ : K ≤ J)
    (hv : v = 2 * w) (hL : L = 2 * K) (hn : n = 2 * w * K) (h256 : n ≤ 256)
    (hy : y.toNat < 2 ^ n) :
    ((y &&& m) + ((y >>> w) &&& m)).toNat < 2 ^ n ∧
      dsum v K ((y &&& m) + ((y >>> w) &&& m)).toNat = dsum w L y.toNat := by
  subst hv hL hn
  obtain ⟨h1, h2⟩ := swar_step w K J y.toNat hKJ hy
  have e : ((y &&& m) + ((y >>> w) &&& m)).toNat =
      (y.toNat &&& lmask w J) + (y.toNat / 2 ^ w &&& lmask w J) := by
    rw [B256.toNat_add_eq_of_nof, B256.toNat_and, B256.toNat_and, toNat_shiftRight, hm]
    unfold B256.Nof
    rw [B256.toNat_and, B256.toNat_and, toNat_shiftRight, hm]
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h256)
  rw [e]
  exact ⟨h1, h2⟩

/-- The `lengths` word as a number: the 48 digits of `D` above the checksum `720 - Σ digits`. -/
theorem lengths_toNat (M : B256) :
    (lengthsWord M).toNat = M.toNat / 2 ^ 64 * 4096 + (720 - dsum 4 48 (M.toNat / 2 ^ 64)) ∧
      dsum 4 48 (M.toNat / 2 ^ 64) ≤ 720 := by
  have hM := B256.toNat_lt M
  set D := M >>> (64 : Nat) with hDdef
  have hDn : D.toNat = M.toNat / 2 ^ 64 := toNat_shiftRight M 64
  have hD : D.toNat < 2 ^ 192 := by
    rw [hDn, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    exact hM
  obtain ⟨a1, b1⟩ := bstep 4 24 24 8 48 192 D lane1 lane1_eq le_rfl rfl rfl rfl (by decide) hD
  set s1 := (D &&& lane1) + ((D >>> (4 : Nat)) &&& lane1) with hs1
  obtain ⟨a2, b2⟩ := bstep 8 12 13 16 24 192 s1 lane2 lane2_eq (by decide) rfl rfl rfl (by decide) a1
  set s2 := (s1 &&& lane2) + ((s1 >>> (8 : Nat)) &&& lane2) with hs2
  obtain ⟨a3, b3⟩ := bstep 16 6 6 32 12 192 s2 lane3 lane3_eq le_rfl rfl rfl rfl (by decide) a2
  set s3 := (s2 &&& lane3) + ((s2 >>> (16 : Nat)) &&& lane3) with hs3
  obtain ⟨a4, b4⟩ := bstep 32 3 3 64 6 192 s3 lane4 lane4_eq le_rfl rfl rfl rfl (by decide) a3
  set s4 := (s3 &&& lane4) + ((s3 >>> (32 : Nat)) &&& lane4) with hs4
  set total := ((s4 &&& lane5) + ((s4 >>> (64 : Nat)) &&& lane5)) + (s4 >>> (128 : Nat))
    with htot
  have hL : lengthsWord M = (D <<< (12 : Nat)) ||| (720 - total) := rfl
  have h2 : (2 : Nat) ^ 256 =
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have h128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
  have h192 : (2 : Nat) ^ 192 =
      6277101735386680763835789423207666416102355444464034512896 := rfl
  -- the three 64-bit lanes of `s4`, added
  have hlo : (s4 &&& lane5).toNat = s4.toNat % 2 ^ 64 := by
    rw [B256.toNat_and, lane5_eq, Nat.and_two_pow_sub_one_eq_mod]
  have hmid : ((s4 >>> (64 : Nat)) &&& lane5).toNat = s4.toNat / 2 ^ 64 % 2 ^ 64 := by
    rw [B256.toNat_and, lane5_eq, Nat.and_two_pow_sub_one_eq_mod, toNat_shiftRight]
  have hhi : (s4 >>> (128 : Nat)).toNat = s4.toNat / 2 ^ 128 := toNat_shiftRight _ _
  have hsum : dsum 64 3 s4.toNat = s4.toNat % 2 ^ 64 + s4.toNat / 2 ^ 64 % 2 ^ 64 +
      s4.toNat / 2 ^ 128 := by
    simp only [dsum, Nat.div_div_eq_div_mul, ← pow_add]
    omega
  have htotal : total.toNat = dsum 4 48 D.toNat := by
    rw [← b1, ← b2, ← b3, ← b4, hsum, htot, B256.toNat_add_eq_of_nof, B256.toNat_add_eq_of_nof,
      hlo, hmid, hhi]
    · unfold B256.Nof; rw [hlo, hmid]; omega
    · unfold B256.Nof
      rw [B256.toNat_add_eq_of_nof, hlo, hmid, hhi]
      · omega
      · unfold B256.Nof; rw [hlo, hmid]; omega
  have hle : dsum 4 48 D.toNat ≤ 720 := dsum4_le 48 _
  have hC : (720 - total).toNat = 720 - dsum 4 48 D.toNat := by
    rw [B256.toNat_sub_eq_of_le, htotal]
    · rfl
    · apply B256.le_of_toNat_le_toNat
      rw [htotal]
      exact hle
  have hshl : (D <<< (12 : Nat)).toNat = D.toNat * 2 ^ 12 := by
    rw [toNat_shiftLeft, Nat.mod_eq_of_lt]
    omega
  refine ⟨?_, hDn ▸ hle⟩
  rw [hL, B256.toNat_or, hshl, hC, ← hDn, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]


/-- **The steps a layer walks are the steps the cap counts.** -/
theorem walkSteps_lengthsWord (M : B256) :
    walkSteps (lengthsWord M) = layerSteps (lengthsWord M) := by
  obtain ⟨hL, hT⟩ := lengths_toNat M
  generalize M.toNat / 2 ^ 64 = x at hL hT
  generalize hl : (lengthsWord M).toNat = l at hL
  have hw : ((List.range 51).map fun j => 15 - l / 16 ^ j % 16).sum + dsum 4 51 l = 765 :=
    walk_dsum 51 l
  have hr := sum_reflect 51 (fun j => 15 - l / 16 ^ j % 16)
  simp only [show 51 - 1 = 50 from rfl] at hr
  have hsplit : dsum 4 51 l = dsum 4 3 l + dsum 4 48 (l / 2 ^ (4 * 3)) := dsum_add 4 3 48 l
  have hx : l / 2 ^ (4 * 3) = x := by
    rw [hL, show (2 : Nat) ^ (4 * 3) = 4096 from rfl]
    omega
  rw [hx, dsum4_three] at hsplit
  generalize dsum 4 48 x = T at hL hT hsplit
  have hd := digits l
  unfold walkSteps startNibble layerSteps
  rw [hl, hr]
  omega

end Blanc.Lift.BrainChain.SlhCount
