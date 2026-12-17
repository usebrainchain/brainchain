import Blanc.Lift.BrainChain.SlhCount.Xmss

/-!
# `_fors`: seventeen SHA-256 calls

`_forsTriple(signature, hashes, md, tree, base)` calls `_f` (one SHA-256 call) three times, or
twice for the last group (`tree = 15`), whose third lane repeats the second; the rest of its work
is SHA-512 code with no call.  `_fors` runs the six groups `tree = 0, 3, ..., 15`, so it makes at
most `5 * 3 + 2 = 17` calls.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift

variable {sevm : Sevm}

theorem mask15_eq {tree : B256} (ht : tree.toNat = 15) :
    (tree &&& Bytes.toB256 [255, 255, 255, 255]) = Bytes.toB256 [15] :=
  B256.toNat_inj _ _ (by rw [mask32_right, ht]; decide)

theorem fors15_rest : callBound (tableBound table) t_1b73_c36 = some 0 := by decide +kernel

theorem forsTriple15 (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm}
    {base tree md hsh sl so r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = base :: tree :: md :: hsh :: sl :: so :: r :: S) (ht : tree.toNat = 15)
    (run : RunN prog sevm d t_1762_c54 o n) : n ≤ 2 := by
  have hm := mask15_eq ht
  rauto
  rbranch
  · rw [hm] at hw; exact absurd hw (by decide)
  rauto
  rbranch
  · rw [hm] at hw; exact absurd hw (by decide)
  rauto
  rcallb
  rauto
  rcallb
  rauto
  rbranch
  · have := run.le_callBound table_ok fors15_rest
    omega
  · rw [hm] at hw; exact absurd hw (by decide)

/-- A call to `_forsTriple`: at most three calls, two in the last group (`tree = 15`). -/
theorem call_forsTriple (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm} {f : SFunc}
    {o : Outcome} {n : Nat} {t base tree md hsh sl so r : B256} {S : List B256}
    (run : RunN prog sevm d (.callNext 54 f) o n)
    (hs : d.stack = t :: base :: tree :: md :: hsh :: sl :: so :: r :: S) :
    ∃ d' y1 y2 y3 n', d'.stack = y1 :: y2 :: y3 :: S ∧ RunN prog sevm d' f o n' ∧
      n' ≤ n ∧ n ≤ n' + (if tree.toNat = 15 then 2 else 3) := by
  obtain ⟨d₁, hs₁, ⟨D, Y, n₁, n₂, callee, hD, hY, rest, rfl⟩ | ⟨D, callee, -⟩⟩ :=
    rn_callE hsg run hs rfl rfl (by decide) (by decide) rfl
  · have h1 : n₁ ≤ if tree.toNat = 15 then 2 else 3 := by
      split
      · exact forsTriple15 hsg hs₁ ‹_› callee
      · exact RunN.le_table table_ok (k := 54) rfl rfl callee
    obtain ⟨y1, y2, y3, rfl⟩ := List.length_eq_three.mp hY
    exact ⟨D, y1, y2, y3, n₂, by rw [hD]; rfl, rest, by omega, by omega⟩
  · exact (SFunc.RunP.not_halted_entry noHalt_ok (show 54 ∈ noHalt by decide) rfl callee.toRun
      rfl).elim

/-- Calls the FORS loop makes from group `i` (a multiple of 3): three per group, two in the
last. -/
def forsRest (i : Nat) : Nat := if i ≤ 15 then 17 - i else 0

theorem fors_exit_bound : callBound (tableBound table) t_0647_c25 = some 0 := by decide +kernel

theorem fors_step {k : Nat} {i x1 x2 x3 x4 a1 a2 a3 a4 a5 r : B256} {S : List B256} {d : Devm}
    {o : Outcome} {n n' : Nat}
    (ih : ∀ {d : Devm} {i x1 x2 x3 x4 a1 a2 a3 a4 a5 r : B256} {S : List B256} {o : Outcome}
      {n : Nat},
      i.toNat + 3 * k = 18 →
      d.stack = i :: x1 :: x2 :: x3 :: x4 :: a1 :: a2 :: a3 :: a4 :: a5 :: r :: S →
      RunN prog sevm d t_058a_c25 o n → n ≤ forsRest i.toNat)
    (hk : i.toNat + 3 * (k + 1) = 18) (hi : i.toNat ≤ 15)
    (hn2 : n ≤ n' + if i.toNat = 15 then 2 else 3)
    (hs : d.stack = ((Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [3]) +
      (Bytes.toB256 [255, 255, 255, 255] &&& i)) :: x1 :: x2 :: x3 :: x4 :: a1 :: a2 :: a3 :: a4 ::
        a5 :: r :: S)
    (run : RunN prog sevm d t_058a_c25 o n') : n ≤ forsRest i.toNat := by
  have h3 : ((Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [3]) +
      (Bytes.toB256 [255, 255, 255, 255] &&& i)).toNat = i.toNat + 3 := by
    rw [toNat_add_small] <;>
      rw [show (Bytes.toB256 [255, 255, 255, 255] &&& Bytes.toB256 [3]).toNat = 3 by decide,
        mask32_toNat, Nat.mod_eq_of_lt (show i.toNat < 2 ^ 32 by omega)] <;> omega
  have := ih (by rw [h3]; omega) hs run
  rw [h3] at this
  unfold forsRest at *
  split_ifs at * <;> omega

theorem fors_loop (hsg : sevm.benvStat.rules.stateGas = none) : ∀ (k : Nat) {d : Devm}
    {i x1 x2 x3 x4 a1 a2 a3 a4 a5 r : B256} {S : List B256} {o : Outcome} {n : Nat},
    i.toNat + 3 * k = 18 →
    d.stack = i :: x1 :: x2 :: x3 :: x4 :: a1 :: a2 :: a3 :: a4 :: a5 :: r :: S →
    RunN prog sevm d t_058a_c25 o n → n ≤ forsRest i.toNat := by
  intro k
  induction k with
  | zero =>
    intro d i x1 x2 x3 x4 a1 a2 a3 a4 a5 r S o n hk hs run
    rwalk
    rbranch
    · have := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [17]).toNat = 17 by decide,
        Nat.mod_eq_of_lt (show i.toNat < 2 ^ 32 by omega)] at this
      omega
    · have := run.le_callBound table_ok fors_exit_bound
      omega
  | succ k ih =>
    intro d i x1 x2 x3 x4 a1 a2 a3 a4 a5 r S o n hk hs run
    rwalk
    rbranch
    · have hlt := lt_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [17]).toNat = 17 by decide,
        Nat.mod_eq_of_lt (show i.toNat < 2 ^ 32 by omega)] at hlt
      have hi : i.toNat ≤ 15 := by omega
      rwalk
      have h' := call_forsTriple hsg run hs
      clear run hs
      obtain ⟨d, y1, y2, y3, n', hs, run, hn1, hn2⟩ := h'
      rauto
      rbranchTo
      · rwalk; rcall0; rwalk; rcall0; rwalk; rjump
        rwalk; radd32; rwalk; rjump
        exact fors_step ih hk hi hn2 hs run
      · rwalk; radd32; rwalk; rjump
        exact fors_step ih hk hi hn2 hs run
    · have := ge_of_iszero_lt hw
      rw [mask32_toNat, show (Bytes.toB256 [17]).toNat = 17 by decide,
        Nat.mod_eq_of_lt (show i.toNat < 2 ^ 32 by omega)] at this
      omega

/-- **`_fors` makes at most 17 calls.**  Every run from the entry at 0x552 takes at most 17
`STATICCALL` steps: six groups of three `_f` calls, the last with two. -/
theorem fors_count (hsg : sevm.benvStat.rules.stateGas = none) {d : Devm}
    {a1 a2 a3 a4 a5 r : B256} {S : List B256} {o : Outcome} {n : Nat}
    (hs : d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: r :: S) (run : RunN prog sevm d t_0552_c72 o n) :
    n ≤ 17 := by
  rwalk
  rcall0
  rwalk_to t_058a_c72
  rw [show t_058a_c72 = t_058a_c25 from rfl] at run
  have := fors_loop hsg 6 (by rw [show (Bytes.toB256 []).toNat = 0 by decide]) hs run
  rw [show (Bytes.toB256 []).toNat = 0 by decide] at this
  exact this

end Blanc.Lift.BrainChain.SlhCount
