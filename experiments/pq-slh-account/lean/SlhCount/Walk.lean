import Blanc.Lift.BrainChain.SlhCount.Count
import Blanc.Lift.InvWalkOps
import Blanc.Lift.FrameSkip

/-!
# Walking counted runs over the operand stack

Node inversions of `RunN` whose walk state is only the operand stack (`d.stack = S`), and one
stack lemma per instruction (`sk_*`).  Memory, gas and the world are never tracked: a word read
from memory or the environment enters the walk as an unknown.  Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift AbstractStackSafety

variable {fs : List SFunc} {sevm : Sevm} {d d' : Devm} {S : List B256} {f g : SFunc}
  {o : Outcome} {n : Nat}

/-! ## Stack effects of single instructions -/

theorem sk_push {xs : Bytes} {le : xs.length ≤ 32} (h : Ninst.Run sevm d (.push xs le) d')
    (hs : d.stack = S) : d'.stack = xs.toB256 :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_push h; rfl

theorem sk_dup {k : Fin 16} {w : B256} (h : Ninst.Run sevm d (.reg (.dup k)) d')
    (hs : d.stack = S) (hget : S[k.val]? = some w) : d'.stack = w :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_dup hget h; rfl

theorem sk_swap {k : Fin 16} {S' : List B256} (h : Ninst.Run sevm d (.reg (.swap k)) d')
    (hs : d.stack = S) (hsw : Jaune.List.swap S k.val = some S') : d'.stack = S' := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_swap hsw h; rfl

theorem sk_pop {x : B256} (h : Ninst.Run sevm d (.reg .pop) d') (hs : d.stack = x :: S) :
    d'.stack = S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_pop h; rfl

section Binary
variable {x y : B256}
theorem sk_add (h : Ninst.Run sevm d (.reg .add) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (x + y) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_add h; rfl
theorem sk_sub (h : Ninst.Run sevm d (.reg .sub) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (x - y) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_sub h; rfl
theorem sk_mul (h : Ninst.Run sevm d (.reg .mul) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (x * y) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_mul h; rfl
theorem sk_div (h : Ninst.Run sevm d (.reg .div) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (x / y) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_div h; rfl
theorem sk_and (h : Ninst.Run sevm d (.reg .and) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (x &&& y) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_and h; rfl
theorem sk_or (h : Ninst.Run sevm d (.reg .or) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (x ||| y) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_or h; rfl
theorem sk_shl (h : Ninst.Run sevm d (.reg .shl) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (y <<< x.toNat) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_shl h; rfl
theorem sk_shr (h : Ninst.Run sevm d (.reg .shr) d') (hs : d.stack = x :: y :: S) :
    d'.stack = (y >>> x.toNat) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_shr h; rfl
theorem sk_lt (h : Ninst.Run sevm d (.reg .lt) d') (hs : d.stack = x :: y :: S) :
    d'.stack = B256.ltCheck x y :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_lt h; rfl
theorem sk_gt (h : Ninst.Run sevm d (.reg .gt) d') (hs : d.stack = x :: y :: S) :
    d'.stack = B256.gtCheck x y :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_gt h; rfl
theorem sk_eq (h : Ninst.Run sevm d (.reg .eq) d') (hs : d.stack = x :: y :: S) :
    d'.stack = B256.eqCheck x y :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_eq h; rfl
theorem sk_iszero (h : Ninst.Run sevm d (.reg .iszero) d') (hs : d.stack = x :: S) :
    d'.stack = B256.eqCheck x 0 :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_iszero h; rfl
theorem sk_not (h : Ninst.Run sevm d (.reg .not) d') (hs : d.stack = x :: S) :
    d'.stack = (~~~ x) :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_not h; rfl
theorem sk_mstore (h : Ninst.Run sevm d (.reg .mstore) d') (hs : d.stack = x :: y :: S) :
    d'.stack = S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_mstore h; rfl
theorem sk_mstore8 (h : Ninst.Run sevm d (.reg .mstore8) d') (hs : d.stack = x :: y :: S) :
    d'.stack = S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_mstore8 h; rfl
end Binary

theorem sk_mload {x : B256} (h : Ninst.Run sevm d (.reg .mload) d') (hs : d.stack = x :: S) :
    ∃ w, d'.stack = w :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_mload h; exact ⟨_, rfl⟩
theorem sk_calldataload {x : B256} (h : Ninst.Run sevm d (.reg .calldataload) d')
    (hs : d.stack = x :: S) : d'.stack = Sevm.dataWord sevm x :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_calldataload h; rfl
theorem sk_calldatasize (h : Ninst.Run sevm d (.reg .calldatasize) d') (hs : d.stack = S) :
    d'.stack = sevm.data.length.toB256 :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_calldatasize h; rfl
theorem sk_callvalue (h : Ninst.Run sevm d (.reg .callvalue) d') (hs : d.stack = S) :
    d'.stack = sevm.value :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_callvalue h; rfl
theorem sk_gas (h : Ninst.Run sevm d (.reg .gas) d') (hs : d.stack = S) :
    ∃ w, d'.stack = w :: S := by
  rw [St.self hs rfl] at h; obtain ⟨w, _, rfl⟩ := ri_gas h; exact ⟨w, rfl⟩
theorem sk_returndatasize (h : Ninst.Run sevm d (.reg .returndatasize) d') (hs : d.stack = S) :
    ∃ w, d'.stack = w :: S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_returndatasize h; exact ⟨_, rfl⟩
theorem sk_codecopy {x y z : B256} (h : Ninst.Run sevm d (.reg .codecopy) d')
    (hs : d.stack = x :: y :: z :: S) : d'.stack = S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_codecopy h; rfl
theorem sk_calldatacopy {x y z : B256} (h : Ninst.Run sevm d (.reg .calldatacopy) d')
    (hs : d.stack = x :: y :: z :: S) : d'.stack = S := by
  rw [St.self hs rfl] at h; obtain ⟨_, rfl⟩ := ri_calldatacopy h; rfl

theorem matches_map_some' (S : List B256) : Matches (S.map some) S := by
  induction S with
  | nil => trivial
  | cons x S ih => exact ⟨Or.inr rfl, ih⟩

theorem eq_of_matches_map_some' {S rest : List B256} (h : Matches (S.map some) rest) :
    rest = S := by
  induction S generalizing rest with
  | nil => cases rest with
    | nil => rfl
    | cons _ _ => exact h.elim
  | cons y S ih =>
    cases rest with
    | nil => exact h.elim
    | cons z rest =>
      obtain ⟨hz, hr⟩ := h
      rcases hz with hz | hz
      · cases hz
      · cases hz; rw [ih hr]

theorem sk_staticcall (hsg : sevm.benvStat.rules.stateGas = none) {g t ii is oi os : B256}
    (h : Ninst.Run sevm d (.exec .staticcall) d')
    (hs : d.stack = g :: t :: ii :: is :: oi :: os :: S) :
    ∃ w, d'.stack = w :: S := by
  have hm : Matches ((none :: none :: none :: none :: none :: none :: S.map some) : Pattern)
      d.stack := by
    rw [hs]
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
      matches_map_some' S⟩
  have hm' := ninstTransfer_run_lane (Or.inl hsg) hm rfl h
  obtain ⟨x, rest, hd⟩ : ∃ x rest, d'.stack = x :: rest := by
    cases e : d'.stack with
    | nil => rw [e] at hm'; exact hm'.elim
    | cons x rest => exact ⟨x, rest, rfl⟩
  rw [hd] at hm'
  exact ⟨x, by rw [hd]; congr 1; exact eq_of_matches_map_some' hm'.2⟩

/-! ## Node inversions of counted runs -/

theorem rn_reg {r : Rinst} (run : RunN fs sevm d (.next (.reg r) f) o n) :
    ∃ d', Ninst.Run sevm d (.reg r) d' ∧ RunN fs sevm d' f o n := by
  cases run with
  | next h k => exact ⟨_, h, k⟩

theorem rn_push {xs : Bytes} {le : xs.length ≤ 32}
    (run : RunN fs sevm d (.next (.push xs le) f) o n) :
    ∃ d', Ninst.Run sevm d (.push xs le) d' ∧ RunN fs sevm d' f o n := by
  cases run with
  | next h k => exact ⟨_, h, k⟩

theorem rn_exec {x : Xinst} (run : RunN fs sevm d (.next (.exec x) f) o n) :
    ∃ d' n', Ninst.Run sevm d (.exec x) d' ∧ RunN fs sevm d' f o n' ∧ n = n' + 1 := by
  cases run with
  | next h k => exact ⟨_, _, h, k, rfl⟩

theorem rn_dest (run : RunN fs sevm d (.dest f) o n) (hs : d.stack = S) :
    ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n := by
  cases run with
  | dest h k => exact ⟨_, h.stack.symm.trans hs, k⟩

theorem PopBurn.stack1 {t t' : B256} (h : Devm.PopBurn [t'] d d') (hs : d.stack = t :: S) :
    d'.stack = S := by
  rw [St.self hs rfl] at h
  rw [(St.of_pop1 h).2]; rfl

theorem PopBurn.stack2 {t t' w w' : B256} (h : Devm.PopBurn [t', w'] d d')
    (hs : d.stack = t :: w :: S) : w = w' ∧ d'.stack = S := by
  rw [St.self hs rfl] at h
  obtain ⟨-, hw, e⟩ := St.of_pop2 h
  exact ⟨hw, by rw [e]; rfl⟩

theorem rn_branch {t w : B256} (run : RunN fs sevm d (.branch f g) o n)
    (hs : d.stack = t :: w :: S) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ RunN fs sevm d' g o n) := by
  cases run with
  | zero _ pop k =>
    obtain ⟨hw, hs'⟩ := PopBurn.stack2 pop hs
    exact .inl ⟨hw, _, hs', k⟩
  | succ _ _ hnz pop k =>
    obtain ⟨hw, hs'⟩ := PopBurn.stack2 pop hs
    exact .inr ⟨hw ▸ hnz, _, hs', k⟩

theorem rn_branchTo {t w : B256} {k : Nat} (hk : fs[k]? = some g)
    (run : RunN fs sevm d (.branchTo f k) o n) (hs : d.stack = t :: w :: S) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ RunN fs sevm d' g o n) := by
  cases run with
  | toZero _ pop k =>
    obtain ⟨hw, hs'⟩ := PopBurn.stack2 pop hs
    exact .inl ⟨hw, _, hs', k⟩
  | toSucc _ _ hnz hk' pop k =>
    rw [hk] at hk'
    cases hk'
    obtain ⟨hw, hs'⟩ := PopBurn.stack2 pop hs
    exact .inr ⟨hw ▸ hnz, _, hs', k⟩

theorem rn_jump {t : B256} {k : Nat} (hk : fs[k]? = some g) (run : RunN fs sevm d (.jump k) o n)
    (hs : d.stack = t :: S) : ∃ d', d'.stack = S ∧ RunN fs sevm d' g o n := by
  cases run with
  | jump _ hk' pop k =>
    rw [hk] at hk'
    cases hk'
    exact ⟨_, PopBurn.stack1 pop hs, k⟩

theorem rn_call {t : B256} {k : Nat} (hk : fs[k]? = some g)
    (run : RunN fs sevm d (.callNext k f) o n) (hs : d.stack = t :: S) :
    ∃ d₁, d₁.stack = S ∧
      ((∃ D n₁ n₂, RunN fs sevm d₁ g (.returned D) n₁ ∧ RunN fs sevm D f o n₂ ∧
          n = n₁ + n₂) ∨
        (∃ D, RunN fs sevm d₁ g (.halted D) n ∧ o = .halted D)) := by
  cases run with
  | callHalt _ hk' pop r =>
    rw [hk] at hk'
    cases hk'
    exact ⟨_, PopBurn.stack1 pop hs, .inr ⟨_, r, rfl⟩⟩
  | callRet _ hk' pop r k =>
    rw [hk] at hk'
    cases hk'
    exact ⟨_, PopBurn.stack1 pop hs, .inl ⟨_, _, _, r, k, rfl⟩⟩

theorem rn_ret {t : B256} (run : RunN fs sevm d .ret o n) (hs : d.stack = t :: S) :
    n = 0 ∧ ∃ D, o = .returned D ∧ D.stack = S := by
  cases run with
  | ret _ pop => exact ⟨rfl, _, rfl, PopBurn.stack1 pop hs⟩

theorem rn_last {l : Linst} (run : RunN fs sevm d (.last l) o n) : n = 0 := by
  cases run with
  | last _ => rfl

theorem rn_revert (run : RunN fs sevm d (.last .revert) o n) : False := by
  cases run with
  | last h => exact Linst.not_run_revert_ok h

/-! ## Crossing a call into a bounded entry -/

/-- A frame `[.unk, …, .unk, .ret]` matches any words with the return address last. -/
theorem frameMatches_unk_ret {ρ : B256} :
    ∀ {m : Nat} {X : List B256}, X.length = m + 1 →
      FrameMatches (X.getLast?.getD 0) (List.replicate m .unk ++ [.ret]) X
  | 0, [x], _ => List.Forall₂.cons rfl List.Forall₂.nil
  | m + 1, x :: y :: X, h => by
    have ih := frameMatches_unk_ret (ρ := ρ) (m := m) (X := y :: X) (by simpa using h)
    refine List.Forall₂.cons trivial ?_
    simp only [List.getLast?_cons_cons]
    exact ih
  | 0, [], h => by simp at h
  | 0, _ :: _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => by simp at h

end Blanc.Lift.BrainChain.SlhCount
