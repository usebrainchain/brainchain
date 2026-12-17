import Blanc.Lift.BrainChain.SlhCount.Setup

/-!
# The walk tactic

`rstep` takes one node of the counted run `run` whose state is the stack fact `hs : d.stack = S`,
replacing `d`, `hs` and `run` by their successors.  Each instruction has its own lemma, so a node
that does not match fails on the tree's constructors before any semantics is unfolded.  `rwalk`
repeats `rstep` until the run reaches a branch, a jump, a call, a return, a terminal instruction
or a call-family instruction.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S S' : List B256} {f : SFunc}
  {o : Outcome} {n : Nat}

theorem rs_add {x y : B256} (run : RunN fs sevm d (.next (.reg .add) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (x + y) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_add st hs, run'⟩

theorem rs_sub {x y : B256} (run : RunN fs sevm d (.next (.reg .sub) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (x - y) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_sub st hs, run'⟩

theorem rs_mul {x y : B256} (run : RunN fs sevm d (.next (.reg .mul) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (x * y) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_mul st hs, run'⟩

theorem rs_div {x y : B256} (run : RunN fs sevm d (.next (.reg .div) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (x / y) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_div st hs, run'⟩

theorem rs_and {x y : B256} (run : RunN fs sevm d (.next (.reg .and) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (x &&& y) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_and st hs, run'⟩

theorem rs_or {x y : B256} (run : RunN fs sevm d (.next (.reg .or) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (x ||| y) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_or st hs, run'⟩

theorem rs_shl {x y : B256} (run : RunN fs sevm d (.next (.reg .shl) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (y <<< x.toNat) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_shl st hs, run'⟩

theorem rs_shr {x y : B256} (run : RunN fs sevm d (.next (.reg .shr) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = (y >>> x.toNat) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_shr st hs, run'⟩

theorem rs_lt {x y : B256} (run : RunN fs sevm d (.next (.reg .lt) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = B256.ltCheck x y :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_lt st hs, run'⟩

theorem rs_gt {x y : B256} (run : RunN fs sevm d (.next (.reg .gt) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = B256.gtCheck x y :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_gt st hs, run'⟩

theorem rs_eq {x y : B256} (run : RunN fs sevm d (.next (.reg .eq) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = B256.eqCheck x y :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_eq st hs, run'⟩

theorem rs_iszero {x : B256} (run : RunN fs sevm d (.next (.reg .iszero) f) o n)
    (hs : d.stack = x :: S) :
    ∃ d', d'.stack = B256.eqCheck x 0 :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_iszero st hs, run'⟩

theorem rs_not {x : B256} (run : RunN fs sevm d (.next (.reg .not) f) o n)
    (hs : d.stack = x :: S) :
    ∃ d', d'.stack = (~~~ x) :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_not st hs, run'⟩

theorem rs_pop {x : B256} (run : RunN fs sevm d (.next (.reg .pop) f) o n)
    (hs : d.stack = x :: S) :
    ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_pop st hs, run'⟩

theorem rs_mstore {x y : B256} (run : RunN fs sevm d (.next (.reg .mstore) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_mstore st hs, run'⟩

theorem rs_mstore8 {x y : B256} (run : RunN fs sevm d (.next (.reg .mstore8) f) o n)
    (hs : d.stack = x :: y :: S) :
    ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_mstore8 st hs, run'⟩

theorem rs_calldataload {x : B256} (run : RunN fs sevm d (.next (.reg .calldataload) f) o n)
    (hs : d.stack = x :: S) :
    ∃ d', d'.stack = Sevm.dataWord sevm x :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_calldataload st hs, run'⟩

theorem rs_calldatasize (run : RunN fs sevm d (.next (.reg .calldatasize) f) o n)
    (hs : d.stack = S) :
    ∃ d', d'.stack = sevm.data.length.toB256 :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_calldatasize st hs, run'⟩

theorem rs_callvalue (run : RunN fs sevm d (.next (.reg .callvalue) f) o n)
    (hs : d.stack = S) :
    ∃ d', d'.stack = sevm.value :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_callvalue st hs, run'⟩

theorem rs_codecopy {x y z : B256} (run : RunN fs sevm d (.next (.reg .codecopy) f) o n)
    (hs : d.stack = x :: y :: z :: S) :
    ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_codecopy st hs, run'⟩

theorem rs_calldatacopy {x y z : B256} (run : RunN fs sevm d (.next (.reg .calldatacopy) f) o n)
    (hs : d.stack = x :: y :: z :: S) :
    ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_calldatacopy st hs, run'⟩

theorem rs_mload {x : B256} (run : RunN fs sevm d (.next (.reg .mload) f) o n)
    (hs : d.stack = x :: S) :
    ∃ d' w, d'.stack = w :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  obtain ⟨w, hw⟩ := sk_mload st hs
  exact ⟨d', w, hw, run'⟩

theorem rs_gas (run : RunN fs sevm d (.next (.reg .gas) f) o n)
    (hs : d.stack = S) :
    ∃ d' w, d'.stack = w :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  obtain ⟨w, hw⟩ := sk_gas st hs
  exact ⟨d', w, hw, run'⟩

theorem rs_returndatasize (run : RunN fs sevm d (.next (.reg .returndatasize) f) o n)
    (hs : d.stack = S) :
    ∃ d' w, d'.stack = w :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  obtain ⟨w, hw⟩ := sk_returndatasize st hs
  exact ⟨d', w, hw, run'⟩

theorem rs_dup {k : Fin 16} {w : B256} (run : RunN fs sevm d (.next (.reg (.dup k)) f) o n)
    (hs : d.stack = S) (hget : S[k.val]? = some w) :
    ∃ d', d'.stack = w :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_dup st hs hget, run'⟩

theorem rs_swap {k : Fin 16} (run : RunN fs sevm d (.next (.reg (.swap k)) f) o n)
    (hs : d.stack = S) (hsw : Jaune.List.swap S k.val = some S') :
    ∃ d', d'.stack = S' ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_reg run
  exact ⟨d', sk_swap st hs hsw, run'⟩

theorem rs_push {xs : Bytes} {le : xs.length ≤ 32}
    (run : RunN fs sevm d (.next (.push xs le) f) o n) (hs : d.stack = S) :
    ∃ d', d'.stack = xs.toB256 :: S ∧ RunN fs sevm d' f o n := by
  obtain ⟨d', st, run'⟩ := rn_push run
  exact ⟨d', sk_push st hs, run'⟩

theorem rs_staticcall (hsg : sevm.benvStat.rules.stateGas = none) {g t ii is oi os : B256}
    (run : RunN fs sevm d (.next (.exec .staticcall) f) o n)
    (hs : d.stack = g :: t :: ii :: is :: oi :: os :: S) :
    ∃ d' w n', d'.stack = w :: S ∧ RunN fs sevm d' f o n' ∧ n = n' + 1 := by
  obtain ⟨d', n', st, run', rfl⟩ := rn_exec run
  obtain ⟨w, hw⟩ := sk_staticcall hsg st hs
  exact ⟨d', w, n', hw, run', rfl⟩

theorem length_succ_split {α : Type} {Y : List α} {k : Nat} (h : Y.length = k + 1) :
    ∃ y Y', Y = y :: Y' ∧ Y'.length = k := by
  cases Y with
  | nil => simp at h
  | cons y Y' => exact ⟨y, Y', rfl, by simpa using h⟩

/-! ## Calls into certificate entries

The lemmas take the run and its stack first, so that the facts after them (`rfl` lookups into the
certificate) elaborate with the entry already known. -/

theorem rn_jump' {t : B256} {k : Nat} {g : SFunc} (run : RunN fs sevm d (.jump k) o n)
    (hs : d.stack = t :: S) (hk : fs[k]? = some g) :
    ∃ d', d'.stack = S ∧ RunN fs sevm d' g o n :=
  rn_jump hk run hs

theorem rn_branchTo' {t w : B256} {k : Nat} {g : SFunc} (run : RunN fs sevm d (.branchTo f k) o n)
    (hs : d.stack = t :: w :: S) (hk : fs[k]? = some g) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ RunN fs sevm d' f o n) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ RunN fs sevm d' g o n) :=
  rn_branchTo hk run hs

open Blanc.Lift.BrainChain.SlhLift in
/-- A call into an entry whose frame is its arguments over the return address: the callee runs
from the caller's stack below the return tag, and if it returns, it leaves `e.rets` words over the
caller's stack below the callee's frame. -/
theorem rn_callE (hsg : sevm.benvStat.rules.stateGas = none) {k : Nat} {e : Entry} {g : SFunc}
    {t : B256} (run : RunN prog sevm d (.callNext k f) o n) (hs : d.stack = t :: S)
    (he : cert.entries[k]? = some e) (hg : prog[k]? = some g)
    (hfr : e.frame = List.replicate (e.frame.length - 1) .unk ++ [.ret]) (hpos : 0 < e.frame.length)
    (hlen : (S.take e.frame.length).length = e.frame.length) :
    ∃ d₁, d₁.stack = S ∧
      ((∃ D Y n₁ n₂, RunN prog sevm d₁ g (.returned D) n₁ ∧
          D.stack = Y ++ S.drop e.frame.length ∧
          Y.length = e.rets ∧ RunN prog sevm D f o n₂ ∧ n = n₁ + n₂) ∨
        (∃ D, RunN prog sevm d₁ g (.halted D) n ∧ o = .halted D)) := by
  obtain ⟨d₁, hs₁, h⟩ := rn_call hg run hs
  refine ⟨d₁, hs₁, ?_⟩
  rcases h with ⟨D, n₁, n₂, callee, rest, hn⟩ | h
  · have hX : (S.take e.frame.length).length = (e.frame.length - 1) + 1 := by omega
    have hm := frameMatches_unk_ret (ρ := 0) hX
    rw [← hfr] at hm
    obtain ⟨Y, hY, hYl⟩ :=
      SFunc.RunP.entry_stack_below_noStateGas (fun h => h) cert_check hsg he hg
      (by rw [hs₁, List.take_append_drop]) hm callee.toRun
    exact .inl ⟨D, Y, n₁, n₂, callee, hY, hYl, rest, hn⟩
  · exact .inr h

open Blanc.Lift.BrainChain.SlhLift in
/-- A call into a table entry that cannot halt: it returns, within the table's bound. -/
theorem rn_callT (hsg : sevm.benvStat.rules.stateGas = none) {k b : Nat} {e : Entry} {g : SFunc}
    {t : B256} (run : RunN prog sevm d (.callNext k f) o n) (hs : d.stack = t :: S)
    (he : cert.entries[k]? = some e) (hg : prog[k]? = some g)
    (hfr : e.frame = List.replicate (e.frame.length - 1) .unk ++ [.ret]) (hpos : 0 < e.frame.length)
    (hb : tableBound table k = some b) (hnh : k ∈ noHalt)
    (hlen : (S.take e.frame.length).length = e.frame.length) :
    ∃ D Y n₂, D.stack = Y ++ S.drop e.frame.length ∧ Y.length = e.rets ∧
      RunN prog sevm D f o n₂ ∧ n₂ ≤ n ∧ n ≤ n₂ + b := by
  obtain ⟨d₁, -, ⟨D, Y, n₁, n₂, callee, hY, hYl, rest, rfl⟩ | ⟨D, callee, -⟩⟩ :=
    rn_callE hsg run hs he hg hfr hpos hlen
  · have hle := RunN.le_table table_ok hb hg callee
    exact ⟨D, Y, n₂, hY, hYl, rest, by omega, by omega⟩
  · exact (SFunc.RunP.not_halted_entry noHalt_ok hnh hg callee.toRun rfl).elim

open Blanc.Lift.BrainChain.SlhLift in
/-- A call into a table entry with bound 0 that cannot halt: it returns, making no call. -/
theorem rn_callT0 (hsg : sevm.benvStat.rules.stateGas = none) {k : Nat} {e : Entry} {g : SFunc}
    {t : B256} (run : RunN prog sevm d (.callNext k f) o n) (hs : d.stack = t :: S)
    (he : cert.entries[k]? = some e) (hg : prog[k]? = some g)
    (hfr : e.frame = List.replicate (e.frame.length - 1) .unk ++ [.ret]) (hpos : 0 < e.frame.length)
    (hb : tableBound table k = some 0) (hnh : k ∈ noHalt)
    (hlen : (S.take e.frame.length).length = e.frame.length) :
    ∃ D Y, D.stack = Y ++ S.drop e.frame.length ∧ Y.length = e.rets ∧
      RunN prog sevm D f o n := by
  obtain ⟨D, Y, n₂, hY, hYl, rest, h1, h2⟩ := rn_callT hsg run hs he hg hfr hpos hb hnh hlen
  obtain rfl : n₂ = n := by omega
  exact ⟨D, Y, hY, hYl, rest⟩

end Blanc.Lift.BrainChain.SlhCount

set_option hygiene false in
/-- One node of the counted run `run` from the stack fact `hs : d.stack = _`. -/
macro "rstep" : tactic => `(tactic| first
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_push run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_dup run hs rfl
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_swap run hs rfl
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h'
     dsimp only [Fin.val, List.set] at hs)
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_pop run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rn_dest run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_add run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_mstore run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_and run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_mload run hs
     clear run hs; (try clear d); obtain ⟨d, _, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_shr run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_iszero run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_not run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_sub run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_lt run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_eq run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_shl run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_calldataload run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_or run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_gt run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_calldatasize run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_returndatasize run hs
     clear run hs; (try clear d); obtain ⟨d, _, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_mul run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_mstore8 run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_gas run hs
     clear run hs; (try clear d); obtain ⟨d, _, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_codecopy run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_calldatacopy run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_div run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h')
  | (have h' := Blanc.Lift.BrainChain.SlhCount.rs_callvalue run hs
     clear run hs; (try clear d); obtain ⟨d, hs, run⟩ := h'))

/-- Repeat `rstep` until the run reaches a node it does not take. -/
macro "rwalk" : tactic => `(tactic| repeat rstep)

set_option hygiene false in
/-- Split the words `Y` a call returned (`hY : Y.length = r`) and normalize `hs`. -/
macro "rsplitY" : tactic => `(tactic| (
  dsimp only at hY
  repeat (have h'' := Blanc.Lift.BrainChain.SlhCount.length_succ_split hY
          clear hY
          obtain ⟨_, Y, rfl, hY⟩ := h'')
  obtain rfl := List.length_eq_zero_iff.mp hY
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append] at hs))

set_option hygiene false in
/-- Cross a call into a table entry with bound 0 that cannot halt. -/
macro "rcall0" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.rn_callT0 hsg run hs rfl rfl rfl (Nat.zero_lt_succ _)
    rfl (List.mem_of_elem_eq_true rfl) rfl
  clear run hs; try clear d
  obtain ⟨d, Y, hs, hY, run⟩ := h'
  rsplitY
  clear hY))

set_option hygiene false in
/-- Cross a call into a table entry that cannot halt, keeping the count bounds `hn1 hn2`. -/
macro "rcallb" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.rn_callT hsg run hs rfl rfl rfl (Nat.zero_lt_succ _)
    rfl (List.mem_of_elem_eq_true rfl) rfl
  clear run hs; try clear d
  obtain ⟨d, Y, _, hs, hY, run, hn1, hn2⟩ := h'
  dsimp only at hn2
  rsplitY
  clear hY))

set_option hygiene false in
/-- Take a jump. -/
macro "rjump" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.rn_jump' run hs rfl
  clear run hs; try clear d
  obtain ⟨d, hs, run⟩ := h'))

set_option hygiene false in
/-- Split at a conditional jump into an entry; `hw` is the condition's fact in each case. -/
macro "rbranchTo" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.rn_branchTo' run hs rfl
  clear run hs; try clear d
  rcases h' with ⟨hw, d, hs, run⟩ | ⟨hw, d, hs, run⟩))

set_option hygiene false in
/-- Split at a conditional jump within the tree. -/
macro "rbranch" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.rn_branch run hs
  clear run hs; try clear d
  rcases h' with ⟨hw, d, hs, run⟩ | ⟨hw, d, hs, run⟩))

set_option hygiene false in
/-- A dead path: walk to its `REVERT`. -/
macro "rdead" : tactic => `(tactic| (
  repeat (first | rstep | rjump)
  exact (Blanc.Lift.BrainChain.SlhCount.rn_revert run).elim))

set_option hygiene false in
/-- A `STATICCALL`: one counted call. -/
macro "rexec" : tactic => `(tactic| (
  have h' := Blanc.Lift.BrainChain.SlhCount.rs_staticcall hsg run hs
  clear run hs; try clear d
  obtain ⟨d, _, _, hs, run, rfl⟩ := h'))

set_option hygiene false in
/-- The run returns here: `RET` with the return address on top. -/
macro "rret" : tactic => `(tactic| (
  obtain ⟨rfl, _, rfl, hD⟩ := Blanc.Lift.BrainChain.SlhCount.rn_ret run hs))

open Lean Elab Tactic Meta in
/-- `rwalk_to t` steps the run `run` until its tree is the constant `t`. -/
elab "rwalk_to " c:ident : tactic => do
  let target ← realizeGlobalConstNoOverloadWithInfo c
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "rwalk_to: no fuel left"
    | fuel + 1 => do
      let stop ← withMainContext do
        let decl ← getLocalDeclFromUserName `run
        let ty ← instantiateMVars decl.type
        let args := ty.getAppArgs
        return args.size > 3 && args[3]!.isConstOf target
      if stop then return
      evalTactic (← `(tactic| rstep))
      loop fuel
  loop 100000
