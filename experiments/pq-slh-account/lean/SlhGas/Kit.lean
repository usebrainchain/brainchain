import Blanc.Lift.BrainChain.SlhGas.Sha
import Blanc.Lift.BrainChain.SlhCount.Tactic

/-!
# The gas walk

`xstep` takes one node of the run `run : RunX fs sevm d f o` whose state carries the stack fact
`hs : d.stack = S` and the readiness `hr : Ready d`, and grows the running charge
`hg : adj d₀ = adj d + K` by the node's exact charge.  Instruction charges come from
`Cost.lean`; the state's base (its world and access sets) is carried by the inversions `ri_*`,
which keep it fixed, so `Ready` passes through every step; `ready_staticcall_sha` carries it
across a SHA-256 call.  A call's charge is known once its flag is known to be nonzero, so the
call step leaves it as the premise `hok`.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f g : SFunc} {o : Outcome}

theorem acc_step {a x y c K : Nat} (hg : a = x + K) (hc : x = y + c) : a = y + (c + K) := by
  omega

theorem acc_join {a x y z c K L : Nat} (hg : a = x + K) (hc : x = y + c) (h2 : y = z + L) :
    a = z + (L + (c + K)) := by
  omega

theorem rx_next {n : Ninst} (run : RunX fs sevm d (.next n f) o) :
    ∃ d', Ninst.Run sevm d n d' ∧ RunX fs sevm d' f o := by
  cases run with
  | next h k => exact ⟨_, h, k⟩

theorem ready_St {b : Devm} {S : List B256} {M : Mem} {G : Nat} (hr : Ready b) :
    Ready (St b S M G) := hr

theorem adj_burnBy {c : Nat} {a b : Devm} (h : Devm.BurnBy c a b) : adj a = adj b + c := by
  have hg : a.gasLeft = b.gasLeft + c := h.gasLeft
  have hm : a.memory = b.memory := h.memory
  unfold adj phi; rw [hg, hm]; omega

theorem adj_popBurnBy {c : Nat} {ws : List B256} {a b : Devm} (h : Devm.PopBurnBy ws c a b) :
    adj a = adj b + c := by
  have hg : a.gasLeft = b.gasLeft + c := h.gasLeft
  have hm : a.memory = b.memory := h.memory
  unfold adj phi; rw [hg, hm]; omega

theorem ready_of_rel {a b : Devm} (hs : a.state = b.state)
    (ha : a.accessedAddresses = b.accessedAddresses) (hr : Ready a) : Ready b := by
  refine ⟨?_, ha ▸ hr.2⟩
  rw [getCode_eq_of_state_eq hs.symm 2]
  exact hr.1

theorem ready_burnBy {c : Nat} {a b : Devm} (h : Devm.BurnBy c a b) (hr : Ready a) : Ready b :=
  ready_of_rel h.state h.accessedAddresses hr

theorem ready_popBurnBy {c : Nat} {ws : List B256} {a b : Devm} (h : Devm.PopBurnBy ws c a b)
    (hr : Ready a) : Ready b :=
  ready_of_rel h.state h.accessedAddresses hr

/-! ## Instruction steps -/

theorem xs_push {xs : Bytes} {le : xs.length ≤ 32} (run : RunX fs sevm d (.next (.push xs le) f) o)
    (hs : d.stack = S) (hr : Ready d) :
    ∃ d', d'.stack = xs.toB256 :: S ∧ adj d = adj d' + (if xs = [] then 2 else 3) ∧ Ready d' ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_push h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_push h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_dup {k : Fin 16} {w : B256} (run : RunX fs sevm d (.next (.reg (.dup k)) f) o)
    (hs : d.stack = S) (hget : S[k.val]? = some w) (hr : Ready d) :
    ∃ d', d'.stack = w :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_dup h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_dup hget h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_swap {k : Fin 16} {S' : List B256} (run : RunX fs sevm d (.next (.reg (.swap k)) f) o)
    (hs : d.stack = S) (hsw : Jaune.List.swap S k.val = some S') (hr : Ready d) :
    ∃ d', d'.stack = S' ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_swap h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_swap hsw h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_add {x y : B256} (run : RunX fs sevm d (.next (.reg .add) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (x + y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_add h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_add h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_sub {x y : B256} (run : RunX fs sevm d (.next (.reg .sub) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (x - y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_sub h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_sub h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_mul {x y : B256} (run : RunX fs sevm d (.next (.reg .mul) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (x * y) :: S ∧ adj d = adj d' + 5 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mul h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_mul h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_div {x y : B256} (run : RunX fs sevm d (.next (.reg .div) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (x / y) :: S ∧ adj d = adj d' + 5 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_div h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_div h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_and {x y : B256} (run : RunX fs sevm d (.next (.reg .and) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (x &&& y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_and h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_and h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_or {x y : B256} (run : RunX fs sevm d (.next (.reg .or) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (x ||| y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_or h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_or h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_xor {x y : B256} (run : RunX fs sevm d (.next (.reg .xor) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (x ^^^ y) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_xor h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_xor h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_shl {x y : B256} (run : RunX fs sevm d (.next (.reg .shl) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (y <<< x.toNat) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_shl h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_shl h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_shr {x y : B256} (run : RunX fs sevm d (.next (.reg .shr) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = (y >>> x.toNat) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_shr h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_shr h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_lt {x y : B256} (run : RunX fs sevm d (.next (.reg .lt) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = B256.ltCheck x y :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_lt h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_lt h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_gt {x y : B256} (run : RunX fs sevm d (.next (.reg .gt) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = B256.gtCheck x y :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_gt h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_gt h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_eq {x y : B256} (run : RunX fs sevm d (.next (.reg .eq) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = B256.eqCheck x y :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_eq h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_eq h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_iszero {x : B256} (run : RunX fs sevm d (.next (.reg .iszero) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) :
    ∃ d', d'.stack = B256.eqCheck x 0 :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_iszero h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_iszero h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_not {x : B256} (run : RunX fs sevm d (.next (.reg .not) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) :
    ∃ d', d'.stack = (~~~ x) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_not h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_not h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_pop {x : B256} (run : RunX fs sevm d (.next (.reg .pop) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_pop h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_pop h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_mstore {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mstore h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_mstore h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_mstore8 {x y : B256} (run : RunX fs sevm d (.next (.reg .mstore8) f) o)
    (hs : d.stack = x :: y :: S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mstore8 h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_mstore8 h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_calldataload {x : B256} (run : RunX fs sevm d (.next (.reg .calldataload) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) :
    ∃ d', d'.stack = Sevm.dataWord sevm x :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_calldataload h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_calldataload h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_calldatasize  (run : RunX fs sevm d (.next (.reg .calldatasize) f) o)
    (hs : d.stack = S) (hr : Ready d) :
    ∃ d', d'.stack = sevm.data.length.toB256 :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_calldatasize h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_calldatasize h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_callvalue  (run : RunX fs sevm d (.next (.reg .callvalue) f) o)
    (hs : d.stack = S) (hr : Ready d) :
    ∃ d', d'.stack = sevm.value :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_callvalue h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_callvalue h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_codecopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .codecopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_codecopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_codecopy h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_calldatacopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .calldatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_calldatacopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_calldatacopy h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_returndatacopy {x y z : B256} (run : RunX fs sevm d (.next (.reg .returndatacopy) f) o)
    (hs : d.stack = x :: y :: z :: S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + (3 + 3 * ceilDiv z.toNat 32) ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_returndatacopy h hs
  rw [St.self hs rfl] at h
  obtain ⟨_, _, rfl⟩ := ri_returndatacopy h
  exact ⟨_, rfl, hc, ready_St hr, run'⟩

theorem xs_mload {x : B256} (run : RunX fs sevm d (.next (.reg .mload) f) o)
    (hs : d.stack = x :: S) (hr : Ready d) :
    ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_mload h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_mload h
  exact ⟨_, _, rfl, hc, ready_St hr, run'⟩

theorem xs_gas  (run : RunX fs sevm d (.next (.reg .gas) f) o)
    (hs : d.stack = S) (hr : Ready d) :
    ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_gas h
  rw [St.self hs rfl] at h
  obtain ⟨_, _, rfl⟩ := ri_gas h
  exact ⟨_, _, rfl, hc, ready_St hr, run'⟩

theorem xs_returndatasize  (run : RunX fs sevm d (.next (.reg .returndatasize) f) o)
    (hs : d.stack = S) (hr : Ready d) :
    ∃ d' w, d'.stack = w :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  have hc := cost_returndatasize h
  rw [St.self hs rfl] at h
  obtain ⟨_, rfl⟩ := ri_returndatasize h
  exact ⟨_, _, rfl, hc, ready_St hr, run'⟩

theorem xs_push0 {le : ([] : Bytes).length ≤ 32} (run : RunX fs sevm d (.next (.push [] le) f) o)
    (hs : d.stack = S) (hr : Ready d) :
    ∃ d', d'.stack = Bytes.toB256 [] :: S ∧ adj d = adj d' + 2 ∧ Ready d' ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', e, hc, hr', run'⟩ := xs_push run hs hr
  exact ⟨d', e, by simpa only [↓reduceIte] using hc, hr', run'⟩

theorem xs_pushn {b : UInt8} {bs : Bytes} {le : (b :: bs).length ≤ 32}
    (run : RunX fs sevm d (.next (.push (b :: bs) le) f) o) (hs : d.stack = S) (hr : Ready d) :
    ∃ d', d'.stack = Bytes.toB256 (b :: bs) :: S ∧ adj d = adj d' + 3 ∧ Ready d' ∧
      RunX fs sevm d' f o := by
  obtain ⟨d', e, hc, hr', run'⟩ := xs_push run hs hr
  simp only [reduceCtorEq, ↓reduceIte] at hc
  exact ⟨d', e, hc, hr', run'⟩

/-! ## Control steps -/

theorem xn_dest (run : RunX fs sevm d (.dest f) o) (hs : d.stack = S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 1 ∧ Ready d' ∧ RunX fs sevm d' f o := by
  cases run with
  | dest h k =>
    have e : d.stack = _ := h.stack
    exact ⟨_, e.symm.trans hs, adj_burnBy h, ready_burnBy h hr, k⟩

theorem xn_branch {t w : B256} (run : RunX fs sevm d (.branch f g) o)
    (hs : d.stack = t :: w :: S) (hr : Ready d) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ RunX fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ RunX fs sevm d' g o) := by
  cases run with
  | zero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    exact .inl ⟨hw, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, k⟩
  | succ _ _ hnz pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    exact .inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, k⟩

theorem xn_branchTo {t w : B256} {k : Nat} (hk : fs[k]? = some g)
    (run : RunX fs sevm d (.branchTo f k) o) (hs : d.stack = t :: w :: S) (hr : Ready d) :
    (w = 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ RunX fs sevm d' f o) ∨
      (w ≠ 0 ∧ ∃ d', d'.stack = S ∧ adj d = adj d' + 10 ∧ Ready d' ∧ RunX fs sevm d' g o) := by
  cases run with
  | toZero _ pop k =>
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    exact .inl ⟨hw, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, k⟩
  | toSucc _ _ hnz hk' pop k =>
    rw [hk] at hk'
    cases hk'
    obtain ⟨hw, hs'⟩ := SlhCount.PopBurn.stack2 (Devm.PopBurn.of_popBurnBy pop) hs
    exact .inr ⟨hw ▸ hnz, _, hs', adj_popBurnBy pop, ready_popBurnBy pop hr, k⟩

theorem xn_jump {t : B256} {k : Nat} (hk : fs[k]? = some g) (run : RunX fs sevm d (.jump k) o)
    (hs : d.stack = t :: S) (hr : Ready d) :
    ∃ d', d'.stack = S ∧ adj d = adj d' + 8 ∧ Ready d' ∧ RunX fs sevm d' g o := by
  cases run with
  | jump _ hk' pop k =>
    rw [hk] at hk'
    cases hk'
    exact ⟨_, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      ready_popBurnBy pop hr, k⟩

theorem xn_call {t : B256} {k : Nat} (hk : fs[k]? = some g)
    (run : RunX fs sevm d (.callNext k f) o) (hs : d.stack = t :: S) (hr : Ready d) :
    ∃ d₁, d₁.stack = S ∧ adj d = adj d₁ + 8 ∧ Ready d₁ ∧
      ((∃ D, RunX fs sevm d₁ g (.returned D) ∧ RunX fs sevm D f o) ∨
        (∃ D, RunX fs sevm d₁ g (.halted D) ∧ o = .halted D)) := by
  cases run with
  | callHalt _ hk' pop r =>
    rw [hk] at hk'
    cases hk'
    exact ⟨_, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      ready_popBurnBy pop hr, .inr ⟨_, r, rfl⟩⟩
  | callRet _ hk' pop r k =>
    rw [hk] at hk'
    cases hk'
    exact ⟨_, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      ready_popBurnBy pop hr, .inl ⟨_, r, k⟩⟩

theorem xn_ret {t : B256} (run : RunX fs sevm d .ret o) (hs : d.stack = t :: S) (hr : Ready d) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ adj d = adj D + 8 ∧ Ready D := by
  cases run with
  | ret _ pop =>
    exact ⟨_, rfl, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      ready_popBurnBy pop hr⟩

theorem xn_revert (run : RunX fs sevm d (.last .revert) o) : False := by
  cases run with
  | last h => exact Linst.not_run_revert_ok h

/-- A `STATICCALL` to SHA-256: the frame stays ready, and the step's charge is exact once its
flag `w` is known to be nonzero. -/
theorem xn_sha {g' t ii is oi os : B256} (ht : t = 2)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hfork : CoveredFork sevm.benvStat.fork)
    (run : RunX fs sevm d (.next (.exec .staticcall) f) o)
    (hs : d.stack = g' :: t :: ii :: is :: oi :: os :: S) (hr : Ready d) :
    ∃ d' w, d'.stack = w :: S ∧ (w ≠ 0 → adj d = adj d' + (100 + shaCost is.toNat)) ∧
      Ready d' ∧ RunX fs sevm d' f o := by
  obtain ⟨d', h, run'⟩ := rx_next run
  rw [ht] at hs
  obtain ⟨w, hw⟩ := SlhCount.sk_staticcall (hfork.rules_stateGas_none) h hs
  exact ⟨d', w, hw, fun hw0 => (cost_staticcall_sha hr hpre hfork hs h hw hw0).1,
    ready_staticcall_sha hr hpre hfork hs h, run'⟩

/-! ## Tactics -/

set_option hygiene false in
macro "xfin" : tactic => `(tactic| (replace hg := acc_step hg hc; clear hc; try simp only [Nat.reduceAdd] at hg))

set_option hygiene false in
macro "xstep" : tactic => `(tactic| first
  | (have h' := xs_pushn run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_push0 run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_dup run hs rfl hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_swap run hs rfl hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin
     dsimp only [Fin.val, List.set] at hs)
  | (have h' := xn_dest run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_mload run hs hr
     clear run hs hr; obtain ⟨d, _, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_gas run hs hr
     clear run hs hr; obtain ⟨d, _, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_returndatasize run hs hr
     clear run hs hr; obtain ⟨d, _, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_add run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_sub run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_mul run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_div run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_and run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_or run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_xor run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_shl run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_shr run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_lt run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_gt run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_eq run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_iszero run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_not run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_pop run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_mstore run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_mstore8 run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_calldataload run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_calldatasize run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_callvalue run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_codecopy run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_calldatacopy run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin)
  | (have h' := xs_returndatacopy run hs hr
     clear run hs hr; obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin))

/-- Repeat `xstep` until the run reaches a node it does not take. -/
macro "xwalk" : tactic => `(tactic| repeat xstep)

set_option hygiene false in
/-- Take a jump. -/
macro "xjump" : tactic => `(tactic| (
  have h' := xn_jump rfl run hs hr
  clear run hs hr
  obtain ⟨d, hs, hc, hr, run⟩ := h'; xfin))

set_option hygiene false in
/-- Split at a conditional jump within the tree. -/
macro "xbranch" : tactic => `(tactic| (
  have h' := xn_branch run hs hr
  clear run hs hr
  rcases h' with ⟨hw, d, hs, hc, hr, run⟩ | ⟨hw, d, hs, hc, hr, run⟩ <;> xfin))

set_option hygiene false in
/-- Split at a conditional jump into an entry; `hw` is the condition's fact in each case. -/
macro "xbranchTo" : tactic => `(tactic| (
  have h' := xn_branchTo rfl run hs hr
  clear run hs hr
  rcases h' with ⟨hw, d, hs, hc, hr, run⟩ | ⟨hw, d, hs, hc, hr, run⟩ <;> xfin))

set_option hygiene false in
/-- A dead path: walk to its `REVERT`. -/
macro "xdead" : tactic => `(tactic| (
  repeat (first | xstep | xjump)
  exact (xn_revert run).elim))

set_option hygiene false in
/-- The run returns here. -/
macro "xret" : tactic => `(tactic| (
  have h' := xn_ret run hs hr
  clear run hs hr
  obtain ⟨D, rfl, hD, hc, hr⟩ := h'; xfin))

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic _root_.Lean.Meta in
/-- `xwalk_to t` steps the run `run` until its tree is the constant `t`. -/
elab "xwalk_to " c:ident : tactic => do
  let target ← realizeGlobalConstNoOverloadWithInfo c
  let rec loop : Nat → TacticM Unit
    | 0 => throwError "xwalk_to: no fuel left"
    | fuel + 1 => do
      let stop ← withMainContext do
        let decl ← getLocalDeclFromUserName `run
        let ty ← instantiateMVars decl.type
        let args := ty.getAppArgs
        return args.size > 3 && args[3]!.isConstOf target
      if stop then return
      evalTactic (← `(tactic| xstep))
      loop fuel
  loop 100000

end Blanc.Lift.BrainChain.SlhGas
