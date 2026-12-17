import Blanc.Lift.BrainChain.SlhCap.Code
import Blanc.Lift.BrainChain.SlhCap.Arith
import Blanc.Lift.InvWalk
import Blanc.Lift.InvWalkOps
import Blanc.Lift.VyperArraySlot
import Blanc.LadderBase
import Blanc.Compiled
import Blanc.ConcreteRun

/-!
# The 3,300-step cap of the SLH-DSA verifier, on its compiled bytes

`code` is the 19,911-byte runtime of `SlhDsaSha2192sCapped` (`Code.lean`, SHA-256
ee66b01aac065e2b5d82d7846c41c6bdb7ea2ceaaab2af985e612b49e36562b4).  Its private function
`_admit` starts at pc 0x1d34; the layer loop calls it before it walks each hypertree layer's
WOTS+ chains, with the layer's `lengths` word `L`, the running step total `T` and the return
address `R` on the stack.

* `cap_refuses`: when the new total `capWord L T` exceeds 3,300, a successful run from 0x1d34
  is exactly the RETURN at 0x1d66 of the state the straight-line block reaches: the stack the
  block built, memory with word 0 cleared, and every non-machine field (world, logs, refunds,
  accessed sets) as it was at 0x1d34.  No other instruction runs, so no hashing and no call.
* `cap_refuses_false`: that run returns the 32-byte word 0, which `verifyDigest` callers decode
  as `false`, and leaves the world untouched.
* `cap_continues`: when the new total is at most 3,300 the block jumps to `R` with the new
  total in place of its three arguments and memory unchanged.
* With `Arith.lean`, `capWord L T = T + layerSteps L` for `T ≤ 3300`, and every layer adds a
  multiple of 15 steps.
-/

namespace Blanc.Lift.BrainChain.SlhCap

open Jaune Blanc Blanc.Lift

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- One non-jump instruction of a successful run, inverted to the step it made. -/
theorem nx {pc : Nat} {sevm : Sevm} {pre post : Devm} (n : Ninst)
    (exc : Exec pc sevm pre (.ok post)) (h : Ninst.At sevm.code pc n) :
    ∃ d, Ninst.Run sevm pre n d ∧ Nonempty (Exec (pc + n.size) sevm d (.ok post)) := by
  obtain ⟨d, e, r, -⟩ := Ninst.run_of_at exc h
  exact ⟨d, r, ⟨e⟩⟩

set_option hygiene false in
/-- Step over the instruction `n` at the current pc, inverted by the lemma `inv`. -/
macro "nstep " n:term:max inv:term:max : tactic => `(tactic| (
  obtain ⟨_, run, ⟨exc⟩⟩ := nx $n exc (by rw [hcode]; unfold Ninst.At; kernel_rfl)
  obtain ⟨_, rfl⟩ := $inv run))

set_option hygiene false in
/-- The straight-line part of the check: pc 0x1d34 (JUMPDEST) to the JUMPI at 0x1d5f. -/
macro "cap_block" : tactic => `(tactic| (
  obtain ⟨_, exc, burn, -, -⟩ := jumpdest_at_exact exc
    (by rw [hcode]; unfold Jinst.At; kernel_rfl)
  rw [St.of_burn burn] at exc
  nstep (.push [0x08] (by decide)) ri_push
  nstep (.reg (.dup 1)) (ri_dup (by exact rfl))
  nstep (.reg (.swap 0)) (ri_swap (by exact rfl))
  nstep (.reg .shr) ri_shr
  nstep (.push [0x0f] (by decide)) ri_push
  nstep (.reg (.swap 0)) (ri_swap (by exact rfl))
  nstep (.reg (.dup 1)) (ri_dup (by exact rfl))
  nstep (.reg .and) ri_and
  nstep (.push [0x04] (by decide)) ri_push
  nstep (.reg (.dup 3)) (ri_dup (by exact rfl))
  nstep (.reg (.swap 0)) (ri_swap (by exact rfl))
  nstep (.reg .shr) ri_shr
  nstep (.reg (.dup 2)) (ri_dup (by exact rfl))
  nstep (.reg .and) ri_and
  nstep (.reg .add) ri_add
  nstep (.reg (.swap 0)) (ri_swap (by exact rfl))
  nstep (.reg (.dup 2)) (ri_dup (by exact rfl))
  nstep (.reg .and) ri_and
  nstep (.reg .add) ri_add
  nstep (.push [0x0f, 0xff] (by decide)) ri_push
  nstep (.reg (.dup 2)) (ri_dup (by exact rfl))
  nstep (.reg .and) ri_and
  nstep (.reg .sub) ri_sub
  nstep (.reg (.dup 2)) (ri_dup (by exact rfl))
  nstep (.reg .add) ri_add
  nstep (.push [0x2d] (by decide)) ri_push
  nstep (.reg .add) ri_add
  nstep (.push [0x0c, 0xe4] (by decide)) ri_push
  nstep (.reg (.dup 1)) (ri_dup (by exact rfl))
  nstep (.reg .gt) ri_gt
  nstep (.reg .iszero) ri_iszero
  nstep (.push [0x1d, 0x67] (by decide)) ri_push))

/-- **The cap refuses.**  If the layer would take the walk past 3,300 steps, a successful run
from the check is the RETURN at 0x1d66 of the state the block reaches, and nothing else. -/
theorem cap_refuses {sevm : Sevm} {devm post : Devm} {L T R : B256} {rest : List B256}
    (hcode : sevm.code = code) (hstack : devm.stack = L :: T :: R :: rest)
    (hover : 3300 < (capWord L T).toNat)
    (exc : Exec 0x1d34 sevm devm (.ok post)) :
    ∃ G, Linst.run sevm
      (St devm (0 :: 32 :: capWord L T :: L :: T :: R :: rest)
        (devm.memory.write 0 (0 : B256).toBytes) G) .return_ = .ok post := by
  rw [St.self hstack rfl] at exc
  cap_block
  rcases jumpi_at_exact exc (by rw [hcode]; unfold Jinst.At; kernel_rfl) with
    ⟨_, _, exc, pop, -, -⟩ | ⟨_, _, _, exc, pop, -, -, hy, -⟩
  · obtain ⟨-, -, e⟩ := St.of_pop2 pop
    rw [e] at exc
    nstep (.push [] (by decide)) ri_push
    nstep (.push [] (by decide)) ri_push
    nstep (.reg .mstore) ri_mstore
    nstep (.push [0x20] (by decide)) ri_push
    nstep (.push [] (by decide)) ri_push
    exact ⟨_, Linst.run_of_at exc (by rw [hcode]; unfold Linst.At; kernel_rfl)⟩
  · obtain ⟨-, hw, -⟩ := St.of_pop2 pop
    exact absurd (hw.symm.trans (B256.eqCheck_eq_zero_iff.mpr
      (B256.gtCheck_ne_zero_of_toNat_lt (by exact hover)))) hy

/-- The refusal returns ABI `false` (the 32-byte word 0) and changes no world state. -/
theorem cap_refuses_false {sevm : Sevm} {devm post : Devm} {L T R : B256} {rest : List B256}
    (hcode : sevm.code = code) (hstack : devm.stack = L :: T :: R :: rest)
    (hover : 3300 < (capWord L T).toNat)
    (exc : Exec 0x1d34 sevm devm (.ok post)) :
    post.output = (0 : B256).toBytes ∧ post.state = devm.state := by
  obtain ⟨G, hrun⟩ := cap_refuses hcode hstack hover exc
  obtain ⟨hout, -⟩ := of_run_return_val (fs := []) (i := 0) (n := 32) (xs := [])
    (pref_append ([0, 32] : List B256) _) (Func.Run.last hrun)
  refine ⟨?_, ?_⟩
  · rw [hout]
    exact Mem.read_write_word_self devm.memory 0 0
  · simp only [Linst.run] at hrun
    rcases Except.bind_eq_ok hrun with ⟨⟨_, s₁⟩, h1, run₁⟩
    rcases Except.bind_eq_ok run₁ with ⟨⟨_, s₂⟩, h2, run₂⟩
    rcases Except.bind_eq_ok run₂ with ⟨s₃, h3, run₃⟩
    rcases Devm.pop_of_popToNat_val h1 with ⟨_, p1, rfl⟩
    rcases Devm.pop_of_popToNat_val h2 with ⟨_, p2, rfl⟩
    have hb := Devm.burn_of_chargeGas h3
    injection run₃ with hr
    rw [← hr]
    exact ((p1.state.trans p2.state).trans hb.state).symm

/-- **The cap admits.**  If the new total is at most 3,300, a successful run from the check
continues at the return address with the new total on the stack and memory unchanged. -/
theorem cap_continues {sevm : Sevm} {devm post : Devm} {L T R : B256} {rest : List B256}
    (hcode : sevm.code = code) (hstack : devm.stack = L :: T :: R :: rest)
    (hle : (capWord L T).toNat ≤ 3300)
    (exc : Exec 0x1d34 sevm devm (.ok post)) :
    ∃ G, Nonempty (Exec R.toNat sevm (St devm (capWord L T :: rest) devm.memory G) (.ok post)) := by
  rw [St.self hstack rfl] at exc
  cap_block
  rcases jumpi_at_exact exc (by rw [hcode]; unfold Jinst.At; kernel_rfl) with
    ⟨_, _, exc, pop, -, -⟩ | ⟨_, _, _, exc, pop, -, -, hy, -⟩
  · obtain ⟨-, hw, -⟩ := St.of_pop2 pop
    exact absurd hw (B256.eqCheck_ne_zero_iff.mpr
      (B256.gtCheck_eq_zero_of_toNat_le (by exact hle)))
  · obtain ⟨hx, -, e⟩ := St.of_pop2 pop
    subst hx
    rw [e] at exc
    obtain ⟨_, exc, burn, -, -⟩ := jumpdest_at_exact exc
      (by rw [hcode]; unfold Jinst.At; kernel_rfl)
    rw [St.of_burn burn] at exc
    nstep (.reg (.swap 2)) (ri_swap (by exact rfl))
    nstep (.reg (.swap 1)) (ri_swap (by exact rfl))
    nstep (.reg .pop) ri_pop
    nstep (.reg .pop) ri_pop
    obtain ⟨_, _, exc, pop, -, -, -⟩ := jump_at_exact exc
      (by rw [hcode]; unfold Jinst.At; kernel_rfl)
    obtain ⟨rfl, e⟩ := St.of_pop1 pop
    rw [e] at exc
    exact ⟨_, ⟨exc⟩⟩

/-! ## The call in the layer loop

`_layers` keeps its running step total two slots below the `lengths` word that `_lengths` has
just returned.  At pc 0x07b7 it calls the check with `L = s0`, `T = s2` and return address
0x07c0, and on return stores the new total back into that slot. -/

set_option hygiene false in
/-- pc 0x07b7 to the jump into the check. -/
macro "layer_call" : tactic => `(tactic| (
  rw [St.self hstack rfl] at exc
  nstep (.push [0x07, 0xc0] (by decide)) ri_push
  nstep (.reg (.dup 3)) (ri_dup (by exact rfl))
  nstep (.reg (.dup 2)) (ri_dup (by exact rfl))
  nstep (.push [0x1d, 0x34] (by decide)) ri_push
  obtain ⟨_, _, exc, pop, -, -, -⟩ := jump_at_exact exc
    (by rw [hcode]; unfold Jinst.At; kernel_rfl)
  obtain ⟨hx, e⟩ := St.of_pop1 pop
  subst hx
  rw [e] at exc))

/-- **The layer loop refuses.**  If the loop's running total `s2` plus the steps of the layer
whose `lengths` word is `s0` exceeds 3,300, a successful run from the call returns ABI `false`
and changes no world state. -/
theorem cap_layer_refuses {sevm : Sevm} {devm post : Devm} {s0 s1 s2 : B256} {rest : List B256}
    (hcode : sevm.code = code) (hstack : devm.stack = s0 :: s1 :: s2 :: rest)
    (hover : 3300 < (capWord s0 s2).toNat)
    (exc : Exec 0x07b7 sevm devm (.ok post)) :
    post.output = (0 : B256).toBytes ∧ post.state = devm.state := by
  layer_call
  have h := cap_refuses_false hcode (by rfl) hover exc
  exact h

/-- **The layer loop continues.**  Otherwise the run reaches pc 0x07c3 with the new total in the
running-total slot and memory unchanged. -/
theorem cap_layer_continues {sevm : Sevm} {devm post : Devm} {s0 s1 s2 : B256} {rest : List B256}
    (hcode : sevm.code = code) (hstack : devm.stack = s0 :: s1 :: s2 :: rest)
    (hle : (capWord s0 s2).toNat ≤ 3300)
    (exc : Exec 0x07b7 sevm devm (.ok post)) :
    ∃ G, Nonempty (Exec 0x07c3 sevm (St devm (s0 :: s1 :: capWord s0 s2 :: rest) devm.memory G)
      (.ok post)) := by
  layer_call
  obtain ⟨_, ⟨exc⟩⟩ := cap_continues hcode (by rfl) hle exc
  obtain ⟨_, exc, burn, -, -⟩ := jumpdest_at_exact exc
    (by rw [hcode]; unfold Jinst.At; kernel_rfl)
  rw [St.of_burn burn] at exc
  nstep (.reg (.swap 2)) (ri_swap (by exact rfl))
  nstep (.reg .pop) ri_pop
  exact ⟨_, ⟨exc⟩⟩

end Blanc.Lift.BrainChain.SlhCap
