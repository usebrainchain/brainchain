import Std

/-!
# Gas needed to follow a fixed Cancun trace

Only the supplied gas varies. All other inputs, control flow, charges, and successful
child outcomes are fixed. A call sends no value and requests all available gas via GAS
immediately before CALL or STATICCALL. The model accounts for the EIP-150 reserve,
the EIP-2200 SSTORE sentry and the return of unspent child gas.

This proves arithmetic for the trace model. It does not prove that the bytecode
follows this trace at another gas limit, or certify how a client extracted the trace.
-/

namespace BrainChain.TraceBudget

def forwarded (available : Nat) : Nat := available - available / 64

def supply (requested : Nat) : Nat := requested + (requested - 1) / 63

theorem forwarded_iff (n g : Nat) : n ≤ forwarded g ↔ supply n ≤ g := by
  unfold forwarded supply
  omega

/-- A charge may combine straight-line work or a precompile's entire fixed cost.
The call overhead excludes forwarded gas. A store's charge is before refunds. -/
inductive Trace where
  | done
  | charge (cost : Nat) (next : Trace)
  | store (cost : Nat) (next : Trace)
  | call (overhead : Nat) (child next : Trace)

namespace Trace

/-- Frame entry gas and gas returned to the caller, before transaction refunds. -/
def Runs : Trace → Nat → Nat → Prop
  | .done, g, left => left = g
  | .charge c k, g, left => c ≤ g ∧ k.Runs (g - c) left
  | .store c k, g, left => 2300 < g ∧ c ≤ g ∧ k.Runs (g - c) left
  | .call b child k, g, left =>
    b ≤ g ∧ ∃ returned,
      child.Runs (forwarded (g - b)) returned ∧
      k.Runs ((g - b) / 64 + returned) left

def spent : Trace → Nat
  | .done => 0
  | .charge c k | .store c k => c + k.spent
  | .call b child k => b + child.spent + k.spent

def need : Trace → Nat
  | .done => 0
  | .charge c k => c + k.need
  | .store c k => max 2301 (c + k.need)
  | .call b child k => b + max (supply child.need) (child.spent + k.need)

theorem spent_le_need (t : Trace) : t.spent ≤ t.need := by
  induction t <;> simp only [spent, need] <;> omega

theorem runs_iff (t : Trace) (g left : Nat) :
    t.Runs g left ↔ t.need ≤ g ∧ left + t.spent = g := by
  induction t generalizing g left with
  | done => simp [Runs, need, spent]
  | charge c k ih | store c k ih =>
    simp only [Runs, need, spent, ih]
    omega
  | call b child k hc hk =>
    simp only [Runs, need, spent, hc, hk]
    constructor
    · rintro ⟨hb, returned, ⟨hf, hr⟩, hnext, hout⟩
      have := (forwarded_iff _ _).mp hf
      unfold forwarded at hr
      omega
    · rintro ⟨h, hout⟩
      have hf : child.need ≤ forwarded (g - b) := (forwarded_iff _ _).mpr (by omega)
      have := child.spent_le_need
      refine ⟨by omega, forwarded (g - b) - child.spent, ⟨hf, by omega⟩, ?_, ?_⟩ <;>
        unfold forwarded at * <;> omega

/-- The forward scan keeps the largest constraint seen at a frame's stores and
calls, then includes the total debit on exit. Each child starts a new scan. -/
def scan : Trace → Nat → Nat → Nat
  | .done, used, floor => max floor used
  | .charge c k, used, floor => k.scan (used + c) floor
  | .store c k, used, floor => k.scan (used + c) (max floor (used + 2301))
  | .call b child k, used, floor =>
    k.scan (used + b + child.spent) (max floor (used + b + supply (child.scan 0 0)))

theorem scan_eq (t : Trace) (used floor : Nat) :
    t.scan used floor = max floor (used + t.need) := by
  induction t generalizing used floor with
  | done => simp [scan, need]
  | charge c k ih | store c k ih =>
    rw [scan, ih, need]
    omega
  | call b child k hc hk =>
    rw [scan, hk, hc, need]
    simp only [Nat.zero_add, Nat.zero_max]
    omega

def threshold (t : Trace) (intrinsic : Nat) : Nat := intrinsic + t.scan 0 0

def Fits (t : Trace) (intrinsic limit : Nat) : Prop :=
  intrinsic ≤ limit ∧ ∃ left, t.Runs (limit - intrinsic) left

theorem fits_iff (t : Trace) (intrinsic limit : Nat) :
    t.Fits intrinsic limit ↔ t.threshold intrinsic ≤ limit := by
  simp only [Fits, threshold, scan_eq, Nat.zero_add, Nat.zero_max, runs_iff]
  constructor
  · rintro ⟨h, left, hneed, hout⟩
    omega
  · intro h
    have := t.spent_le_need
    exact ⟨by omega, limit - intrinsic - t.spent, by omega, by omega⟩

theorem boundary (t : Trace) (intrinsic : Nat) (h : 0 < t.threshold intrinsic) :
    t.Fits intrinsic (t.threshold intrinsic) ∧
    ¬ t.Fits intrinsic (t.threshold intrinsic - 1) := by
  rw [fits_iff, fits_iff]
  omega

end Trace
end BrainChain.TraceBudget

#print axioms BrainChain.TraceBudget.Trace.boundary
