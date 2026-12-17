import Blanc.Lift.BrainChain.SlhCallee.Kit

/-!
# Storage writes, charged per slot

A walk that charges each `SSTORE` its worst case (22,100) overcharges a contract that writes the
same slot several times: after the first write that changes a clean slot, later writes to it cost
100 until one restores the slot's original value. This file charges writes by slot, for any
storage state and any aliasing of slot keys.

Writes come in blocks. A block writes one key `k` with field writes: each sets the bits of a mask
`F` and keeps the rest, the masks of a block pairwise disjoint. A block's first field change from
a clean slot is the block's only expensive write, because the changed field stays changed to the
block's end (`pot_write`). One slot, the reentrancy guard `0`, is written once before a stretch of
blocks and once after it. Its second write is expensive only if the guard is clean again by then.
The potential `Psi` (19,900 while the guard is clean) carries that case.

The walk carries a ghost `p` with `Pot k M d ≤ p` in its invariant, where `M` is the union of the
block's masks so far, and charges `a + p ≤ adj d + K`:

* a block opens at a deposit of 19,900 (`pot_start`);
* each field write is charged 100 (`pot_write`);
* a block closes for free (`pot_end`);
* a write to another key inside a block is charged 22,100 (`pot_other`);
* a write between blocks is charged 22,100 (`psi_write`);
* the guard's second write is charged `100 + Psi`, plus 2,100 when cold (`sstore_psi0`).

Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

/-! ## Fields of a word -/

theorem u64_bits {a b : UInt64} (h : ∀ i < 64, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) :
    a = b := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

theorem u64_bit0 {a : UInt64} (h : a = 0) (i : Nat) : a.toBitVec.getLsbD i = false := by
  subst h; simp

theorem u64_fw_and {c F y M : UInt64} (hy : y &&& ~~~F = 0) (hd : F &&& M = 0) :
    ((c &&& ~~~F) ||| y) &&& M = c &&& M := by
  apply u64_bits
  intro i hi
  have h1 := u64_bit0 hy i
  have h2 := u64_bit0 hd i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not] at h1 h2 ⊢
  revert h1 h2
  cases c.toBitVec.getLsbD i <;> cases F.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;>
    cases M.toBitVec.getLsbD i <;> simp [hi]

theorem u64_fw_eq {c F y M : UInt64} (hy : y &&& ~~~F = 0)
    (h : ((c &&& ~~~F) ||| y) &&& (M ||| F) = c &&& (M ||| F)) : (c &&& ~~~F) ||| y = c := by
  apply u64_bits
  intro i hi
  have h1 := u64_bit0 hy i
  have h2 := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_not] at h1 h2 ⊢
  revert h1 h2
  cases c.toBitVec.getLsbD i <;> cases F.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;>
    cases M.toBitVec.getLsbD i <;> simp [hi]

theorem u64_and_or_and (x M F : UInt64) : (x &&& (M ||| F)) &&& M = x &&& M := by
  apply u64_bits
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.toBitVec.getLsbD i <;> cases F.toBitVec.getLsbD i <;> cases M.toBitVec.getLsbD i <;>
    simp

theorem u64_and_zero (x : UInt64) : x &&& 0 = 0 := by
  apply u64_bits
  intro i hi
  simp

/-- The four limbs of a word. -/
theorem b256_ext {x y : B256} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) (h3 : x.2.1 = y.2.1)
    (h4 : x.2.2 = y.2.2) : x = y := by
  rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
  rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

section Limbs

variable (x y : B256)

theorem and_11 : (x &&& y).1.1 = x.1.1 &&& y.1.1 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem and_12 : (x &&& y).1.2 = x.1.2 &&& y.1.2 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem and_21 : (x &&& y).2.1 = x.2.1 &&& y.2.1 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem and_22 : (x &&& y).2.2 = x.2.2 &&& y.2.2 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem or_11 : (x ||| y).1.1 = x.1.1 ||| y.1.1 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem or_12 : (x ||| y).1.2 = x.1.2 ||| y.1.2 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem or_21 : (x ||| y).2.1 = x.2.1 ||| y.2.1 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem or_22 : (x ||| y).2.2 = x.2.2 ||| y.2.2 := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem not_11 : (~~~ x).1.1 = ~~~ x.1.1 := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem not_12 : (~~~ x).1.2 = ~~~ x.1.2 := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem not_21 : (~~~ x).2.1 = ~~~ x.2.1 := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
theorem not_22 : (~~~ x).2.2 = ~~~ x.2.2 := by rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

end Limbs

theorem zero_11 : (0 : B256).1.1 = 0 := rfl
theorem zero_12 : (0 : B256).1.2 = 0 := rfl
theorem zero_21 : (0 : B256).2.1 = 0 := rfl
theorem zero_22 : (0 : B256).2.2 = 0 := rfl

/-- A field write keeps every bit outside its field: on a mask disjoint from the field, the
written word reads as the old one. -/
theorem fw_and {c F y M : B256} (hy : y &&& ~~~F = 0) (hd : F &&& M = 0) :
    ((c &&& ~~~F) ||| y) &&& M = c &&& M := by
  have y1 := congrArg (fun z : B256 => z.1.1) hy
  have y2 := congrArg (fun z : B256 => z.1.2) hy
  have y3 := congrArg (fun z : B256 => z.2.1) hy
  have y4 := congrArg (fun z : B256 => z.2.2) hy
  have d1 := congrArg (fun z : B256 => z.1.1) hd
  have d2 := congrArg (fun z : B256 => z.1.2) hd
  have d3 := congrArg (fun z : B256 => z.2.1) hd
  have d4 := congrArg (fun z : B256 => z.2.2) hd
  simp only [and_11, and_12, and_21, and_22, not_11, not_12, not_21, not_22, zero_11, zero_12,
    zero_21, zero_22] at y1 y2 y3 y4 d1 d2 d3 d4
  apply b256_ext <;>
    simp only [and_11, and_12, and_21, and_22, or_11, or_12, or_21, or_22, not_11, not_12,
      not_21, not_22] <;>
    exact u64_fw_and (by assumption) (by assumption)

/-- A field write that leaves the word unchanged on its field and a mask leaves it unchanged. -/
theorem fw_eq {c F y M : B256} (hy : y &&& ~~~F = 0)
    (h : ((c &&& ~~~F) ||| y) &&& (M ||| F) = c &&& (M ||| F)) : (c &&& ~~~F) ||| y = c := by
  have y1 := congrArg (fun z : B256 => z.1.1) hy
  have y2 := congrArg (fun z : B256 => z.1.2) hy
  have y3 := congrArg (fun z : B256 => z.2.1) hy
  have y4 := congrArg (fun z : B256 => z.2.2) hy
  have h1 := congrArg (fun z : B256 => z.1.1) h
  have h2 := congrArg (fun z : B256 => z.1.2) h
  have h3 := congrArg (fun z : B256 => z.2.1) h
  have h4 := congrArg (fun z : B256 => z.2.2) h
  simp only [and_11, and_12, and_21, and_22, or_11, or_12, or_21, or_22, not_11, not_12, not_21,
    not_22, zero_11, zero_12, zero_21, zero_22] at y1 y2 y3 y4 h1 h2 h3 h4
  apply b256_ext <;>
    simp only [and_11, and_12, and_21, and_22, or_11, or_12, or_21, or_22, not_11, not_12,
      not_21, not_22] <;>
    exact u64_fw_eq (by assumption) (by assumption)

theorem and_or_and (x M F : B256) : (x &&& (M ||| F)) &&& M = x &&& M := by
  apply b256_ext <;>
    simp only [and_11, and_12, and_21, and_22, or_11, or_12, or_21, or_22] <;>
    exact u64_and_or_and _ _ _

theorem and_zero' (x : B256) : x &&& 0 = 0 := by
  apply b256_ext <;> simp only [and_11, and_12, and_21, and_22, zero_11, zero_12, zero_21,
    zero_22] <;> exact u64_and_zero _

/-! ## The potential -/

/-- Slot `k` of the running contract holds its original value. -/
abbrev Clean (sevm : Sevm) (k : B256) (d : Devm) : Prop :=
  d.getStorVal sevm.currentTarget k = d.getOrigStorVal sevm sevm.currentTarget k

/-- Slot `k` agrees with its original value on the bits of `M`. -/
abbrev Agree (sevm : Sevm) (k M : B256) (d : Devm) : Prop :=
  d.getStorVal sevm.currentTarget k &&& M = d.getOrigStorVal sevm sevm.currentTarget k &&& M

/-- 19,900 while the guard slot `0` is clean: what its next write may cost above 100. -/
def Psi (sevm : Sevm) (d : Devm) : Nat := if Clean sevm 0 d then 19900 else 0

/-- The potential inside a block on `k` that has written the bits of `M`. -/
def Pot (sevm : Sevm) (k M : B256) (d : Devm) : Nat :=
  if k = 0 then (if Clean sevm 0 d ∨ Agree sevm 0 M d then 19900 else 0)
  else Psi sevm d + if Agree sevm k M d then 19900 else 0

section Pot

variable {sevm : Sevm}

/-- Two states with the same storage and original storage at the running contract. -/
def SameStor (sevm : Sevm) (a b : Devm) : Prop :=
  (∀ k, a.getStorVal sevm.currentTarget k = b.getStorVal sevm.currentTarget k) ∧
    ∀ k, a.getOrigStorVal sevm sevm.currentTarget k = b.getOrigStorVal sevm sevm.currentTarget k

theorem SameStor.clean {a b : Devm} (h : SameStor sevm a b) (k : B256) :
    Clean sevm k a ↔ Clean sevm k b := by
  unfold Clean; rw [h.1, h.2]

theorem SameStor.agree {a b : Devm} (h : SameStor sevm a b) (k M : B256) :
    Agree sevm k M a ↔ Agree sevm k M b := by
  unfold Agree; rw [h.1, h.2]

theorem SameStor.psi {a b : Devm} (h : SameStor sevm a b) : Psi sevm a = Psi sevm b := by
  unfold Psi; simp only [h.clean]

theorem SameStor.pot {a b : Devm} (h : SameStor sevm a b) (k M : B256) :
    Pot sevm k M a = Pot sevm k M b := by
  unfold Pot; simp only [h.clean, h.agree, h.psi]

theorem sameStor_of_sameC {a b : Devm} (h : SameC a b) : SameStor sevm a b := by
  refine ⟨fun k => ?_, fun k => getOrigStorVal_congr_created _ _ h.2⟩
  unfold Devm.getStorVal Devm.getAcct
  rw [h.1.1]

theorem sameStor_sload (b : Devm) (key : B256) : SameStor sevm b (afterSload sevm b key) :=
  ⟨fun k => (afterSload_getStorVal sevm b key _ k).symm,
    fun k => (afterSload_getOrigStorVal sevm b key _ k).symm⟩

theorem sameStor_log (b : Devm) (g : Log) : SameStor sevm b (b.addLog g) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem invC_pot (k M : B256) (p : Nat) : InvC fun d => Pot sevm k M d ≤ p := by
  intro a b h hp
  rw [← (sameStor_of_sameC (sevm := sevm) h).pot k M]
  exact hp

theorem invC_psi (p : Nat) : InvC fun d => Psi sevm d ≤ p := by
  intro a b h hp
  rw [← (sameStor_of_sameC (sevm := sevm) h).psi]
  exact hp

/-- What a write leaves at its key. -/
theorem sstore_self (b : Devm) (k v : B256) :
    (afterSstore sevm b k v).getStorVal sevm.currentTarget k = v := by
  show (Devm.getStor (afterSstore sevm b k v) sevm.currentTarget).get k = v
  rw [afterSstore_getStor_self, Stor.get_set_self]

theorem sstore_ne (b : Devm) {k j : B256} (v : B256) (h : k ≠ j) :
    (afterSstore sevm b k v).getStorVal sevm.currentTarget j = b.getStorVal sevm.currentTarget j := by
  show (Devm.getStor (afterSstore sevm b k v) sevm.currentTarget).get j = _
  rw [afterSstore_getStor_self, Stor.get_set_ne _ h]
  rfl

theorem sstore_orig (b : Devm) (k v j : B256) :
    (afterSstore sevm b k v).getOrigStorVal sevm sevm.currentTarget j =
      b.getOrigStorVal sevm sevm.currentTarget j :=
  getOrigStorVal_congr_created _ _ (afterSstore_createdAccounts _ _ _ _)

/-- A warm write's charge. -/
theorem sstoreCost_warm_eq {b : Devm} {k v : B256}
    (hw : (sevm.currentTarget, k) ∈ b.accessedStorageKeys) :
    sstoreCost sevm b k v = sstoreValueCost (b.getOrigStorVal sevm sevm.currentTarget k)
      (b.getStorVal sevm.currentTarget k) v := by
  unfold sstoreCost
  simp only [hw, ↓reduceIte, Nat.zero_add]

theorem sstoreValueCost_le (o c v : B256) :
    sstoreValueCost o c v ≤ 100 + (if o = c ∧ c ≠ v then 19900 else 0) := by
  unfold sstoreValueCost
  split_ifs <;> simp only [gasStorageSet, gasStorageUpdate, gasColdSload, gasWarmAccess] <;> omega

theorem sstoreValueCost_cheap {o c v : B256} (h : ¬ (o = c ∧ c ≠ v)) : sstoreValueCost o c v = 100 := by
  unfold sstoreValueCost
  simp only [h, ↓reduceIte, gasWarmAccess]

theorem sstoreCost_le_cold (b : Devm) (k v : B256) :
    sstoreCost sevm b k v ≤ 2100 + sstoreValueCost (b.getOrigStorVal sevm sevm.currentTarget k)
      (b.getStorVal sevm.currentTarget k) v := by
  unfold sstoreCost
  split_ifs <;> (try simp only [gasColdSload]) <;> omega

/-- **A field write inside a block costs 100 against the potential.** At a warm key `k`, writing
the bits `y` of the field `F` (disjoint from the block's mask `M` so far) and keeping the rest
costs at most 100 plus the fall in the block's potential. -/
theorem pot_write {d : Devm} {k M F y : B256}
    (hw : (sevm.currentTarget, k) ∈ d.accessedStorageKeys)
    (hy : y &&& ~~~F = 0) (hd : F &&& M = 0) :
    sstoreCost sevm d k ((d.getStorVal sevm.currentTarget k &&& ~~~F) ||| y) +
      Pot sevm k (M ||| F)
        (afterSstore sevm d k ((d.getStorVal sevm.currentTarget k &&& ~~~F) ||| y)) ≤
      100 + Pot sevm k M d := by
  rw [sstoreCost_warm_eq hw]
  generalize hc : d.getStorVal sevm.currentTarget k = c
  generalize hv : (c &&& ~~~F) ||| y = v
  have hcv : v &&& M = c &&& M := hv ▸ fw_and hy hd
  have hs : (afterSstore sevm d k v).getStorVal sevm.currentTarget k = v := sstore_self d k v
  have hO : ∀ j, (afterSstore sevm d k v).getOrigStorVal sevm sevm.currentTarget j =
      d.getOrigStorVal sevm sevm.currentTarget j := sstore_orig d k v
  generalize ho : d.getOrigStorVal sevm sevm.currentTarget k = o
  have hO' := hO k
  rw [ho] at hO'
  -- what the block's potential reads after the write
  have hAg : Agree sevm k (M ||| F) (afterSstore sevm d k v) ↔ v &&& (M ||| F) = o &&& (M ||| F) := by
    unfold Agree; rw [hs, hO']
  have hAg0 : Agree sevm k M d ↔ c &&& M = o &&& M := by unfold Agree; rw [hc, ho]
  -- an agreement after the write was one before it
  have hback : v &&& (M ||| F) = o &&& (M ||| F) → c &&& M = o &&& M := by
    intro h
    have := congrArg (· &&& M) h
    simp only [and_or_and] at this
    rw [← hcv]; exact this
  by_cases hE : o = c ∧ c ≠ v
  · obtain ⟨hoc, hne⟩ := hE
    subst hoc
    have hle := sstoreValueCost_le o o v
    simp only [ne_eq, true_and, hne, not_false_eq_true, ↓reduceIte] at hle
    have hnag : ¬ (v &&& (M ||| F) = o &&& (M ||| F)) := by
      intro h
      apply hne
      rw [← hv] at h ⊢
      exact (fw_eq hy h).symm
    by_cases hk : k = 0
    · subst hk
      have hcl : ¬ Clean sevm 0 (afterSstore sevm d 0 v) := by
        unfold Clean; rw [hs, hO']; exact fun h => hne h.symm
      have hcl0 : Clean sevm 0 d := by unfold Clean; rw [hc, ho]
      unfold Pot
      rw [if_pos rfl, if_pos rfl, if_pos (Or.inl hcl0),
        if_neg (fun h => h.elim hcl (fun h => hnag (hAg.mp h)))]
      omega
    · have hpsi : Psi sevm (afterSstore sevm d k v) = Psi sevm d := by
        have hcl : Clean sevm 0 (afterSstore sevm d k v) ↔ Clean sevm 0 d := by
          unfold Clean; rw [sstore_ne d v hk, hO]
        unfold Psi
        exact if_congr hcl rfl rfl
      unfold Pot
      simp only [hk, ↓reduceIte, hAg, hnag, hpsi, hAg0]
      omega
  · rw [sstoreValueCost_cheap hE]
    by_cases hk : k = 0
    · subst hk
      unfold Pot
      simp only [↓reduceIte]
      split_ifs with h1 h2
      · omega
      · exfalso
        apply h2
        right
        rw [hAg0]
        rcases h1 with h1 | h1
        · have h1' : v = o := by unfold Clean at h1; rw [hs, hO'] at h1; exact h1
          rw [← hcv, h1']
        · exact hback (hAg.mp h1)
      · omega
      · omega
    · have hpsi : Psi sevm (afterSstore sevm d k v) = Psi sevm d := by
        have hcl : Clean sevm 0 (afterSstore sevm d k v) ↔ Clean sevm 0 d := by
          unfold Clean; rw [sstore_ne d v hk, hO]
        unfold Psi
        exact if_congr hcl rfl rfl
      unfold Pot
      simp only [hk, ↓reduceIte, hpsi]
      split_ifs with h1 h2
      · omega
      · exact absurd (hAg0.mpr (hback (hAg.mp h1))) h2
      · omega
      · omega

/-- A block opens at a deposit of 19,900: with nothing written, the block agrees on every bit. -/
theorem pot_start (d : Devm) (k : B256) : Pot sevm k 0 d ≤ Psi sevm d + 19900 := by
  unfold Pot
  split_ifs <;> omega

/-- A block closes for free. -/
theorem pot_end (d : Devm) (k M : B256) : Psi sevm d ≤ Pot sevm k M d := by
  unfold Pot Psi
  split_ifs with h1 h2 h3 <;> simp_all

/-- **A write between blocks costs at most 22,100 against the guard's potential**: any value at
any key. -/
theorem psi_write (d : Devm) (j v : B256) :
    sstoreCost sevm d j v + Psi sevm (afterSstore sevm d j v) ≤ 22100 + Psi sevm d := by
  have hcold := sstoreCost_le_cold (sevm := sevm) d j v
  have hle := sstoreValueCost_le (d.getOrigStorVal sevm sevm.currentTarget j)
    (d.getStorVal sevm.currentTarget j) v
  by_cases hj : j = 0
  · subst hj
    have hcl' : Clean sevm 0 (afterSstore sevm d 0 v) ↔
        v = d.getOrigStorVal sevm sevm.currentTarget 0 := by
      unfold Clean; rw [sstore_self, sstore_orig]
    unfold Psi
    by_cases hE : d.getOrigStorVal sevm sevm.currentTarget 0 = d.getStorVal sevm.currentTarget 0 ∧
        d.getStorVal sevm.currentTarget 0 ≠ v
    · rw [if_pos hE] at hle
      have hv : ¬ Clean sevm 0 (afterSstore sevm d 0 v) := fun h =>
        hE.2 (hE.1.symm.trans (hcl'.mp h).symm)
      rw [if_neg hv]
      split_ifs <;> omega
    · rw [sstoreValueCost_cheap hE] at hcold
      split_ifs <;> omega
  · have hpsi : Psi sevm (afterSstore sevm d j v) = Psi sevm d := by
      have hcl : Clean sevm 0 (afterSstore sevm d j v) ↔ Clean sevm 0 d := by
        unfold Clean; rw [sstore_ne d v hj, sstore_orig]
      unfold Psi
      exact if_congr hcl rfl rfl
    rw [hpsi]
    have := sstoreCost_le' sevm d j v
    omega

/-- A write to another key inside a block costs at most 22,100 against the block's potential. -/
theorem pot_other (d : Devm) {k j : B256} (M v : B256) (hne : j ≠ k) :
    sstoreCost sevm d j v + Pot sevm k M (afterSstore sevm d j v) ≤ 22100 + Pot sevm k M d := by
  have hag : Agree sevm k M (afterSstore sevm d j v) ↔ Agree sevm k M d := by
    unfold Agree; rw [sstore_ne d v hne, sstore_orig]
  by_cases hk : k = 0
  · subst hk
    have hcl : Clean sevm 0 (afterSstore sevm d j v) ↔ Clean sevm 0 d := by
      unfold Clean; rw [sstore_ne d v hne, sstore_orig]
    unfold Pot
    simp only [↓reduceIte, hcl, hag]
    have := sstoreCost_le' sevm d j v
    omega
  · have h := psi_write (sevm := sevm) d j v
    unfold Pot
    simp only [hk, ↓reduceIte, hag]
    split_ifs <;> omega

/-- The guard's second write: 100 at a warm key, plus 19,900 if the guard is clean again, plus
2,100 if the key went cold. -/
theorem sstore_psi0 (d : Devm) (v : B256) : sstoreCost sevm d 0 v ≤ 2200 + Psi sevm d := by
  have hcold := sstoreCost_le_cold (sevm := sevm) d 0 v
  have hle := sstoreValueCost_le (d.getOrigStorVal sevm sevm.currentTarget 0)
    (d.getStorVal sevm.currentTarget 0) v
  unfold Psi
  by_cases h : Clean sevm 0 d
  · rw [if_pos h]
    have : sstoreValueCost (d.getOrigStorVal sevm sevm.currentTarget 0)
        (d.getStorVal sevm.currentTarget 0) v ≤ 20000 := by split_ifs at hle <;> omega
    omega
  · rw [if_neg h]
    have : ¬ (d.getOrigStorVal sevm sevm.currentTarget 0 = d.getStorVal sevm.currentTarget 0 ∧
        d.getStorVal sevm.currentTarget 0 ≠ v) := fun h' => h h'.1.symm
    rw [if_neg this] at hle
    omega

theorem sstore_psi0_warm {d : Devm} (v : B256)
    (hw : (sevm.currentTarget, (0 : B256)) ∈ d.accessedStorageKeys) :
    sstoreCost sevm d 0 v ≤ 100 + Psi sevm d := by
  rw [sstoreCost_warm_eq hw]
  have hle := sstoreValueCost_le (d.getOrigStorVal sevm sevm.currentTarget 0)
    (d.getStorVal sevm.currentTarget 0) v
  unfold Psi
  by_cases h : Clean sevm 0 d
  · rw [if_pos h]
    split_ifs at hle <;> omega
  · rw [if_neg h]
    have : ¬ (d.getOrigStorVal sevm sevm.currentTarget 0 = d.getStorVal sevm.currentTarget 0 ∧
        d.getStorVal sevm.currentTarget 0 ≠ v) := fun h' => h h'.1.symm
    rw [if_neg this] at hle
    omega

end Pot

/-! ## The step -/

section Step

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f : SFunc} {o : OutE}
  {img : Bytes} {W : Nat} {I : Devm → Prop}

/-- `SSTORE` charged its exact cost: the stop case charges `c` (at least the cost and the
stipend's 2,301), the step charges the cost itself, and the state it leaves reads as the write's. -/
theorem es_sstoreX {k v : B256} {c : Nat} (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img)
    (ho : d.output = []) (hfork : CoveredFork sevm.benvStat.fork)
    (hst : sevm.isStatic = false) (hIt : ∀ b k v, I b → I (afterSstore sevm b k v))
    (run : RunE fs sevm d (.next (.reg .sstore) f) o) (hs : d.stack = k :: v :: S)
    (hc : sstoreCost sevm d k v ≤ c) (h2301 : 2301 ≤ c) :
    Stopped W c (adj d) o ∨ ∃ d', d'.stack = S ∧ adj d ≤ adj d' + sstoreCost sevm d k v ∧ I d' ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ SameC (afterSstore sevm d k v) d' ∧
      RunE fs sevm d' f o := by
  rcases es_gen (c := c)
      (P := fun d' => ∃ G', d' = St (afterSstore sevm d k v) S d.memory G' ∧
        adj d ≤ adj d' + sstoreCost sevm d k v) ho run (fun _ h => h)
      (fun G hG => by
        have hc' := hc
        unfold sstoreCost at hc'
        split at hc'
        · exact ⟨_, Ninst.runCompiled_sstore_warm (G := G + c - sstoreCost sevm d k v)
            hfork.rules_stateGas_none hfork.rules_access hfork.rules_sstore hs (by assumption)
            (by simp only [gCallStipend]; omega) hst rfl rfl
            (by unfold sstoreCost; simp only [*, ↓reduceIte]; unfold sstoreCost at hc; omega)⟩
        · exact ⟨_, Ninst.runCompiled_sstore_cold (G := G + c - sstoreCost sevm d k v)
            hfork.rules_stateGas_none hfork.rules_access hfork.rules_sstore hs (by assumption)
            (by simp only [gCallStipend]; omega) hst rfl rfl
            (by unfold sstoreCost; simp only [*, ↓reduceIte]; unfold sstoreCost at hc; omega)⟩)
      (fun h => by
        rw [St.self hs rfl] at h
        have hc := cost_sstore_St hfork h
        rw [← St.self hs rfl] at hc
        obtain ⟨G', hd⟩ := ri_sstore hfork.shanghaiOnwards h
        exact ⟨G', hd, by omega⟩) with ⟨hlt, e, he⟩ | ⟨d', ⟨G', rfl, hc'⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he⟩
  · refine .inr ⟨_, rfl, hc', hIs _ _ (sameC_St _ _ _ _) (hIt _ _ _ hI), hm,
      (afterSstore_output _ _ _).trans ho, sameC_St _ _ _ _, run'⟩

end Step

end Blanc.Lift.BrainChain.SlhCallee
