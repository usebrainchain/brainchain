import Blanc.Lift.BrainChain.SlhAcct.Kit
import Blanc.Lift.IdentityCallGas

/-!
# The account's calls to the token and the TaskBoard: shared pieces

The account calls two contracts besides the verifier: the bounty token (`balanceOf`, `approve`,
`transfer`) and the TaskBoard (`post`). Neither is lifted here; what they may spend enters as a
stated hypothesis on the callee's code and the message's selector (`CalleeGasK` in
`SlhAcct.PostKit`). This file keeps the pieces every call shares: the delegation lookup's charge
(`accessDelegation_St`) and how a call leaves memory (`CallMem`, `amem_callMem`).
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas

variable {sevm : Sevm}

/-- The delegation lookup a call makes costs at most 2,600 and leaves the machine alone. -/
theorem accessDelegation_St (hfork : CoveredFork sevm.benvStat.fork) {b : Devm} {S : List B256}
    {M : Mem} {G : Nat} {A : Adr} {dp : Bool} {nca : Adr} {code : ByteArray} {dc : Nat}
    {dv : Devm} (h : sevm.benvStat.rules.accessDelegation (St b S M G) A = ⟨dp, nca, code, dc, dv⟩) :
    dc ≤ 2600 ∧ ∃ b', dv = St b' S M G := by
  unfold ForkRules.accessDelegation at h
  split at h
  · unfold GasSchedule.accessDelegation at h
    dsimp only at h
    split at h
    · rename_i adr _
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, -, h1, h2⟩ := h
      subst h1 h2
      exact ⟨accessCost_le hfork _ _, addAccessedAddress b adr, rfl⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, -, h1, h2⟩ := h
      subst h1 h2
      exact ⟨Nat.zero_le _, b, rfl⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, -, -, h1, h2⟩ := h
    subst h1 h2
    exact ⟨Nat.zero_le _, b, rfl⟩

/-- How a call's memory ends: extended over both windows, then (unless no frame was entered)
written with at most `os` bytes of output at `oi`. -/
def CallMem (M : Mem) (ii is oi os : B256) (N : Mem) : Prop :=
  N = M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] ∨
    ∃ out : Bytes, N = (M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).write oi.toNat out ∧
      out.length ≤ os.toNat



section Steps

variable {fs : List SFunc} {d : Devm} {S : List B256} {f : SFunc} {o : Outcome} {img : Bytes}
  {W : Nat}

theorem amem_callMem {M N : Mem} {ii is oi os : B256} (hm : AMem W M img)
    (hzi : ii.toNat + is.toNat ≤ 32 * W) (hzo : oi.toNat + os.toNat ≤ 32 * W)
    (h : CallMem M ii is oi os N) : ∃ img', AMem W N img' := by
  have hext : (M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).size ≤ 32 * W := by
    show memExtsSize M.size _ ≤ 32 * W
    simp only [memExtsSize]
    exact memExtSize_W (memExtSize_W hm.2.2 hzi) hzo
  rcases h with rfl | ⟨out, rfl, hlen⟩
  · exact ⟨img, Mem.Reads.extends _ hm.1, Mem.Wf.extends _ hm.2.1, hext⟩
  · exact ⟨Bytes.writeAt img oi.toNat out,
      Mem.Reads.write (Mem.Wf.extends _ hm.2.1) (Mem.Reads.extends _ hm.1) oi.toNat out,
      Mem.Wf.write (Mem.Wf.extends _ hm.2.1) oi.toNat out, Mem.size_write_W hext (by omega)⟩

end Steps

end Blanc.Lift.BrainChain.SlhAcct
