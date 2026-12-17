import Blanc.Lift.BrainChain.SlhAcct.PostTail

/-!
# `postTask` up to the verifier call

The post's walk from the dispatcher to the `STATICCALL` that calls the verifier, over a run that
keeps a fact `Q` at every instruction (`RunXQ`). With `Q` the fact that `runXQ_of_exec` keeps
(`OnPath`: the state is that of a sub-derivation of the execution, at a pc holding the
instruction), `postTask_prefix` names the state of the execution at the verifier call and bounds
what the frame spent up to it. That bound, `postPreW L`, is the `P` of the 12M inequality's second
term.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

variable {Q : Devm → Ninst → Prop} {sevm : Sevm}

section Pre

variable {d : Devm} {S : List B256} {o : Outcome} {img : Bytes} {W : Nat} {I : Devm → Prop}

/-- An internal call, entered: the callee's run from the state the jump leaves, whatever its
outcome. -/
theorem an_callIn {fs : List SFunc} {f g : SFunc} {t : B256} {k : Nat} (hk : fs[k]? = some g)
    (run : RunXQ Q fs sevm d (.callNext k f) o) (hs : d.stack = t :: S) (hIs : Inv I) (hI : I d)
    (hm : AMem W d.memory img) :
    ∃ d₁ o', d₁.stack = S ∧ adj d = adj d₁ + 8 ∧ I d₁ ∧ AMem W d₁.memory img ∧
      RunXQ Q fs sevm d₁ g o' := by
  cases run with
  | callHalt _ hk' pop r =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    exact ⟨_, _, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      hIs _ _ (same_popBurnBy pop) hI, em ▸ hm, r⟩
  | callRet _ hk' pop r _ =>
    rw [hk] at hk'
    cases hk'
    have em : d.memory = _ := pop.memory
    exact ⟨_, _, SlhCount.PopBurn.stack1 (Devm.PopBurn.of_popBurnBy pop) hs, adj_popBurnBy pop,
      hIs _ _ (same_popBurnBy pop) hI, em ▸ hm, r⟩

/-- What `_verify` spends before its `STATICCALL`: 408 of work, 2,600 for the cold `EXTCODEHASH`
and 1,861 for the two encodings. -/
def verifyPreW : Nat := verifyArgsW + 2600 + verifyEncW

theorem verifyPreW_eq : verifyPreW = 4869 := rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`_verify` up to the verifier call.** From `_verify`'s entry, every run reaches a
`STATICCALL` to the verifier, at a state the run keeps `Q` at, having spent at most
`verifyPreW`; the call's input and output windows lie in the memory window. -/
theorem verify_pre {x y r fp : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hs : d.stack = x :: y :: r :: S) (hr : Ready d) (hV : d.getCode verifierAdr = SlhCap.code)
    (hm : AMem W d.memory img) (hfpw : ImgWord img 0x40 fp) (h60 : 0x60 ≤ fp.toNat)
    (hroom : fp.toNat + verifyMem ≤ 32 * W) (hW : 32 * W < 2 ^ 64)
    (hkl : (authLen sevm y (Bytes.toB256 [128])).toNat = 48)
    (hsl : (authLen sevm y (Bytes.toB256 [160])).toNat = 16224)
    (run : RunXQ Q accountProg sevm d t_1f3a_c41 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ 32 * W ∧ oi.toNat + os.toNat ≤ 32 * W ∧ dV.memory.size ≤ 32 * W ∧
      adj d ≤ adj dV + verifyPreW ∧ Q dV (.exec .staticcall) := by
  obtain ⟨d₀, V, qK, qS, hs₀, hA, hc₀, hI₀, -, hwarm, hm₀, run₀⟩ :=
    verify_args hfork hs ⟨hr, hV⟩ inv_true (fun _ _ h => h) trivial hm run
  have hIs : Inv fun d => VReady verifierAdr d ∧ verifierAdr ∈ d.accessedAddresses :=
    fun a b hab h => ⟨inv_vready verifierAdr a b hab h.1, hab.2.1 ▸ h.2⟩
  obtain ⟨d₁, g, is, img₁, hs₁, hzi, hzo, hc₁, ⟨hI₁, hwarm₁⟩, hm₁, -, run₁⟩ :=
    verify_encK hIs ⟨hI₀, hwarm⟩ hs₀ hm₀ hfpw h60 hroom hW hkl hsl run₀
  obtain ⟨hq, -⟩ := rxq_nextQ run₁
  refine ⟨d₁, g, V, fp, is, fp, Bytes.toB256 [32], _, hs₁, hA, hwarm₁, hI₁, hzi, ?_, hm₁.2.2,
    ?_, hq⟩
  · simpa only [litToNat] using hzo
  · unfold verifyPreW
    omega

/-- What `post_c4a` spends before `_verify`'s `STATICCALL`, besides 9 for each word of the brief
URI: 3,468 of its own work up to the internal call, 8 for that call's jump and `verifyPreW`. -/
def c4PreW : Nat := 3468 + 8 + verifyPreW

theorem c4PreW_eq : c4PreW = 8345 := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `post_c4a` up to the verifier call: the same walk as `post_c4a`, which it copies up to the
internal call of `_verify`, then into `_verify` up to its `STATICCALL`. -/
theorem post_c4a_pre {K : List (Adr × ByteArray)} {x1 x2 x3 c k4 k3 e fp : B256} {L : Nat}
    (hfork : CoveredFork sevm.benvStat.fork) (hI : VK K d) (hm : AMem W d.memory img)
    (hs : d.stack = x1 :: x2 :: x3 :: c4Rest sevm c k4 k3 e)
    (hfp : ImgWord img 0x40 fp) (hfp0 : fp.toNat = 0xc0) (hW : 32 * W < 2 ^ 64)
    (hL : (uriLen sevm).toNat = L) (hL32 : L < 2 ^ 32)
    (hroom : 0x46a0 + (L + 31) / 32 * 32 ≤ 32 * W)
    (run : RunXQ Q accountProg sevm d t_0580_c4 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ 32 * W ∧ oi.toNat + os.toNat ≤ 32 * W ∧ dV.memory.size ≤ 32 * W ∧
      adj d ≤ adj dV + (c4PreW + 9 * ((L + 31) / 32)) ∧ Q dV (.exec .staticcall) := by
  have hIs := inv_vk K
  have hg : adj d = adj d + 0 := rfl
  awalk
  abz
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => key_gas hIs hI hm hs hfp (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img1, q1, hs, hc, hI, hm, hq1w, hq1, hk1, hkl, hsl⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u128_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => cdbytes_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q2, hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hq1w]
  iterate 5 (astore; awalk)
  obtain ⟨imgS, hm, hS⟩ := amem_name hm
  have hselS : imgS.sliceD (q1.toNat + 32) 4 0 = [0xff, 0x6a, 0x51, 0xce] := by rw [hS]; asel
  clear hS
  have hL' : (Sevm.dataWord sevm (Bytes.toB256 [4] + opW sevm +
      Sevm.dataWord sevm (opW sevm + Bytes.toB256 [100]))).toNat = L := hL
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => encbytesK hIs hI hm hs (by rw [hL']; awtac) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨v1, img2, hs, hv1, hc, hI, hm, hk2⟩, run⟩ := h'
  xcall
  rw [hL'] at hv1 hg
  have hq1' : q1.toNat = 0x120 := by omega
  have hv1' : v1.toNat = 0x120 + 0xc4 + (L + 31) / 32 * 32 := by
    simp (disch := omega) only [B256.toNat_add, litToNat, Jaune.Nat.lo, Nat.reducePow,
      Nat.mod_eq_of_lt] at hv1
    omega
  have hsz : (v1 - q1).toNat = 0xc4 + (L + 31) / 32 * 32 := by
    rw [B256.toNat_sub_eq_of_le _ _ (by rw [B256.le_iff_toNat_le_toNat]; omega)]
    omega
  have hdl : (v1 - q1 + ~~~Bytes.toB256 [31]).toNat = 0xa4 + (L + 31) / 32 * 32 := by
    rw [B256.toNat_add, hsz, show (~~~Bytes.toB256 [31]).toNat = 2 ^ 256 - 32 by rfl]
    simp only [Jaune.Nat.lo, Nat.reducePow]
    omega
  awalk
  astore
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => alloc_fp hIs hI hm hs (by omega) (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q3, hs, hc, hI, hm, hq3, hq3_64⟩, run⟩ := h'
  xcall
  rw [hsz] at hq3
  have hq3' : q3.toNat = 0x200 + (L + 31) / 32 * 32 := by omega
  obtain ⟨imgA, hm, hA⟩ := amem_name hm
  have hdw : ImgWord imgA q1.toNat (v1 - q1 + ~~~Bytes.toB256 [31]) := by rw [hA]; aword
  have hq3w : ImgWord imgA 0x40 q3 := by rw [hA]; aword
  have hselA : imgA.sliceD 0x140 4 0 = [0xff, 0x6a, 0x51, 0xce] := by
    rw [hA, show (0x140 : Nat) = q1.toNat + 32 by omega]
    asel
    rw [Keep.sliceD hk2 (by omega) (by rtac)]
    exact hselS
  clear hA hselS
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => suite_gas hIs hI hm hs hq3w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img4, q4, hs, hc, hI, hm, hq4w, hq4, hsl4, hk4⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hsl4]
  awalk
  akeccak
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ctx_gas hIs hI hm hs hq4w (by omega) hW (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨img5, q5, hs, hc, hI, hm, hq5w, hq5, hcl5, hk5⟩, run⟩ := h'
  xcall
  awalk
  aread [ImgWord.read hcl5]
  awalk
  akeccak
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  awalk
  have h' := an_call rfl run hs hIs hI hm (fun hs hI hm run => u64_gas hIs hI hm hs run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hs, hc, hI, hm⟩, run⟩ := h'
  xcall
  have hdw5 : ImgWord img5 q1.toNat (v1 - q1 + ~~~Bytes.toB256 [31]) :=
    hk5.imgWord (hk4.imgWord hdw (by omega) (by omega)) (by omega) (by omega)
  awalk
  aread [ImgWord.read hdw5]
  have hal : (~~~Bytes.toB256 [3] + (v1 - q1 + ~~~Bytes.toB256 [31])).toNat =
      0xa0 + (L + 31) / 32 * 32 := by
    rw [B256.toNat_add, hdl, show (~~~Bytes.toB256 [3]).toNat = 2 ^ 256 - 4 by rfl]
    simp only [Jaune.Nat.lo, Nat.reducePow]
    omega
  generalize (~~~Bytes.toB256 [3] + (v1 - q1 + ~~~Bytes.toB256 [31])) = al at hs hal
  akeccak
  awalk
  aread [ImgWord.read hq5w]
  awalk
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => ialloc_gas hIs hI hm hs (by omega) run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨q6, hs, hc, hI, hm, hq6, hq6_64⟩, run⟩ := h'
  xcall
  awalkS
  obtain ⟨imgB, hm, hB⟩ := amem_name hm
  have hq6w : ImgWord imgB 0x40 q6 := by rw [hB]; aword
  have hkB : Keep 0x60 q5.toNat img5 imgB := by rw [hB]; akeep
  clear hB
  have h' := an_call rfl run hs hIs hI hm
    (fun hs hI hm run => hashIntent_gas hIs hI hm hs hq6w (by omega) (by omega) (by omega) hW run)
  clear run hs hI hm
  obtain ⟨d₁, d, h8, ⟨hh, img7, q7, hs, hc, hI, hm, hq7w, hq7, hk7⟩, run⟩ := h'
  xcall
  awalk
  obtain ⟨d₁, o', hs₁, h8, hI₁, hm₁, run₁⟩ := an_callIn rfl run hs hIs hI hm
  clear run hs hI hm
  have hcd : ceilDiv al.toNat 32 = 5 + (L + 31) / 32 := by rw [ceilDiv_eq, hal]; omega
  have hcL : ceilDiv L 32 = (L + 31) / 32 := ceilDiv_eq L
  have h37 : ceilDiv (Bytes.toB256 [37]).toNat 32 = 2 := by simp only [litToNat]; rfl
  have h17 : ceilDiv (Bytes.toB256 [17]).toNat 32 = 1 := by simp only [litToNat]; rfl
  rw [hcd, hcL, h37, h17] at hg
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    verify_pre hfork hs₁ hI₁.1.1 hI₁.1.2 hm₁ hq7w (by omega) (by unfold verifyMem; omega) hW hkl hsl run₁
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  clear run₁ hsV hk7 hq7w hkB hq6w hm₁ hs₁
  rw [verifyPreW_eq] at hcV
  rw [c4PreW_eq]
  generalize adj dV = a at hcV ⊢
  simp only [← Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at hg
  omega

/-- What the post spends from the dispatcher to the verifier's `STATICCALL`: the dispatcher (537),
the head (33,551), the three checks before the intent (2,211, 487 and 2,283) and `post_c4a` up to
the call (`c4PreW`), plus 9 for each word of the brief URI. -/
def postPreW (L : Nat) : Nat := 537 + 33551 + 2211 + 487 + 2283 + c4PreW + 9 * ((L + 31) / 32)

theorem postPreW_eq (L : Nat) : postPreW L = 47414 + 9 * ((L + 31) / 32) := by
  unfold postPreW
  rw [c4PreW_eq]

set_option maxHeartbeats 4000000 in
/-- **`postTask` up to the verifier call**, over a run that keeps `Q`: every run of the account
from pc 0 with `postTask`'s selector, from an empty frame where address 2 is warm and undelegated
and the verifier's bytes sit at `verifier`, reaches a `STATICCALL` to the verifier at a state the
run keeps `Q` at, having lowered `adj` by at most `postPreW L`, with the call's windows and the
memory inside `32 × (565 + ⌈L / 32⌉)` bytes. -/
theorem postTask_prefixQ {L : Nat} (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hL32 : L < 2 ^ 32)
    (run : RunXQ Q accountProg sevm d t_0000_c0 o) :
    ∃ (dV : Devm) (gV V ii is oi os : B256) (S' : List B256),
      dV.stack = gV :: V :: ii :: is :: oi :: os :: S' ∧ V.toAdr = verifierAdr ∧
      verifierAdr ∈ dV.accessedAddresses ∧ VReady verifierAdr dV ∧
      ii.toNat + is.toNat ≤ 32 * (565 + (L + 31) / 32) ∧
      oi.toNat + os.toNat ≤ 32 * (565 + (L + 31) / 32) ∧
      dV.memory.size ≤ 32 * (565 + (L + 31) / 32) ∧
      adj d ≤ adj dV + postPreW L ∧ Q dV (.exec .staticcall) := by
  have hW : 32 * (565 + (L + 31) / 32) < 2 ^ 64 := by omega
  have hm : AMem (565 + (L + 31) / 32) d.memory [] := by
    rw [h0]; exact ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩
  have hK0 : CodesAt [] d.state := fun _ h => by cases h
  obtain ⟨d1, hs1, hc1, hI1, hm1, run⟩ :=
    post_dispatch (inv_vk []) ⟨⟨hr, hV⟩, hK0⟩ hm hs hsel (by omega) run
  obtain ⟨d2, fl, w2, w', k4, w3, e, img2, fp2, hs2, hc2, hI2, hm2, hf2, hf20, run⟩ :=
    post_head hfork hI1 hm1 hs1 (by aword) hW (by omega) run
  obtain ⟨d3, fl3, a, b, c, k3, hs3, hc3, hI3, hm3, run⟩ := post_c1 hfork hI2 hm2 hs2 run
  obtain ⟨d4, fl4, hs4, hc4, hI4, hm4, run⟩ := post_c2 hI3 hm3 hs3 run
  obtain ⟨d5, x1, x2, x3, hs5, hc5, hI5, hm5, run⟩ := post_c3 hfork hI4 hm4 hs4 run
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    post_c4a_pre hfork hI5 hm5 hs5 hf2 hf20 hW hL hL32 (by omega) run
  refine ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, ?_, hq⟩
  unfold postPreW
  omega

end Pre

/-- The state of a post's execution at the verifier call, as `postTask_prefix` gives it: a
sub-derivation of `exc` at a pc holding `STATICCALL`, whose stack calls the verifier (warm, with its
bytes in place, address 2 warm and undelegated) with both windows and the memory inside
`32 × (565 + ⌈L / 32⌉)` bytes, after the frame lowered `adj` by at most `postPreW L`. -/
def PostAtVerifier {sevm : Sevm} {d post : Devm} (exc : Exec 0 sevm d (.ok post)) (L : Nat) : Prop :=
  ∃ (pc : Nat) (V : Devm) (e : Exec pc sevm V (.ok post)) (gV A ii is oi os : B256) (S : List B256),
    Exec.Deriv.le ⟨pc, sevm, V, .ok post, e⟩ ⟨0, sevm, d, .ok post, exc⟩ ∧
    Ninst.At sevm.code pc (.exec .staticcall) ∧
    V.stack = gV :: A :: ii :: is :: oi :: os :: S ∧ A.toAdr = verifierAdr ∧
    verifierAdr ∈ V.accessedAddresses ∧ VReady verifierAdr V ∧
    ii.toNat + is.toNat ≤ 32 * (565 + (L + 31) / 32) ∧
    oi.toNat + os.toNat ≤ 32 * (565 + (L + 31) / 32) ∧
    V.memory.size ≤ 32 * (565 + (L + 31) / 32) ∧ adj d ≤ adj V + postPreW L

/-- **`postTask_prefix`.** Every successful execution of the account's bytes from pc 0 with
`postTask`'s selector, on a covered fork, from an empty frame where address 2 is warm and
undelegated and the verifier's bytes sit at `verifier`, passes the verifier call at a state of the
execution itself, having spent at most `postPreW L` = 47,414 + 9 × ⌈L / 32⌉ (`PostAtVerifier`). -/
theorem postTask_prefix {sevm : Sevm} {d post : Devm} {L : Nat} (hcode : sevm.code = SlhAcct.code)
    (hfork : CoveredFork sevm.benvStat.fork) (hs : d.stack = []) (hr : Ready d)
    (h0 : d.memory = Mem.empty) (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hL32 : L < 2 ^ 32)
    (exc : Exec 0 sevm d (.ok post)) : PostAtVerifier exc L := by
  have run : RunXQ (OnPath ⟨0, sevm, d, .ok post, exc⟩ post sevm) accountProg sevm d
      SlhAcctLift.t_0000_c0 (.halted post) :=
    runXQ_of_exec SlhAcctLift.cert_check hcode hfork.rules_stateGas_none exc
  obtain ⟨dV, gV, V, ii, is, oi, os, S', hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV, hq⟩ :=
    postTask_prefixQ hfork hs hr h0 hV hsel hL hL32 run
  obtain ⟨pc, e, hle, hat⟩ := hq
  exact ⟨pc, dV, e, gV, V, ii, is, oi, os, S', hle, hat, hsV, hA, hwarm, hVR, hzi, hzo, hmV, hcV⟩

end Blanc.Lift.BrainChain.SlhAcct
