import Blanc.Lift.BrainChain.SlhAcct.Prefix

/-!
# The post under 12M

A transaction with gas limit `T` pays its intrinsic gas `I` and runs the account's frame with
`T - I`. The post fits a 12,000,000 limit when the frame, run with `12,000,000 - I`, runs the same
way as with any larger gas. Two of the three facts that needs are proved:

* `postTask_gas`: every successful post lowers `adj` by at most `postW L + verifyW + gasMax +
  postB`, with each token and TaskBoard message charged at its budget, and ends with at most
  `postMem L` bytes of memory; so it uses at most `postC` (the memory price included);
* `postTask_prefix`: at the verifier's `STATICCALL` the frame has lowered `adj` by at most
  `postPreW L`, with at most `32 × (565 + ⌈L / 32⌉)` bytes of memory; so the verifier receives at
  least `gasMax` once the frame holds `postP L + ⌈64/63 × gasMax⌉` (`postP` adds the call's warm
  access and the memory price).

The third, that a run which succeeds at one gas succeeds the same way at less gas as long as both
facts leave room, is stated and not proved: `PostGasDown` for the account's frame, with the token
and TaskBoard frames bound by the same property at their budgets (`CalleeDownK`). `postTask_fits`
takes it as a hypothesis.
-/

namespace Blanc.Lift.BrainChain.SlhAcct

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcctLift

/-- A message the account sends to `A` (code `C`, static flag `st`, data meeting `Dp`) that
completes with at least its budget `B` completes the same way with any gas `g` from that budget
up: the same end state, and `g` less the same consumption left over. -/
def CalleeDownK (K : List (Adr × ByteArray)) (A : Adr) (C : ByteArray) (st : Bool)
    (Dp : Bytes → Prop) (B : Nat → Nat) : Prop :=
  ∀ (msg : Msg) (xl : Xlot) (child : Devm) (g : Nat), CallTo K A C st Dp msg → xl.Filled →
    ProcessMessage msg xl (.ok child) → B msg.data.length ≤ msg.gas → B msg.data.length ≤ g →
    ∃ (xl' : Xlot) (child' : Devm), xl'.Filled ∧ ProcessMessage { msg with gas := g } xl' (.ok child') ∧
      child'.withGasLeft 0 = child.withGasLeft 0 ∧ child'.gasLeft + msg.gas = child.gasLeft + g

/-- `CalleeDownK` for the three selectors the post sends. -/
structure CalleesDown (K : List (Adr × ByteArray)) (Ct Cb : ByteArray) (Bbal Bappr Bb : Nat → Nat) :
    Prop where
  bal : CalleeDownK K tokenAdr Ct true (SelIs balanceOfSel) Bbal
  appr : CalleeDownK K tokenAdr Ct false (SelIs approveSel) Bappr
  post : CalleeDownK K boardAdr Cb false BoardPostData Bb

/-- What a successful post uses: `postTask_gas`'s bound plus the price of its final memory. -/
def postC (L : Nat) (Bbal Bappr Bb : Nat → Nat) : Nat :=
  postW L + verifyW + gasMax + postB Bbal Bappr Bb L + calculateMemoryGasCost (postMem L)

/-- The largest reserve a later call needs: `⌈B / 63⌉` of the largest token or TaskBoard budget. -/
def postR (L : Nat) (Bbal Bappr Bb : Nat → Nat) : Nat :=
  max ((Bb (0xa4 + (L + 31) / 32 * 32) + 62) / 63) (max ((Bappr 68 + 62) / 63) ((Bbal 36 + 62) / 63))

/-- What the frame needs before the verifier call besides `⌈64/63 × gasMax⌉`: `postPreW L`, the
call's warm access (100) and the price of the memory window. -/
def postP (L : Nat) : Nat := postPreW L + 100 + calculateMemoryGasCost (32 * (565 + (L + 31) / 32))

/-- **Downward gas independence of the post (stated, not proved).** A post that succeeds with the
frame's gas `d.gasLeft`, in a world where the token and the TaskBoard meet `Callees` and
`CalleesDown`, and whose run has the profile the walks prove, succeeds the same way with any gas
`g` that covers `postC + postR` and `postP + ⌈64/63 × gasMax⌉`. -/
def PostGasDown : Prop :=
  ∀ {sevm : Sevm} {d post : Devm} {L : Nat} {K : List (Adr × ByteArray)} {Ct Cb : ByteArray}
    {Bbal Bappr Bb : Nat → Nat} (g : Nat) (exc : Exec 0 sevm d (.ok post)),
    sevm.code = SlhAcct.code → CoveredFork sevm.benvStat.fork →
    decide (sevm.benvStat.rules.isPrecomp 2) = true →
    decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false →
    d.stack = [] → Ready d → d.memory = Mem.empty → d.getCode verifierAdr = SlhCap.code →
    Sevm.dataWord sevm 0 >>> 224 = postSel → (uriLen sevm).toNat = L → L < 2 ^ 32 →
    Callees K Ct Cb Bbal Bappr Bb → CalleesDown K Ct Cb Bbal Bappr Bb → CodesAt K d.state →
    -- the run's profile, as `postTask_gas` and `postTask_prefix` prove it
    d.gasLeft ≤ post.gasLeft + postC L Bbal Bappr Bb →
    PostAtVerifier exc L →
    postC L Bbal Bappr Bb + postR L Bbal Bappr Bb ≤ g →
    postP L + (64 * gasMax + 62) / 63 ≤ g →
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft g) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧ post'.gasLeft + d.gasLeft = post.gasLeft + g

/-! ## The arithmetic -/

/-- The first term, `intrinsic + C + R`, at the measured budgets with the TaskBoard's `post` at
209,404 plus 263 a URI word beyond two, for a brief URI of `w` ≤ 68 words (2,176 bytes): at most
12,000,000 (11,970,290 at 68 words, 11,917,917 at the bound run's two). -/
theorem fit_first : ∀ w, w < 69 →
    21000 + 16 * (16836 + 32 * w) + (192045 + 9 * w) + verifyW + gasMax +
        (6 * 24325 + 2 * 2537 + (209404 + 263 * (w - 2))) + calculateMemoryGasCost (0x46a0 + w * 32) +
        (209404 + 263 * (w - 2) + 62) / 63 ≤ 12000000 := by
  decide

/-- The second term, `intrinsic + P + ⌈64/63 × gasMax⌉`, for a brief URI of `w` ≤ 68 words. -/
theorem fit_second : ∀ w, w < 69 →
    21000 + 16 * (16836 + 32 * w) + (47414 + 9 * w + 100 + calculateMemoryGasCost (32 * (565 + w))) +
        (64 * gasMax + 62) / 63 ≤ 12000000 := by
  decide

/-- At the bound run's 53-byte brief URI (two words, 16,900 bytes of calldata) the two terms are
11,917,917 and 11,579,936: the first binds, 82,083 under 12M. -/
theorem fit_53 :
    21000 + 16 * 16900 + (192045 + 9 * 2) + verifyW + gasMax + (6 * 24325 + 2 * 2537 + 209404) +
        calculateMemoryGasCost (0x46a0 + 2 * 32) + (209404 + 62) / 63 = 11917917 ∧
      21000 + 16 * 16900 + (47414 + 9 * 2 + 100 + calculateMemoryGasCost (32 * (565 + 2))) +
        (64 * gasMax + 62) / 63 = 11579936 := by
  constructor <;> decide

/-- **The post fits 12M**, given `PostGasDown`. A post that succeeds at any gas, with a brief URI of
at most 2,176 bytes, calldata of at most 16,836 + 32 × ⌈L / 32⌉ bytes (its canonical encoding;
the decoder ignores trailing bytes, so a longer envelope is excluded here), intrinsic gas `I` at
most 21,000 + 16 per calldata byte (the transaction's base cost and its calldata at the nonzero
price; no access list, no creation), and the token and TaskBoard within the
measured budgets (`balanceOf` 2,537, `approve` 24,325, the TaskBoard's `post` 209,404 plus 263 a
URI word beyond two), runs the same way in the frame a 12,000,000 gas limit leaves: `12,000,000 -
I`. `postTask_gas` and `postTask_prefix` supply the run's profile that `PostGasDown` asks for. -/
theorem postTask_fits (hGD : PostGasDown) {sevm : Sevm} {d post : Devm} {L : Nat}
    {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hLmax : L ≤ 2176)
    (hCe : Callees K Ct Cb Bbal Bappr Bb) (hCd : CalleesDown K Ct Cb Bbal Bappr Bb)
    (hK : CodesAt K d.state)
    (hBal : Bbal 36 ≤ 2537) (hAppr : Bappr 68 ≤ 24325)
    (hBb : Bb (0xa4 + (L + 31) / 32 * 32) ≤ 209404 + 263 * ((L + 31) / 32 - 2))
    (hn : sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32)) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  have hL32 : L < 2 ^ 32 := by omega
  obtain ⟨D, hD, hc, hmem⟩ := postTask_gas hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hK
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + postC L Bbal Bappr Bb := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost (postMem L) := calculateMemoryGasCost_mono hmem
    unfold postC
    omega
  have hP := postTask_prefix hcode hfork hs hr h0 hV hsel hL hL32 exc
  have hw : (L + 31) / 32 < 69 := by omega
  have hR : postR L Bbal Bappr Bb ≤ (209404 + 263 * ((L + 31) / 32 - 2) + 62) / 63 := by
    unfold postR
    exact max_le (by omega) (max_le (by omega) (by omega))
  have h1 := fit_first ((L + 31) / 32) hw
  have h2 := fit_second ((L + 31) / 32) hw
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hCd hK hused hP
    ?_ ?_
  · unfold postC postB postW postMem
    generalize gasMax = G at h1 ⊢
    generalize verifyW = V at h1 ⊢
    generalize calculateMemoryGasCost (0x46a0 + (L + 31) / 32 * 32) = M at h1 ⊢
    omega
  · unfold postP
    rw [postPreW_eq]
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    generalize calculateMemoryGasCost (32 * (565 + (L + 31) / 32)) = M at h2 ⊢
    omega

/-! ## A board budget for every state

`CalleeGasK` bounds every message to the TaskBoard's code, whatever the board's and the token's
storage hold. The bound run measured 209,404 for the first post with appeals off, no fee router, the
guard set and the token's allowance and balance slots warm; other states cost more (appeals on, an
unset guard slot, cold or clean token slots). The theorems below take the board's budget as the
largest the 12M inequality allows for brief URIs up to two words. -/

/-- With a TaskBoard budget of 290,204 the first term is at most 12,000,000 for brief URIs of up to
two words (exactly 12,000,000 at two); a budget of 290,205 breaks it at two words. -/
theorem fit_first_board : (∀ w, w < 3 →
    21000 + 16 * (16836 + 32 * w) + (192045 + 9 * w) + verifyW + gasMax +
        (6 * 24325 + 2 * 2537 + 290204) + calculateMemoryGasCost (0x46a0 + w * 32) +
        (290204 + 62) / 63 ≤ 12000000) ∧
    12000000 < 21000 + 16 * (16836 + 32 * 2) + (192045 + 9 * 2) + verifyW + gasMax +
        (6 * 24325 + 2 * 2537 + 290205) + calculateMemoryGasCost (0x46a0 + 2 * 32) +
        (290205 + 62) / 63 := by
  decide

/-- **The post fits 12M with a board budget for every state**, given `PostGasDown`: as
`postTask_fits`, for brief URIs of at most 64 bytes (the bound run's is 53), with the TaskBoard's
`post` at most 290,204 instead of the bound run's measured 209,404. -/
theorem postTask_fits_board (hGD : PostGasDown) {sevm : Sevm} {d post : Devm} {L : Nat}
    {K : List (Adr × ByteArray)} {Ct Cb : ByteArray} {Bbal Bappr Bb : Nat → Nat} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hLmax : L ≤ 64)
    (hCe : Callees K Ct Cb Bbal Bappr Bb) (hCd : CalleesDown K Ct Cb Bbal Bappr Bb)
    (hK : CodesAt K d.state)
    (hBal : Bbal 36 ≤ 2537) (hAppr : Bappr 68 ≤ 24325)
    (hBb : Bb (0xa4 + (L + 31) / 32 * 32) ≤ 290204)
    (hn : sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32)) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  have hL32 : L < 2 ^ 32 := by omega
  obtain ⟨D, hD, hc, hmem⟩ := postTask_gas hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hK
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + postC L Bbal Bappr Bb := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost (postMem L) := calculateMemoryGasCost_mono hmem
    unfold postC
    omega
  have hP := postTask_prefix hcode hfork hs hr h0 hV hsel hL hL32 exc
  have hw : (L + 31) / 32 < 3 := by omega
  have hR : postR L Bbal Bappr Bb ≤ (290204 + 62) / 63 := by
    unfold postR
    exact max_le (by omega) (max_le (by omega) (by omega))
  have h1 := fit_first_board.1 ((L + 31) / 32) hw
  have h2 := fit_second ((L + 31) / 32) (by omega)
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hCd hK hused hP
    ?_ ?_
  · unfold postC postB postW postMem
    generalize gasMax = G at h1 ⊢
    generalize verifyW = V at h1 ⊢
    generalize calculateMemoryGasCost (0x46a0 + (L + 31) / 32 * 32) = M at h1 ⊢
    omega
  · unfold postP
    rw [postPreW_eq]
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    generalize calculateMemoryGasCost (32 * (565 + (L + 31) / 32)) = M at h2 ⊢
    omega

end Blanc.Lift.BrainChain.SlhAcct
