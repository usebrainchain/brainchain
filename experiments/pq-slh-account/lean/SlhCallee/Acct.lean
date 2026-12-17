import Blanc.Lift.BrainChain.SlhCallee.Tok
import Blanc.Lift.BrainChain.SlhCallee.BrdHead

/-!
# The account's callee budgets, from the callees' bytes

`WCallees` and `Callees` assume, of the token and the TaskBoard, a gas and an output budget for each
selector the account sends them. `SlhCallee.Tok` proves the token's from its pinned runtime and the
`Brd*` modules the TaskBoard's `post` from its pinned runtime, each over every storage state; this
module puts them in the account's terms. What stays assumed is where the code sits: the token's
runtime at `tokenAdr` and the TaskBoard's at `boardAdr`, as `K` and `CodesAt K` say.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

/-- The token's runtime is not a delegation designator. -/
theorem tok_nd : getDelegatedCodeAddress SlhTokLift.code = none := by
  decide +kernel

/-- An output bound carries up to any larger one. -/
theorem CalleeOutK.mono {K : List (Adr × ByteArray)} {A : Adr} {C : ByteArray} {st : Bool}
    {Dp : Bytes → Prop} {n m : Nat} (h : CalleeOutK K A C st Dp n) (hnm : n ≤ m) :
    CalleeOutK K A C st Dp m :=
  fun msg xl child hct hfill hpm => le_trans (h msg xl child hct hfill hpm) hnm

/-- **`withdraw`'s token, proved.** With the token's pinned runtime at `tokenAdr`, `WCallees`
holds at the budgets proved from its bytes: `balanceOf` 2,546 and `transfer` 29,640. -/
theorem wcallees_tok {K : List (Adr × ByteArray)} (hne : NonEmptyK K)
    (htok : (tokenAdr, SlhTokLift.code) ∈ K) :
    WCallees K SlhTokLift.code (fun _ => 2546) (fun _ => 29640) where
  nonempty := hne
  token := htok
  tokenNd := tok_nd
  balGas := tok_balGas K true
  balOut := CalleeOutK.mono (tok_balOut K true) (by decide)
  trGas := tok_trGas K
  trOut := CalleeOutK.mono (tok_trOut K) (by decide)

/-- **The post's token, proved.** With the token's pinned runtime at `tokenAdr`, `Callees` holds
at the budgets proved from its bytes, `balanceOf` 2,546 and `approve` 24,334, given the
TaskBoard's code `Cb` at `boardAdr` and a budget `Bb` for its `post`. -/
theorem callees_tok {K : List (Adr × ByteArray)} {Cb : ByteArray} {Bb : Nat → Nat}
    (hne : NonEmptyK K) (htok : (tokenAdr, SlhTokLift.code) ∈ K) (hbrd : (boardAdr, Cb) ∈ K)
    (hbnd : getDelegatedCodeAddress Cb = none)
    (hpg : CalleeGasK K boardAdr Cb false BoardPostData Bb)
    (hpo : CalleeOutK K boardAdr Cb false BoardPostData 1024) :
    Callees K SlhTokLift.code Cb (fun _ => 2546) (fun _ => 24334) Bb where
  nonempty := hne
  token := htok
  board := hbrd
  tokenNd := tok_nd
  boardNd := hbnd
  balGas := tok_balGas K true
  balOut := CalleeOutK.mono (tok_balOut K true) (by decide)
  apprGas := tok_apprGas K
  apprOut := CalleeOutK.mono (tok_apprOut K) (by decide)
  postGas := hpg
  postOut := hpo

/-- The two terms for `withdraw` at its canonical 16,644 bytes of calldata with the token's proved
budgets (`transfer` 29,640, `balanceOf` 2,546): 11,482,074 and 11,564,270. The second binds,
435,730 under 12M. -/
theorem wd_fit_tok :
    21000 + 16 * 16644 + (wdW + verifyW + gasMax + (29640 + 2 * 2546) +
        calculateMemoryGasCost wdMem) + (29640 + 62) / 63 = 11482074 ∧
      21000 + 16 * 16644 + wdP + (64 * gasMax + 62) / 63 = 11564270 := by
  constructor <;> decide

/-- **`withdraw` fits 12M on the token's proved budgets**, given `WithdrawGasDown` and
`WCalleesDown`: as `withdraw_fits`, with the token's pinned runtime at `tokenAdr` in place of the
budget hypotheses. -/
theorem withdraw_fits_tok (hGD : WithdrawGasDown) {sevm : Sevm} {d post : Devm}
    {K : List (Adr × ByteArray)} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel)
    (hne : NonEmptyK K) (htok : (tokenAdr, SlhTokLift.code) ∈ K)
    (hCd : WCalleesDown K SlhTokLift.code (fun _ => 2546) (fun _ => 29640))
    (hK : CodesAt K d.state)
    (hn : sevm.data.length ≤ 16644) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  have hCe := wcallees_tok hne htok
  obtain ⟨D, hD, hc, hmem⟩ := withdraw_gas hfork hpre hVnp hs hr h0 hV hsel hCe hK
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + wdC (fun _ => 2546) (fun _ => 29640) := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost wdMem := calculateMemoryGasCost_mono hmem
    unfold wdC
    omega
  have hP := withdraw_prefix hcode hfork hs hr h0 hV hsel exc
  have hR : wdR (fun _ => 2546) (fun _ => 29640) ≤ (29640 + 62) / 63 := by
    unfold wdR
    decide
  obtain ⟨h1, h2⟩ := wd_fit_tok
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hCe hCd hK hused hP ?_ ?_
  · unfold wdC wdB
    beta_reduce
    generalize gasMax = G at h1 ⊢
    generalize verifyW = V at h1 ⊢
    generalize calculateMemoryGasCost wdMem = M at h1 ⊢
    generalize wdW = A at h1 ⊢
    omega
  · generalize wdP = P at h2 ⊢
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    omega

/-- With the token's proved budgets (`approve` 24,334, `balanceOf` 2,546) and a TaskBoard budget of
290,133, the post's first term is at most 12,000,000 for brief URIs of up to two words (exactly
12,000,000 at two words less 1); a budget of 290,134 breaks it at two words. -/
theorem fit_first_tok : (∀ w, w < 3 →
    21000 + 16 * (16836 + 32 * w) + (192045 + 9 * w) + verifyW + gasMax +
        (6 * 24334 + 2 * 2546 + 290133) + calculateMemoryGasCost (0x46a0 + w * 32) +
        (290133 + 62) / 63 ≤ 12000000) ∧
    12000000 < 21000 + 16 * (16836 + 32 * 2) + (192045 + 9 * 2) + verifyW + gasMax +
        (6 * 24334 + 2 * 2546 + 290134) + calculateMemoryGasCost (0x46a0 + 2 * 32) +
        (290134 + 62) / 63 := by
  decide

/-- **The post fits 12M on the token's proved budgets**, given `PostGasDown` and `CalleesDown`: as
`postTask_fits_board`, with the token's pinned runtime at `tokenAdr` in place of the token's budget
hypotheses, for brief URIs of at most 64 bytes, and the TaskBoard's `post` within 290,133. -/
theorem postTask_fits_tok (hGD : PostGasDown) {sevm : Sevm} {d post : Devm} {L : Nat}
    {K : List (Adr × ByteArray)} {Cb : ByteArray} {Bb : Nat → Nat} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hLmax : L ≤ 64)
    (hne : NonEmptyK K) (htok : (tokenAdr, SlhTokLift.code) ∈ K) (hbrd : (boardAdr, Cb) ∈ K)
    (hbnd : getDelegatedCodeAddress Cb = none)
    (hpg : CalleeGasK K boardAdr Cb false BoardPostData Bb)
    (hpo : CalleeOutK K boardAdr Cb false BoardPostData 1024)
    (hCd : CalleesDown K SlhTokLift.code Cb (fun _ => 2546) (fun _ => 24334) Bb)
    (hK : CodesAt K d.state)
    (hBb : Bb (0xa4 + (L + 31) / 32 * 32) ≤ 290133)
    (hn : sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32)) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  have hCe := callees_tok hne htok hbrd hbnd hpg hpo
  have hL32 : L < 2 ^ 32 := by omega
  obtain ⟨D, hD, hc, hmem⟩ := postTask_gas hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hK
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + postC L (fun _ => 2546) (fun _ => 24334) Bb := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost (postMem L) := calculateMemoryGasCost_mono hmem
    unfold postC
    omega
  have hP := postTask_prefix hcode hfork hs hr h0 hV hsel hL hL32 exc
  have hw : (L + 31) / 32 < 3 := by omega
  have hR : postR L (fun _ => 2546) (fun _ => 24334) Bb ≤ (290133 + 62) / 63 := by
    unfold postR
    beta_reduce
    exact max_le (by omega) (max_le (by omega) (by omega))
  have h1 := fit_first_tok.1 ((L + 31) / 32) hw
  have h2 := fit_second ((L + 31) / 32) (by omega)
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hCd hK hused hP
    ?_ ?_
  · unfold postC postB SlhAcct.postW postMem
    beta_reduce
    generalize gasMax = G at h1 ⊢
    generalize verifyW = V at h1 ⊢
    generalize calculateMemoryGasCost (0x46a0 + (L + 31) / 32 * 32) = M at h1 ⊢
    omega
  · unfold postP
    rw [postPreW_eq]
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    generalize calculateMemoryGasCost (32 * (565 + (L + 31) / 32)) = M at h2 ⊢
    omega

/-! ## The TaskBoard's `post`, proved -/

/-- The URI's bound the walk uses for `n` bytes of data: the data less the head. -/
def brdLm (n : Nat) : Nat := n - 0xa4

/-- The memory words the walk allows for `n` bytes of data. -/
def brdW (n : Nat) : Nat := max 40 ((0x420 + brdLm n + 31) / 32)

/-- **The TaskBoard's `post` budget for `n` bytes of data**, proved from its bytes: 264,402, 259 for
each word of the URI's bound, and the memory the walk allows. 265,043 at 228 bytes (a URI of up to
64 bytes). -/
def brdBudget (n : Nat) : Nat := 264402 + 259 * ((brdLm n + 31) / 32) + memW (brdW n)

theorem brdBudget_228 : brdBudget 228 = 265043 := by decide

theorem brd_np {s : BenvStat} (h : CoveredFork s.fork) :
    decide (s.rules.isPrecomp boardAdr) = false :=
  h.cases (motive := fun f => decide ((Fork.ruleSet f).isPrecomp boardAdr) = false)
    (by decide) (by decide) (by decide) (by decide)

/-- Every run of the TaskBoard's frame on a non-static `post` message whose URI sits at offset
0x80 ends within `brdBudget` of the data's size and 100 bytes, in a world where the token's and the
board's runtimes sit at their addresses. -/
theorem brd_post_fine {msg : Msg} (hcode : msg.code = SlhBrdLift.code)
    (hfork : CoveredFork msg.benv.stat.fork) (hst : msg.isStatic = false)
    (htgt : msg.currentTarget = boardAdr) (hK : CodesAt brdK msg.benv.state)
    (hD : BoardPostData msg.data) :
    ∀ ex, Exec 0 (initSevm msg) (initDevm msg) ex →
      Fine msg.gas (brdBudget msg.data.length) 100 ex := by
  intro ex exc
  have run := runE_of_exec SlhBrdLift.cert_check hcode hfork.rules_stateGas_none exc
  have h80 : Sevm.dataWord (initSevm msg) (Bytes.toB256 [100]) = Bytes.toB256 [128] := by
    unfold Sevm.dataWord
    show Bytes.toB256 (msg.data.sliceD (Bytes.toB256 [100]).toNat 32 0) = _
    rw [show (Bytes.toB256 [100]).toNat = 0x64 by decide +kernel, hD.2, B256.toB256_toBytes]
  have hWL : 0x420 + brdLm msg.data.length ≤ 32 * brdW msg.data.length := by
    unfold brdW
    have := Nat.le_max_right 40 ((0x420 + brdLm msg.data.length + 31) / 32)
    omega
  exact brd_post (a := msg.gas) (W := brdW msg.data.length) (Lm := brdLm msg.data.length) hfork hcode
    hst htgt (sel_word (sel := boardPostSel) rfl hD.1) h80
    (show msg.data.length ≤ 0xa4 + brdLm msg.data.length by unfold brdLm; omega)
    (Nat.le_max_left _ _) hWL (le_refl _)
    (show AMem (brdW msg.data.length) (initDevm msg).memory [] from
      ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩) rfl
    (show AccS (initSevm msg) brdK [] (initDevm msg) from ⟨hK, fun _ h => nomatch h⟩) rfl
    (by rw [adj_init]; omega) run

/-- **The TaskBoard's `post` budget.** Every non-static `post` message the account can send the
TaskBoard's code (selector and URI offset as `BoardPostData` says), from any state, leaves at least
its gas less `brdBudget` of its data's size. -/
theorem brd_postGas (K : List (Adr × ByteArray)) (htok : (tokenAdr, SlhTokLift.code) ∈ K)
    (hbrd : (boardAdr, SlhBrdLift.code) ∈ K) :
    CalleeGasK K boardAdr SlhBrdLift.code false BoardPostData brdBudget :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (brd_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (brd_post_fine hct.code hct.fork hct.static hct.target (brdK_of hct.world htok hbrd) hct.data)).1

/-- **The TaskBoard's `post` return data**: at most 100 bytes (32 on success, a revert's own data
up to 100 bytes otherwise). -/
theorem brd_postOut (K : List (Adr × ByteArray)) (htok : (tokenAdr, SlhTokLift.code) ∈ K)
    (hbrd : (boardAdr, SlhBrdLift.code) ∈ K) :
    CalleeOutK K boardAdr SlhBrdLift.code false BoardPostData 100 :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (brd_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (brd_post_fine hct.code hct.fork hct.static hct.target (brdK_of hct.world htok hbrd) hct.data)).2

/-- **The post's callees, proved.** With the token's and the TaskBoard's pinned runtimes at their
addresses, `Callees` holds at the budgets proved from their bytes: `balanceOf` 2,546, `approve`
24,334 and the TaskBoard's `post` `brdBudget`. -/
theorem callees_proved {K : List (Adr × ByteArray)} (hne : NonEmptyK K)
    (htok : (tokenAdr, SlhTokLift.code) ∈ K) (hbrd : (boardAdr, SlhBrdLift.code) ∈ K) :
    Callees K SlhTokLift.code SlhBrdLift.code (fun _ => 2546) (fun _ => 24334) brdBudget :=
  callees_tok hne htok hbrd brd_nd (brd_postGas K htok hbrd)
    (CalleeOutK.mono (brd_postOut K htok hbrd) (by decide))

/-- With every callee budget proved, the post's first term for a brief URI of up to two words
leaves at least 25,000 under 12,000,000 at the 3,300-step cap. -/
theorem fit_first_proved : ∀ w, w < 3 →
    21000 + 16 * (16836 + 32 * w) + (192045 + 9 * w) + verifyW + gasMax +
        (6 * 24334 + 2 * 2546 + brdBudget (0xa4 + w * 32)) +
        calculateMemoryGasCost (0x46a0 + w * 32) + (brdBudget (0xa4 + w * 32) + 62) / 63 + 25000 ≤
      12000000 := by
  decide

/-- At two URI words the first term is 11,974,512, 25,488 under 12M; 15 steps more on the cap
(325 gas each) would leave 20,613. -/
theorem fit_first_proved_2 :
    21000 + 16 * (16836 + 32 * 2) + (192045 + 9 * 2) + verifyW + gasMax +
        (6 * 24334 + 2 * 2546 + brdBudget (0xa4 + 2 * 32)) +
        calculateMemoryGasCost (0x46a0 + 2 * 32) + (brdBudget (0xa4 + 2 * 32) + 62) / 63 =
      11974512 := by
  decide

/-- **The post fits 12M on every callee's proved budget**, given `PostGasDown` and `CalleesDown`:
as `postTask_fits_tok`, with the TaskBoard's pinned runtime at `boardAdr` in place of the board's
budget hypotheses, for brief URIs of at most 64 bytes. -/
theorem postTask_fits_proved (hGD : PostGasDown) {sevm : Sevm} {d post : Devm} {L : Nat}
    {K : List (Adr × ByteArray)} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hLmax : L ≤ 64)
    (hne : NonEmptyK K) (htok : (tokenAdr, SlhTokLift.code) ∈ K)
    (hbrd : (boardAdr, SlhBrdLift.code) ∈ K)
    (hCd : CalleesDown K SlhTokLift.code SlhBrdLift.code (fun _ => 2546) (fun _ => 24334) brdBudget)
    (hK : CodesAt K d.state)
    (hn : sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32)) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    ∃ post', Nonempty (Exec 0 sevm (d.withGasLeft (12000000 - I)) (.ok post')) ∧
      post'.withGasLeft 0 = post.withGasLeft 0 ∧
      post'.gasLeft + d.gasLeft = post.gasLeft + (12000000 - I) := by
  have hCe := callees_proved hne htok hbrd
  have hL32 : L < 2 ^ 32 := by omega
  obtain ⟨D, hD, hc, hmem⟩ := postTask_gas hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hK
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + postC L (fun _ => 2546) (fun _ => 24334) brdBudget := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost (postMem L) := calculateMemoryGasCost_mono hmem
    unfold postC
    omega
  have hP := postTask_prefix hcode hfork hs hr h0 hV hsel hL hL32 exc
  have hw : (L + 31) / 32 < 3 := by omega
  have hbb : 264402 ≤ brdBudget (0xa4 + (L + 31) / 32 * 32) := by unfold brdBudget; omega
  have hR : postR L (fun _ => 2546) (fun _ => 24334) brdBudget ≤
      (brdBudget (0xa4 + (L + 31) / 32 * 32) + 62) / 63 := by
    unfold postR
    beta_reduce
    exact max_le (le_refl _) (max_le (by omega) (by omega))
  have h1 := fit_first_proved ((L + 31) / 32) hw
  have h2 := fit_second ((L + 31) / 32) (by omega)
  refine hGD (12000000 - I) exc hcode hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hCd hK hused hP
    ?_ ?_
  · unfold postC postB SlhAcct.postW postMem
    beta_reduce
    generalize gasMax = G at h1 ⊢
    generalize verifyW = V at h1 ⊢
    generalize calculateMemoryGasCost (0x46a0 + (L + 31) / 32 * 32) = M at h1 ⊢
    generalize brdBudget (0xa4 + (L + 31) / 32 * 32) = bb at h1 hR ⊢
    omega
  · unfold postP
    rw [postPreW_eq]
    generalize (64 * gasMax + 62) / 63 = G at h2 ⊢
    generalize calculateMemoryGasCost (32 * (565 + (L + 31) / 32)) = M at h2 ⊢
    omega

end Blanc.Lift.BrainChain.SlhCallee
