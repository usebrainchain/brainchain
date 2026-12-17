import Blanc.Lift.BrainChain.SlhAcct.Authorize
import Blanc.Lift.BrainChain.SlhAcct.Revoke
import Blanc.Lift.BrainChain.SlhAcct.RevokeAll
import Blanc.Lift.BrainChain.SlhCallee.Acct

/-!
# Gas consumed by a successful account action

These inequalities concern one execution. They include intrinsic gas and charge all
calldata bytes at the nonzero rate. They use no gas-independence hypothesis and make
no assertion about whether a call supplied with a smaller gas limit will succeed.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

private theorem withIntrinsic {I n N start finish cost limit : Nat}
    (hi : I ≤ 21000 + 16 * n) (hn : n ≤ N) (hc : start ≤ finish + cost)
    (hb : 21000 + 16 * N + cost ≤ limit) : start + I ≤ finish + limit := by
  omega

theorem authorize_spent {sevm : Sevm} {d post : Devm} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = authorizeSel)
    (hn : sevm.data.length ≤ 16772) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    d.gasLeft + I ≤ post.gasLeft + 11658873 := by
  obtain ⟨D, hD, hc, hmem⟩ := authorize_gas hfork hpre hVnp hs hr h0 hV hsel
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + auC := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost auMem := calculateMemoryGasCost_mono hmem
    unfold auC
    omega
  refine withIntrinsic hI hn hused ?_
  exact le_of_eq au_fit.1

theorem revoke_spent {sevm : Sevm} {d post : Devm} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeSel)
    (hn : sevm.data.length ≤ 16612) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    d.gasLeft + I ≤ post.gasLeft + 11464975 := by
  obtain ⟨D, hD, hc, hmem⟩ := revoke_gas hfork hpre hVnp hs hr h0 hV hsel
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + rvC := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost rvMem := calculateMemoryGasCost_mono hmem
    unfold rvC
    omega
  refine withIntrinsic hI hn hused ?_
  exact le_of_eq rv_fit.1

theorem revokeAll_spent {sevm : Sevm} {d post : Devm} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = revokeAllSel)
    (hn : sevm.data.length ≤ 16580) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    d.gasLeft + I ≤ post.gasLeft + 11435796 := by
  obtain ⟨D, hD, hc, hmem⟩ := revokeAll_gas hfork hpre hVnp hs hr h0 hV hsel
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + raC := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost raMem := calculateMemoryGasCost_mono hmem
    unfold raC
    omega
  refine withIntrinsic hI hn hused ?_
  exact le_of_eq ra_fit.1

theorem withdraw_spent {sevm : Sevm} {d post : Devm} {K : List (Adr × ByteArray)} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = withdrawSel)
    (hne : NonEmptyK K) (htok : (tokenAdr, SlhTokLift.code) ∈ K)
    (hK : CodesAt K d.state)
    (hn : sevm.data.length ≤ 16644) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    d.gasLeft + I ≤ post.gasLeft + 11481603 := by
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
  refine withIntrinsic hI hn hused ?_
  decide

theorem postTask_spent {sevm : Sevm} {d post : Devm} {L : Nat} {K : List (Adr × ByteArray)} {I : Nat}
    (hcode : sevm.code = SlhAcct.code) (hfork : CoveredFork sevm.benvStat.fork)
    (hpre : decide (sevm.benvStat.rules.isPrecomp 2) = true)
    (hVnp : decide (sevm.benvStat.rules.isPrecomp verifierAdr) = false)
    (hs : d.stack = []) (hr : Ready d) (h0 : d.memory = Mem.empty)
    (hV : d.getCode verifierAdr = SlhCap.code)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = postSel)
    (hL : (uriLen sevm).toNat = L) (hLmax : L ≤ 64)
    (hne : NonEmptyK K) (htok : (tokenAdr, SlhTokLift.code) ∈ K)
    (hbrd : (boardAdr, SlhBrdLift.code) ∈ K)
    (hK : CodesAt K d.state)
    (hn : sevm.data.length ≤ 16836 + 32 * ((L + 31) / 32)) (hI : I ≤ 21000 + 16 * sevm.data.length)
    (exc : Exec 0 sevm d (.ok post)) :
    d.gasLeft + I ≤ post.gasLeft + 11970304 := by
  have hL32 : L < 2 ^ 32 := by omega
  have hCe := callees_proved hne htok hbrd
  obtain ⟨D, hD, hc, hmem⟩ := postTask_gas hfork hpre hVnp hs hr h0 hV hsel hL hL32 hCe hK
    (acct_runX hcode hfork.rules_stateGas_none exc)
  injection hD with hD
  subst hD
  have hused : d.gasLeft ≤ post.gasLeft + postC L (fun _ => 2546) (fun _ => 24334) brdBudget := by
    have h1 := gas_le_of_adj hc
    have h2 : phi post ≤ calculateMemoryGasCost (postMem L) := calculateMemoryGasCost_mono hmem
    unfold postC
    omega
  refine withIntrinsic hI hn hused ?_
  have h : ∀ w, w < 3 →
      21000 + 16 * (16836 + 32 * w) +
          (192045 + 9 * w + verifyW + gasMax + (6 * 24334 + 2 * 2546 + brdBudget (0xa4 + w * 32)) +
          calculateMemoryGasCost (0x46a0 + w * 32)) ≤ 11970304 := by
    decide
  exact h ((L + 31) / 32) (by omega)

end Blanc.Lift.BrainChain.SlhCallee
