import Blanc.Lift.BrainChain.SlhCallee.Kit
import Blanc.Lift.BrainChain.SlhTokLift.Check
import Blanc.Lift.BrainChain.SlhTokLift.CheckTries
import Blanc.Lift.BrainChain.SlhAcct.Withdraw

/-!
# The token's entries the account calls, charged over every storage state

The token is OpenZeppelin 5.0.2's ERC20 with `mint` (`SlhTok/Code.lean`, 1,644 bytes).  Each walk
below starts at pc 0 with the selector of one entry and follows every path the certificate allows
for it, the reverts and every stop included, to a bound on the gas the frame spends and the bytes it
returns.  Storage enters only through `SLOAD` and `SSTORE`, charged at their most (cold, and a
zero slot set) unless the walk shows a write cannot set a zero slot.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct
  Blanc.Lift.BrainChain.SlhTokLift

/-- The token's lifted program. -/
abbrev tokProg : List SFunc := SlhTokLift.cert.prog

/-- `balanceOf(address)`, `0x70a08231`, as a word. -/
def balanceOfW : B256 := Bytes.toB256 [0x70, 0xa0, 0x82, 0x31]

theorem memW8 : memW 8 = 24 := by decide

section Walk

variable {sevm : Sevm} {d : Devm} {o : OutE} {I : Devm → Prop} {img : Bytes}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x596, the address argument at 4: it returns the word, or reverts if the word is not an
address. -/
theorem tok_dec4 {t : B256} {X : List B256} {n : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhTokLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem 8 d.memory img) (ho : d.output = []) (run : RunE tokProg sevm d t_0596_c8 o) :
    Goal (adj d) 100 n (fun D => D.stack = Sevm.dataWord sevm (Bytes.toB256 [4]) :: X ∧
      adj d ≤ adj D + 58 ∧ I D ∧ AMem 8 D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhTokLift.codeTries hcode (k := k)
  cwalk
  cbranch
  · have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · cstop
    · exact ⟨hs, by omega, hI, hm, ho⟩
  · cwalk
    exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by decide) (by simp [litToNat])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x5ac, the address argument at 0x24: it returns the word, or reverts if the word is not an
address. -/
theorem tok_dec24 {t : B256} {X : List B256} {n : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhTokLift.code) (hj : jumpable sevm.code t.toNat = true)
    (hX : X.length ≤ 1000) (hs : d.stack = t :: X) (hIs : InvC I) (hI : I d)
    (hm : AMem 8 d.memory img) (ho : d.output = []) (run : RunE tokProg sevm d t_05ac_c9 o) :
    Goal (adj d) 100 n (fun D => D.stack = Sevm.dataWord sevm (Bytes.toB256 [36]) :: X ∧
      adj d ≤ adj D + 58 ∧ I D ∧ AMem 8 D.memory img ∧ D.output = []) o := by
  have hg : adj d ≤ adj d + 0 := le_refl _
  have jt := fun {k : Nat} => jumpable_of_T SlhTokLift.codeTries hcode (k := k)
  cwalk
  cbranch
  · have h' := ec_ret hIs hI hm ho run hs hj
    clear run hs hI hm ho
    rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
    · cstop
    · exact ⟨hs, by omega, hI, hm, ho⟩
  · cwalk
    exact goal_end hg (el_out (.inr rfl) run hs hm ho (by awtac)) (by decide) (by simp [litToNat])

/-- What `_update` (0x5c2) leaves: its arguments and return address popped, the invariant kept,
memory any image that keeps the free pointer at 0x80, and no output. -/
def UpdR (I : Devm → Prop) (X : List B256) (c : Nat) (d₁ D : Devm) : Prop :=
  D.stack = X ∧ adj d₁ ≤ adj D + c ∧ I D ∧
    (∃ img', AMem 8 D.memory img' ∧ ImgWord img' 0x40 (Bytes.toB256 [128])) ∧ D.output = []

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0x5c2, `_transfer` into `_update`: both balances read (2,100 each at worst), the sender's
written down (at most 2,900: it never sets a zero slot) and the receiver's written up (at most
20,000: the slot is warm), and the `Transfer` event; or a revert for a zero address or a short
balance. -/
theorem tok_upd {x1 x2 x3 t : B256} {X : List B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhTokLift.code) (hst : sevm.isStatic = false)
    (hj : jumpable sevm.code t.toNat = true) (hX : X.length ≤ 1000)
    (hs : d.stack = x1 :: x2 :: x3 :: t :: X)
    (hm : AMem 8 d.memory img) (hfp : ImgWord img 0x40 (Bytes.toB256 [128]))
    (ho : d.output = []) (run : RunE tokProg sevm d t_05c2_c10 o) :
    Goal (adj d) 29225 100 (UpdR (fun _ => True) X 29201 d) o := by
  have hIs := invC_true
  have hI : (fun _ => True) d := trivial
  have jt := fun {k : Nat} => jumpable_of_T SlhTokLift.codeTries hcode (k := k)
  have hIl : ∀ b k, True → (fun _ => True) (afterSload sevm b k) := fun _ _ _ => trivial
  have hIt : ∀ b k v, True → (fun _ => True) (afterSstore sevm b k v) := fun _ _ _ _ => trivial
  have hIg : ∀ (b : Devm) g, True → (fun _ => True) (b.addLog g) := fun _ _ _ => trivial
  have hg : adj d ≤ adj d + 0 := le_refl _
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalkm
      ckec
      csload
      cwarm
      cwalk
      cbranch
      · cwalkm
        ckec
        cunwarm
        csstore 2900 (sstoreCost_warm_dec hwm (sub_zero_of_nlt hw))
        cwalkm
        ckec
        cwalk
        csload
        cwarm
        cwalk
        cunwarm
        csstore 20000 (sstoreCost_warm hwm)
        cwalkm
        clog3
        have h' := ec_ret hIs hI hm ho run hs hj
        clear run hs hI hm ho
        rcases h' with hx | ⟨D, rfl, hs, hc, hI, hm, ho⟩
        · cstop
        · exact ⟨hs, by omega, hI, ⟨_, hm, by cfp⟩, ho⟩
      · cwalkm
        cout
    · cwalkm
      cout
  · cwalkm
    cout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `balanceOf`, from pc 0. -/
theorem tok_balanceOf {a : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhTokLift.code) (hsel : Sevm.dataWord sevm 0 >>> 224 = balanceOfW)
    (hm : AMem 8 d.memory []) (hs : d.stack = []) (ho : d.output = []) (hg : a ≤ adj d + 0)
    (run : RunE tokProg sevm d t_0000_c0 o) : Goal a 2546 32 (fun _ => False) o := by
  have hIs := invC_true
  have hI : (fun _ => True) d := trivial
  have jt := fun {k : Nat} => jumpable_of_T SlhTokLift.codeTries hcode (k := k)
  cwalk
  cstore
  cwalk
  cbranch
  · cwalk
    cout
  cwalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = balanceOfW :=
    hsel
  rw [e] at hs
  clear e
  cwalk
  cbranch <;> try exact absurd hw (by decide +kernel)
  iterate 6 (cwalk; cbranchTo <;> try exact absurd hw (by decide +kernel))
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalk
      ccall tok_dec4 (n := 32) hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm ho run
      have hIl : ∀ b k, True → (fun _ => True) (afterSload sevm b k) := fun _ _ _ => trivial
      cwalk
      cstore
      cwalk
      cstore
      cwalk
      ckec
      csload
      clear hwm
      cwalk
      cstore
      cwalk
      cout
    · cwalk
      cout
  · cwalk
    cout

/-- `approve(address,uint256)`, `0x095ea7b3`, as a word. -/
def approveW : B256 := Bytes.toB256 [0x09, 0x5e, 0xa7, 0xb3]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `approve`, from pc 0. -/
theorem tok_approve {a : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhTokLift.code) (hst : sevm.isStatic = false)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = approveW)
    (hm : AMem 8 d.memory []) (hs : d.stack = []) (ho : d.output = []) (hg : a ≤ adj d + 0)
    (run : RunE tokProg sevm d t_0000_c0 o) : Goal a 24334 100 (fun _ => False) o := by
  have hIs := invC_true
  have hI : (fun _ => True) d := trivial
  have jt := fun {k : Nat} => jumpable_of_T SlhTokLift.codeTries hcode (k := k)
  have hIl : ∀ b k, True → (fun _ => True) (afterSload sevm b k) := fun _ _ _ => trivial
  have hIt : ∀ b k v, True → (fun _ => True) (afterSstore sevm b k v) := fun _ _ _ _ => trivial
  have hIg : ∀ (b : Devm) g, True → (fun _ => True) (b.addLog g) := fun _ _ _ => trivial
  cwalk
  cstore
  cwalk
  cbranch
  · cwalk
    cout
  cwalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = approveW :=
    hsel
  rw [e] at hs
  clear e
  cwalk
  cbranch <;> try exact absurd hw (by decide +kernel)
  cwalk
  cbranchTo <;> try exact absurd hw (by decide +kernel)
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalk
      ccall tok_dec4 (n := 100) hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm ho run
      cwalk
      cbranch
      · cwalk
        cbranch
        · cwalkm
          ckec
          cwalkm
          ckec
          csstore 22100 (sstoreCost_le' _ _ _ _)
          cwalkm
          clog3
          cwalkm
          cout
        · cwalkm
          cout
      · cwalkm
        cout
    · cwalk
      cout
  · cwalk
    cout

/-- `transfer(address,uint256)`, `0xa9059cbb`, as a word. -/
def transferW : B256 := Bytes.toB256 [0xa9, 0x05, 0x9c, 0xbb]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `transfer`, from pc 0. -/
theorem tok_transfer {a : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhTokLift.code) (hst : sevm.isStatic = false)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = transferW)
    (hm : AMem 8 d.memory []) (hs : d.stack = []) (ho : d.output = []) (hg : a ≤ adj d + 0)
    (run : RunE tokProg sevm d t_0000_c0 o) : Goal a 29640 100 (fun _ => False) o := by
  have hIs := invC_true
  have hI : (fun _ => True) d := trivial
  have jt := fun {k : Nat} => jumpable_of_T SlhTokLift.codeTries hcode (k := k)
  cwalk
  cstore
  cwalk
  cbranch
  · cwalk
    cout
  cwalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = transferW :=
    hsel
  rw [e] at hs
  clear e
  cwalk
  cbranch <;> try exact absurd hw (by decide +kernel)
  iterate 8 (cwalk; cbranchTo <;> try exact absurd hw (by decide +kernel))
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalk
      ccall tok_dec4 (n := 100) hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm ho run
      cwalk
      ccallu tok_upd hfork hcode hst (jt (by decide +kernel)) (by croom) hs hm (by cfp) ho run
      cwalkm
      cout
    · cwalk
      cout
  · cwalk
    cout

/-- `transferFrom(address,address,uint256)`, `0x23b872dd`, as a word. -/
def transferFromW : B256 := Bytes.toB256 [0x23, 0xb8, 0x72, 0xdd]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `transferFrom`, from pc 0. -/
theorem tok_transferFrom {a : Nat} (hfork : CoveredFork sevm.benvStat.fork)
    (hcode : sevm.code = SlhTokLift.code) (hst : sevm.isStatic = false)
    (hsel : Sevm.dataWord sevm 0 >>> 224 = transferFromW)
    (hm : AMem 8 d.memory []) (hs : d.stack = []) (ho : d.output = []) (hg : a ≤ adj d + 0)
    (run : RunE tokProg sevm d t_0000_c0 o) : Goal a 35037 100 (fun _ => False) o := by
  have hIs := invC_true
  have hI : (fun _ => True) d := trivial
  have jt := fun {k : Nat} => jumpable_of_T SlhTokLift.codeTries hcode (k := k)
  have hIl : ∀ b k, True → (fun _ => True) (afterSload sevm b k) := fun _ _ _ => trivial
  have hIt : ∀ b k v, True → (fun _ => True) (afterSstore sevm b k v) := fun _ _ _ _ => trivial
  have hIg : ∀ (b : Devm) g, True → (fun _ => True) (b.addLog g) := fun _ _ _ => trivial
  cwalk
  cstore
  cwalk
  cbranch
  · cwalk
    cout
  cwalk
  have e : Sevm.dataWord sevm (Bytes.toB256 []) >>> (Bytes.toB256 [224]).toNat = transferFromW :=
    hsel
  rw [e] at hs
  clear e
  cwalk
  cbranch <;> try exact absurd hw (by decide +kernel)
  iterate 3 (cwalk; cbranchTo <;> try exact absurd hw (by decide +kernel))
  cwalk
  cbranch
  · cwalk
    cbranch
    · cwalk
      ccall tok_dec4 (n := 100) hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm ho run
      cwalk
      ccall tok_dec24 (n := 100) hfork hcode (jt (by decide +kernel)) (by croom) hs hIs hI hm ho run
      cwalkm
      ckec
      cwalkm
      ckec
      csload
      cwarm
      cwalk
      cbranch
      · cunwarm
        clear hwm
        cwalk
        ccallu tok_upd hfork hcode hst (jt (by decide +kernel)) (by croom) hs hm (by cfp) ho run
        cwalkm
        cout
      · cwalk
        cbranch
        · have hlt := hw
          cwalk
          cbranch
          · cwalk
            cbranch
            · cwalkm
              ckec
              cwalkm
              ckec
              cwalk
              cunwarm
              csstore 2900 (sstoreCost_warm_dec hwm (sub_zero_of_nlt hlt))
              cwalk
              cjump
              cwalk
              ccallu tok_upd hfork hcode hst (jt (by decide +kernel)) (by croom) hs hm (by cfp) ho run
              cwalkm
              cout
            · cwalkm
              cout
          · cwalkm
            cout
        · cwalkm
          cout
    · cwalk
      cout
  · cwalk
    cout

end Walk

/-! ## Frames -/

/-- The first four bytes of the data, as the dispatcher's selector word. -/
theorem sel_word {sevm : Sevm} {sel : Bytes} (hl : sel.length = 4) (h : SelIs sel sevm.data) :
    Sevm.dataWord sevm 0 >>> 224 = Bytes.toB256 sel := by
  have hs := Sevm.selector_eq_toB256_takeD_four sevm
  have hlen : 4 ≤ sevm.data.length := by
    have := congrArg List.length h
    rw [List.length_take, hl] at this
    omega
  rw [List.takeD_eq_take _ hlen] at hs
  unfold SelIs at h
  rw [h] at hs
  exact hs

/-- The token's address is not a precompile under any covered fork. -/
theorem tok_np {s : BenvStat} (h : CoveredFork s.fork) :
    decide (s.rules.isPrecomp tokenAdr) = false :=
  h.cases (motive := fun f => decide ((Fork.ruleSet f).isPrecomp tokenAdr) = false)
    (by decide) (by decide) (by decide) (by decide)

theorem adj_init (msg : Msg) : adj (initDevm msg) = msg.gas := by
  unfold adj phi
  show msg.gas + calculateMemoryGasCost Mem.empty.size = msg.gas
  rfl

theorem amem_init (msg : Msg) : AMem 8 (initDevm msg).memory [] :=
  ⟨Mem.reads_empty, Mem.wf_empty, Nat.zero_le _⟩

/-- Every run of the token's frame on a `balanceOf` message ends within 2,546 gas and 32 bytes. -/
theorem tok_balanceOf_fine {msg : Msg} (hcode : msg.code = SlhTokLift.code)
    (hfork : CoveredFork msg.benv.stat.fork) (hsel : SelIs balanceOfSel msg.data) :
    ∀ ex, Exec 0 (initSevm msg) (initDevm msg) ex → Fine msg.gas 2546 32 ex := by
  intro ex exc
  have run := runE_of_exec SlhTokLift.cert_check hcode hfork.rules_stateGas_none exc
  have h := tok_balanceOf (a := msg.gas) hfork hcode (sel_word (sel := balanceOfSel) rfl hsel)
    (amem_init msg) rfl rfl (by rw [adj_init]; omega) run
  exact h

/-- **`balanceOf`'s budget.** Every `balanceOf` message to the token's code, static or not, from
any state, leaves at least its gas less 2,546. -/
theorem tok_balGas (K : List (Adr × ByteArray)) (st : Bool) :
    CalleeGasK K tokenAdr SlhTokLift.code st (SelIs balanceOfSel) (fun _ => 2546) :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm (tok_balanceOf_fine hct.code hct.fork hct.data)).1

/-- **`balanceOf`'s return data**: at most 32 bytes. -/
theorem tok_balOut (K : List (Adr × ByteArray)) (st : Bool) :
    CalleeOutK K tokenAdr SlhTokLift.code st (SelIs balanceOfSel) 32 :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm (tok_balanceOf_fine hct.code hct.fork hct.data)).2

/-- Every run of the token's frame on a non-static `approve` message ends within 24,334 gas and
100 bytes. -/
theorem tok_approve_fine {msg : Msg} (hcode : msg.code = SlhTokLift.code)
    (hfork : CoveredFork msg.benv.stat.fork) (hst : msg.isStatic = false)
    (hsel : SelIs approveSel msg.data) :
    ∀ ex, Exec 0 (initSevm msg) (initDevm msg) ex → Fine msg.gas 24334 100 ex := by
  intro ex exc
  have run := runE_of_exec SlhTokLift.cert_check hcode hfork.rules_stateGas_none exc
  exact tok_approve (a := msg.gas) hfork hcode hst (sel_word (sel := approveSel) rfl hsel)
    (amem_init msg) rfl rfl (by rw [adj_init]; omega) run

/-- **`approve`'s budget.** Every non-static `approve` message to the token's code, from any state
(the allowance slot cold and zero at worst), leaves at least its gas less 24,334. -/
theorem tok_apprGas (K : List (Adr × ByteArray)) :
    CalleeGasK K tokenAdr SlhTokLift.code false (SelIs approveSel) (fun _ => 24334) :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (tok_approve_fine hct.code hct.fork hct.static hct.data)).1

/-- **`approve`'s return data**: at most 100 bytes (32 on success, an error's 36 on a revert). -/
theorem tok_apprOut (K : List (Adr × ByteArray)) :
    CalleeOutK K tokenAdr SlhTokLift.code false (SelIs approveSel) 100 :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (tok_approve_fine hct.code hct.fork hct.static hct.data)).2

/-- Every run of the token's frame on a non-static `transfer` message ends within 29,640 gas and
100 bytes. -/
theorem tok_transfer_fine {msg : Msg} (hcode : msg.code = SlhTokLift.code)
    (hfork : CoveredFork msg.benv.stat.fork) (hst : msg.isStatic = false)
    (hsel : SelIs transferSel msg.data) :
    ∀ ex, Exec 0 (initSevm msg) (initDevm msg) ex → Fine msg.gas 29640 100 ex := by
  intro ex exc
  have run := runE_of_exec SlhTokLift.cert_check hcode hfork.rules_stateGas_none exc
  exact tok_transfer (a := msg.gas) hfork hcode hst (sel_word (sel := transferSel) rfl hsel)
    (amem_init msg) rfl rfl (by rw [adj_init]; omega) run

/-- **`transfer`'s budget.** Every non-static `transfer` message to the token's code, from any
state, leaves at least its gas less 29,640: both balances cold, the receiver's zero. -/
theorem tok_trGas (K : List (Adr × ByteArray)) :
    CalleeGasK K tokenAdr SlhTokLift.code false (SelIs transferSel) (fun _ => 29640) :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (tok_transfer_fine hct.code hct.fork hct.static hct.data)).1

/-- **`transfer`'s return data**: at most 100 bytes. -/
theorem tok_trOut (K : List (Adr × ByteArray)) :
    CalleeOutK K tokenAdr SlhTokLift.code false (SelIs transferSel) 100 :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (tok_transfer_fine hct.code hct.fork hct.static hct.data)).2

/-- `transferFrom(address,address,uint256)`. -/
def transferFromSel : Bytes := [0x23, 0xb8, 0x72, 0xdd]

/-- Every run of the token's frame on a non-static `transferFrom` message ends within 35,037 gas
and 100 bytes. -/
theorem tok_transferFrom_fine {msg : Msg} (hcode : msg.code = SlhTokLift.code)
    (hfork : CoveredFork msg.benv.stat.fork) (hst : msg.isStatic = false)
    (hsel : SelIs transferFromSel msg.data) :
    ∀ ex, Exec 0 (initSevm msg) (initDevm msg) ex → Fine msg.gas 35037 100 ex := by
  intro ex exc
  have run := runE_of_exec SlhTokLift.cert_check hcode hfork.rules_stateGas_none exc
  exact tok_transferFrom (a := msg.gas) hfork hcode hst
    (sel_word (sel := transferFromSel) rfl hsel) (amem_init msg) rfl rfl
    (by rw [adj_init]; omega) run

/-- **`transferFrom`'s budget.** Every non-static `transferFrom` message to the token's code, from
any state, leaves at least its gas less 35,037: the allowance written down (at most 2,900, as it
never sets a zero slot) or left at the maximum, and both balances charged as in `transfer`. -/
theorem tok_tfGas (K : List (Adr × ByteArray)) :
    CalleeGasK K tokenAdr SlhTokLift.code false (SelIs transferFromSel) (fun _ => 35037) :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (tok_transferFrom_fine hct.code hct.fork hct.static hct.data)).1

/-- **`transferFrom`'s return data**: at most 100 bytes. -/
theorem tok_tfOut (K : List (Adr × ByteArray)) :
    CalleeOutK K tokenAdr SlhTokLift.code false (SelIs transferFromSel) 100 :=
  fun _ _ _ hct hfill hpm => (processMessage_fine hct.codeAddress (tok_np hct.fork) hct.value
    hct.fork.rules_stateGas_none hfill hpm
    (tok_transferFrom_fine hct.code hct.fork hct.static hct.data)).2

end Blanc.Lift.BrainChain.SlhCallee
