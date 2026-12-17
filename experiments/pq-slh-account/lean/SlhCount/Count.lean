import Blanc.Lift.Cursor
import Blanc.Lift.InvWalkWorld

/-!
# Counting the child frames a lifted frame spawns

`Exec.frameSpawns` counts the child frames a derivation's own frame spawns: one for every step of
that frame that enters a `CALL`-family child, whether the child runs code or completes at once (a
precompile such as SHA-256 at address 2).  The child's own spawns are not counted.

`RunN` is `SFunc.Run` with a counter: the number of `.exec` instruction steps the run takes in its
own frame, callee functions included.  The bridge `frameSpawns_le_runN` shows that every
successful execution of certified bytes from pc 0 is a counted run of the certificate whose count
is at least the frame's spawns.  A spawn is an `.exec` step, so a bound on every counted run of
the program bounds the calls of every successful execution.

`RunN.le_of_table` bounds the count of runs from certificate entries by a table that a kernel
check (`BoundTable`) accepts: entries with no `.exec` step in reach get 0, and an entry's bound
is the worst path through its tree, adding the bounds of the entries it calls or jumps to.

Nothing here mentions a contract.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift

/-- The child frames a derivation's own frame spawns: one per spawning step, whether the child
ran code (`runOk`, `runErr`) or completed at once (`doneOk`, `doneErr`). -/
def _root_.Jaune.Exec.frameSpawns :
    {pc : Nat} → {sevm : Sevm} → {devm : Devm} → {ex : Execution} → Exec pc sevm devm ex → Nat
  | _, _, _, _, .halt _ => 0
  | _, _, _, _, .cont _ next => next.frameSpawns
  | _, _, _, _, .doneErr _ _ _ => 1
  | _, _, _, _, .doneOk _ _ _ next => next.frameSpawns + 1
  | _, _, _, _, .runErr _ _ _ _ => 1
  | _, _, _, _, .runOk _ _ _ _ next => next.frameSpawns + 1

/-- `1` for a `CALL`-family instruction, `0` otherwise. -/
def calls : Ninst → Nat
  | .exec _ => 1
  | _ => 0

/-- `calls` of the instruction a tree starts with, `0` for a non-instruction node. -/
def headCalls : SFunc → Nat
  | .next n _ => calls n
  | _ => 0

/-- `SFunc.Run` with the number of `.exec` steps the run takes, callees included. -/
inductive RunN (fs : List SFunc) (sevm : Sevm) : Devm → SFunc → Outcome → Nat → Prop
  | zero {devm devm' : Devm} {f g : SFunc} {o : Outcome} {c : Nat} (d : B256) :
    Devm.PopBurn [d, 0] devm devm' → RunN fs sevm devm' f o c →
    RunN fs sevm devm (.branch f g) o c
  | succ {devm devm' : Devm} {f g : SFunc} {o : Outcome} {c : Nat} (d w : B256) :
    w ≠ 0 → Devm.PopBurn [d, w] devm devm' → RunN fs sevm devm' g o c →
    RunN fs sevm devm (.branch f g) o c
  | toZero {devm devm' : Devm} {f : SFunc} {k : Nat} {o : Outcome} {c : Nat} (d : B256) :
    Devm.PopBurn [d, 0] devm devm' → RunN fs sevm devm' f o c →
    RunN fs sevm devm (.branchTo f k) o c
  | toSucc {devm devm' : Devm} {f g : SFunc} {k : Nat} {o : Outcome} {c : Nat} (d w : B256) :
    w ≠ 0 → fs[k]? = some g → Devm.PopBurn [d, w] devm devm' → RunN fs sevm devm' g o c →
    RunN fs sevm devm (.branchTo f k) o c
  | last {devm devm' : Devm} {l : Linst} :
    Linst.Run sevm devm l (.ok devm') → RunN fs sevm devm (.last l) (.halted devm') 0
  | next {devm devm' : Devm} {n : Ninst} {f : SFunc} {o : Outcome} {c : Nat} :
    Ninst.Run sevm devm n devm' → RunN fs sevm devm' f o c →
    RunN fs sevm devm (.next n f) o (c + calls n)
  | dest {devm devm' : Devm} {f : SFunc} {o : Outcome} {c : Nat} :
    Devm.Burn devm devm' → RunN fs sevm devm' f o c → RunN fs sevm devm (.dest f) o c
  | jump {devm devm' : Devm} {k : Nat} {f : SFunc} {o : Outcome} {c : Nat} (d : B256) :
    fs[k]? = some f → Devm.PopBurn [d] devm devm' → RunN fs sevm devm' f o c →
    RunN fs sevm devm (.jump k) o c
  | ret {devm devm' : Devm} (d : B256) :
    Devm.PopBurn [d] devm devm' → RunN fs sevm devm .ret (.returned devm') 0
  | callHalt {devm devm' devm'' : Devm} {k : Nat} {f g : SFunc} {c : Nat} (d : B256) :
    fs[k]? = some g → Devm.PopBurn [d] devm devm' → RunN fs sevm devm' g (.halted devm'') c →
    RunN fs sevm devm (.callNext k f) (.halted devm'') c
  | callRet {devm devm' devm'' : Devm} {k : Nat} {f g : SFunc} {o : Outcome} {c₁ c₂ : Nat}
      (d : B256) :
    fs[k]? = some g → Devm.PopBurn [d] devm devm' → RunN fs sevm devm' g (.returned devm'') c₁ →
    RunN fs sevm devm'' f o c₂ → RunN fs sevm devm (.callNext k f) o (c₁ + c₂)
  | pcAt {devm devm' : Devm} {p : Nat} {f : SFunc} {o : Outcome} {c : Nat} :
    Ninst.Run sevm devm (.reg .pc) devm' → Ninst.StepRun p sevm devm (.reg .pc) .none (.ok devm') →
    RunN fs sevm devm' f o c → RunN fs sevm devm (.pcAt p f) o c

variable {fs : List SFunc} {sevm : Sevm}

/-- Forgetting the count. -/
theorem RunN.toRun {d : Devm} {f : SFunc} {o : Outcome} {c : Nat} (run : RunN fs sevm d f o c) :
    SFunc.Run fs sevm d f o := by
  induction run with
  | zero d pop _ ih => exact .zero d pop ih
  | succ d w hw pop _ ih => exact .succ d w hw pop ih
  | toZero d pop _ ih => exact .toZero d pop ih
  | toSucc d w hw hk pop _ ih => exact .toSucc d w hw hk pop ih
  | last h => exact .last h
  | next h _ ih => exact .next h ih
  | dest h _ ih => exact .dest h ih
  | jump d hk pop _ ih => exact .jump d hk pop ih
  | ret d pop => exact .ret d pop
  | callHalt d hk pop _ ih => exact .callHalt d hk pop ih
  | callRet d hk pop _ _ ih₁ ih₂ => exact .callRet d hk pop ih₁ ih₂
  | pcAt h hpc _ ih => exact .pcAt h hpc ih

/-! ## Counted runs over pending continuations -/

/-- Run `f` from `d`; while it returns, run the pending continuations `K` in order; the last
run halts with `post`.  The counts add up to `c`. -/
def RunNK (fs : List SFunc) (sevm : Sevm) : Devm → SFunc → List SFunc → Devm → Nat → Prop
  | d, f, [], post, c => RunN fs sevm d f (.halted post) c
  | d, f, k :: K, post, c => RunN fs sevm d f (.halted post) c ∨
      ∃ d₁ c₁ c₂, RunN fs sevm d f (.returned d₁) c₁ ∧ RunNK fs sevm d₁ k K post c₂ ∧
        c = c₁ + c₂

theorem RunNK.of_halted {d post : Devm} {f : SFunc} {K : List SFunc} {c : Nat}
    (run : RunN fs sevm d f (.halted post) c) : RunNK fs sevm d f K post c := by
  cases K with
  | nil => exact run
  | cons k K => exact .inl run

theorem RunNK.of_head {d d₁ post : Devm} {g g₁ : SFunc} {K : List SFunc} {c a : Nat}
    (h : ∀ {o c}, RunN fs sevm d₁ g₁ o c → RunN fs sevm d g o (c + a))
    (run : RunNK fs sevm d₁ g₁ K post c) : RunNK fs sevm d g K post (c + a) := by
  cases K with
  | nil => exact h run
  | cons k K =>
    rcases run with run | ⟨e, c₁, c₂, r, rest, rfl⟩
    · exact .inl (h run)
    · exact .inr ⟨e, c₁ + a, c₂, h r, rest, by omega⟩

theorem RunNK.callRet {d d₁ d₂ post : Devm} {k : Nat} {f g : SFunc} {K : List SFunc}
    {t : B256} {c₁ c₂ : Nat} (hk : fs[k]? = some g) (pop : Devm.PopBurn [t] d d₁)
    (callee : RunN fs sevm d₁ g (.returned d₂) c₁) (rest : RunNK fs sevm d₂ f K post c₂) :
    RunNK fs sevm d (.callNext k f) K post (c₁ + c₂) := by
  cases K with
  | nil => exact RunN.callRet t hk pop callee rest
  | cons k' K =>
    rcases rest with rest | ⟨e, c₃, c₄, r, rest, rfl⟩
    · exact .inl (RunN.callRet t hk pop callee rest)
    · exact .inr ⟨e, c₁ + c₃, c₄, RunN.callRet t hk pop callee r, rest, by omega⟩

/-- A synthetic step prepends to a counted run, adding the calls of the instruction it took. -/
theorem RunNK.back {d d₁ post : Devm} {g g₁ : SFunc} {K K₁ : List SFunc} {c : Nat}
    (step : ConfStep Ninst.Run fs sevm ⟨d, g, K⟩ ⟨d₁, g₁, K₁⟩)
    (run : RunNK fs sevm d₁ g₁ K₁ post c) : RunNK fs sevm d g K post (c + headCalls g) := by
  generalize ha : (⟨d, g, K⟩ : Conf) = a at step
  generalize hb : (⟨d₁, g₁, K₁⟩ : Conf) = b at step
  cases step with
  | next h => cases ha; cases hb; exact RunNK.of_head (fun r => .next h r) run
  | dest h => cases ha; cases hb; exact RunNK.of_head (a := 0) (fun r => .dest h r) run
  | zero t h => cases ha; cases hb; exact RunNK.of_head (a := 0) (fun r => .zero t h r) run
  | succ t w hw h =>
    cases ha; cases hb; exact RunNK.of_head (a := 0) (fun r => .succ t w hw h r) run
  | toZero t h => cases ha; cases hb; exact RunNK.of_head (a := 0) (fun r => .toZero t h r) run
  | toSucc t w hw hk h =>
    cases ha; cases hb; exact RunNK.of_head (a := 0) (fun r => .toSucc t w hw hk h r) run
  | jump t hk h => cases ha; cases hb; exact RunNK.of_head (a := 0) (fun r => .jump t hk h r) run
  | pcAt h hr => cases ha; cases hb; exact RunNK.of_head (a := 0) (fun r => .pcAt h hr r) run
  | call t hk h =>
    cases ha; cases hb
    simp only [headCalls, Nat.add_zero]
    rcases run with run | ⟨e, c₁, c₂, callee, rest, rfl⟩
    · exact RunNK.of_halted (RunN.callHalt t hk h run)
    · exact RunNK.callRet hk h callee rest
  | ret t h =>
    cases ha; cases hb
    exact .inr ⟨_, 0, c, RunN.ret t h, run, by simp only [headCalls]; omega⟩

/-! ## The bridge from executions -/

theorem Step.ofExecution_ne_halt_ok {p : Nat} {e : Execution} {post : Devm} :
    Step.ofExecution p e ≠ .halt (.ok post) := by
  intro h; cases e <;> simp [Step.ofExecution] at h

theorem Step.ofJump_ne_halt_ok {e : Except (EvmError × Devm) (Nat × Devm)} {post : Devm} :
    Step.ofJump e ≠ .halt (.ok post) := by
  intro h
  cases e with
  | error e => simp [Step.ofJump] at h
  | ok p => obtain ⟨_, _⟩ := p; simp [Step.ofJump] at h

/-- A step that halts successfully is a terminal instruction's. -/
theorem step_halt_ok {pc : Nat} {sevm : Sevm} {devm post : Devm}
    (hs : Evm.step ⟨pc, sevm, devm⟩ = .halt (.ok post)) :
    ∃ l, Linst.At sevm.code pc l ∧ Linst.Run sevm devm l (.ok post) := by
  unfold Evm.step at hs
  split at hs
  · cases hs
  · rename_i n _
    rcases n with r | x | ⟨xs, hxs⟩ | a | a | a <;> simp only [Ninst.step] at hs
    · exact (Step.ofExecution_ne_halt_ok hs).elim
    · unfold XStep.toStep at hs
      split at hs
      · exact (Step.ofExecution_ne_halt_ok hs).elim
      · cases hs
    · split at hs <;> exact (Step.ofExecution_ne_halt_ok hs).elim
    · exact (Step.ofExecution_ne_halt_ok hs).elim
    · exact (Step.ofExecution_ne_halt_ok hs).elim
    · exact (Step.ofExecution_ne_halt_ok hs).elim
  · exact (Step.ofJump_ne_halt_ok hs).elim
  · rename_i l hgi
    exact ⟨l, hgi, by injection hs⟩

/-- **The bridge, from a cursor-placed node.**  A successful derivation from a node at a checked
cursor is a counted run of the cursor's tree through its pending continuations, whose count is
at least the spawns of the node's frame from there on. -/
theorem runNK_of_exec {code : ByteArray} {c : Cert} (hc : Cert.check code c = true) :
    ∀ {pc : Nat} {sevm : Sevm} {devm : Devm} {ex : Execution} (exc : Exec pc sevm devm ex)
      {post : Devm}, ex = .ok post → sevm.benvStat.rules.stateGas = none →
      ∀ {κ : Cursor}, CursorOK code c ⟨pc, sevm, devm, ex, exc⟩ κ →
      ∃ n, exc.frameSpawns ≤ n ∧ RunNK c.prog sevm devm κ.f (κ.K.map Cont.f) post n := by
  intro pc sevm devm ex exc
  induction exc with
  | halt h =>
    intro post hex hsg κ ok
    subst hex
    obtain ⟨l, hat, hrun⟩ := step_halt_ok h
    have hf := ok.tree_of_last hat
    refine ⟨0, le_refl _, ?_⟩
    rw [hf]
    exact RunNK.of_halted (RunN.last hrun)
  | cont hstep next ih =>
    intro post hex hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ := cursor_stepS_noStateGas hc ok (.cont hstep next) hsg
    obtain ⟨n, hle, run⟩ := ih hex hsg ok'
    refine ⟨n + headCalls κ.f, ?_, RunNK.back (cstep.mono Ninst.RunWith.toRun) run⟩
    simp only [Exec.frameSpawns]
    omega
  | doneErr => intro post hex; cases hex
  | doneOk hstep henter hresume next ih =>
    intro post hex hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.doneOk hstep henter hresume next) hsg
    obtain ⟨n, hle, run⟩ := ih hex hsg ok'
    obtain ⟨x, hat, -, -⟩ := Evm.step_spawn_inv hstep
    obtain ⟨g, hg, -⟩ := ok.tree_of_exec hat
    refine ⟨n + headCalls κ.f, ?_, RunNK.back (cstep.mono Ninst.RunWith.toRun) run⟩
    simp only [Exec.frameSpawns, hg, headCalls, calls]
    omega
  | runErr => intro post hex; cases hex
  | runOk hstep henter child hresume next _ ih =>
    intro post hex hsg κ ok
    obtain ⟨κ', -, cstep, ok'⟩ :=
      cursor_stepS_noStateGas hc ok (.runOk hstep henter child hresume next) hsg
    obtain ⟨n, hle, run⟩ := ih hex hsg ok'
    obtain ⟨x, hat, -, -⟩ := Evm.step_spawn_inv hstep
    obtain ⟨g, hg, -⟩ := ok.tree_of_exec hat
    refine ⟨n + headCalls κ.f, ?_, RunNK.back (cstep.mono Ninst.RunWith.toRun) run⟩
    simp only [Exec.frameSpawns, hg, headCalls, calls]
    omega

/-- **The bridge.**  A successful execution of certified bytes from pc 0 is a counted run of the
certificate's entry 0 whose count is at least the number of child frames the execution spawns. -/
theorem frameSpawns_le_runN {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {sevm : Sevm} {pre post : Devm} (hcode : sevm.code = code)
    (hsg : sevm.benvStat.rules.stateGas = none) (exc : Exec 0 sevm pre (.ok post)) :
    ∃ n, exc.frameSpawns ≤ n ∧ RunN c.prog sevm pre (Cursor.start c).f (.halted post) n := by
  have ok := cursor_start hc (F := ⟨0, sevm, pre, .ok post, exc⟩) rfl hcode
  obtain ⟨n, hle, run⟩ := runNK_of_exec hc exc rfl hsg ok
  have hK : (Cursor.start c).K = [] := by
    cases c with
    | nil => rfl
    | cons p c => rfl
  rw [hK] at run
  exact ⟨n, hle, run⟩

/-! ## Static bounds -/

/-- The most `.exec` steps a run of a tree takes, given bounds `B` for the entries it calls or
jumps to; `none` if one of them has no bound. -/
def callBound (B : Nat → Option Nat) : SFunc → Option Nat
  | .branch f g =>
    match callBound B f, callBound B g with
    | some a, some b => some (max a b)
    | _, _ => none
  | .branchTo f k =>
    match callBound B f, B k with
    | some a, some b => some (max a b)
    | _, _ => none
  | .last _ => some 0
  | .next n f => (callBound B f).map (· + calls n)
  | .dest f => callBound B f
  | .jump k => B k
  | .callNext k f =>
    match B k, callBound B f with
    | some a, some b => some (a + b)
    | _, _ => none
  | .ret => some 0
  | .pcAt _ f => callBound B f
  | .undefined => some 0

/-- The bound a table gives entry `k`. -/
def tableBound (T : List (Nat × Nat)) (k : Nat) : Option Nat :=
  (T.find? (·.1 == k)).map (·.2)

/-- Every table entry's tree stays within its bound, given the table's bounds for the entries
it reaches. -/
def BoundTable (fs : List SFunc) (T : List (Nat × Nat)) : Bool :=
  T.all fun p => match fs[p.1]? with
    | some f => match callBound (tableBound T) f with
      | some a => decide (a ≤ p.2)
      | none => false
    | none => false

theorem tableBound_spec {T : List (Nat × Nat)} (h : BoundTable fs T = true) {k b : Nat}
    (hk : tableBound T k = some b) :
    ∃ f a, fs[k]? = some f ∧ callBound (tableBound T) f = some a ∧ a ≤ b := by
  unfold tableBound at hk
  cases hf : T.find? (·.1 == k) with
  | none => rw [hf] at hk; cases hk
  | some p =>
    rw [hf] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    have hall := (List.all_eq_true.mp h) p hmem
    rw [hp] at hall
    revert hall
    cases hg : fs[k]? with
    | none => simp
    | some f =>
      simp only
      cases ha : callBound (tableBound T) f with
      | none => simp
      | some a =>
        intro hall
        simp only [decide_eq_true_eq] at hall
        exact ⟨f, a, rfl, ha, hk ▸ hall⟩

/-- **Static bound.**  A run of a tree with a bound takes at most that many `.exec` steps. -/
theorem RunN.le_callBound {T : List (Nat × Nat)} (h : BoundTable fs T = true) {d : Devm}
    {f : SFunc} {o : Outcome} {n : Nat} (run : RunN fs sevm d f o n) :
    ∀ {b}, callBound (tableBound T) f = some b → n ≤ b := by
  induction run with
  | zero _ _ _ ih =>
    intro b hb
    simp only [callBound] at hb
    split at hb
    · rename_i a a' hf _
      cases hb; exact (ih hf).trans (le_max_left _ _)
    · cases hb
  | succ _ _ _ _ _ ih =>
    intro b hb
    simp only [callBound] at hb
    split at hb
    · rename_i a a' _ hg
      cases hb; exact (ih hg).trans (le_max_right _ _)
    · cases hb
  | toZero _ _ _ ih =>
    intro b hb
    simp only [callBound] at hb
    split at hb
    · rename_i a a' hf _
      cases hb; exact (ih hf).trans (le_max_left _ _)
    · cases hb
  | toSucc _ _ _ hk _ _ ih =>
    intro b hb
    simp only [callBound] at hb
    split at hb
    · rename_i a a' _ hB
      cases hb
      obtain ⟨g', a'', hg', hc, hle⟩ := tableBound_spec h hB
      rw [hk] at hg'
      cases hg'
      exact ((ih hc).trans hle).trans (le_max_right _ _)
    · cases hb
  | last _ => intro b _; exact Nat.zero_le _
  | next _ _ ih =>
    intro b hb
    simp only [callBound] at hb
    cases hf : callBound (tableBound T) _ with
    | none => rw [hf] at hb; cases hb
    | some a =>
      rw [hf] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      exact Nat.add_le_add_right (ih hf) _
  | dest _ _ ih => intro b hb; exact ih hb
  | jump _ hk _ _ ih =>
    intro b hb
    obtain ⟨g', a, hg', hc, hle⟩ := tableBound_spec h hb
    rw [hk] at hg'
    cases hg'
    exact (ih hc).trans hle
  | ret _ _ => intro b _; exact Nat.zero_le _
  | callHalt _ hk _ _ ih =>
    intro b hb
    simp only [callBound] at hb
    split at hb
    · rename_i a a' hB _
      cases hb
      obtain ⟨g', a'', hg', hc, hle⟩ := tableBound_spec h hB
      rw [hk] at hg'
      cases hg'
      exact ((ih hc).trans hle).trans (Nat.le_add_right _ _)
    · cases hb
  | callRet _ hk _ _ _ ih₁ ih₂ =>
    intro b hb
    simp only [callBound] at hb
    split at hb
    · rename_i a a' hB hf
      cases hb
      obtain ⟨g', a'', hg', hc, hle⟩ := tableBound_spec h hB
      rw [hk] at hg'
      cases hg'
      exact Nat.add_le_add ((ih₁ hc).trans hle) (ih₂ hf)
    · cases hb
  | pcAt _ _ _ ih => intro b hb; exact ih hb

/-- A run from a table entry takes at most the entry's bound. -/
theorem RunN.le_table {T : List (Nat × Nat)} (h : BoundTable fs T = true) {k b : Nat} {g : SFunc}
    (hb : tableBound T k = some b) (hg : fs[k]? = some g) {d : Devm} {o : Outcome} {n : Nat}
    (run : RunN fs sevm d g o n) : n ≤ b := by
  obtain ⟨g', a, hg', hc, hle⟩ := tableBound_spec h hb
  rw [hg] at hg'
  cases hg'
  exact (run.le_callBound h hc).trans hle

end Blanc.Lift.BrainChain.SlhCount
