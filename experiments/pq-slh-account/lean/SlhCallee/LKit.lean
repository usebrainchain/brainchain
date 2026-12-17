import Blanc.Lift.BrainChain.SlhCallee.Ledger
import Blanc.Lift.BrainChain.SlhCallee.More

/-!
# A walk that writes storage against a potential

`Ledger.lean` prices each write of a block against a potential `Φ` of the state.  A walk carries
the potential as a ghost number `p`: its running charge reads `a + p ≤ adj d + K` and its invariant
holds `Φ d ≤ p`.  A step that leaves storage alone keeps both; a write moves to the potential `Φ'`
it leaves and charges what the ledger lemma allows; a block opens by a deposit and closes free.

Warm keys are tracked by `Acc`, which no step of the frame undoes.
-/

namespace Blanc.Lift.BrainChain.SlhCallee

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhGas Blanc.Lift.BrainChain.SlhAcct

/-- Slot `k` of the running contract is warm. -/
abbrev Acc (sevm : Sevm) (k : B256) (d : Devm) : Prop :=
  (sevm.currentTarget, k) ∈ d.accessedStorageKeys

section Acc

variable {sevm : Sevm}

theorem mem_sloadKeys {t : Adr} {ks : KeySet} {k : B256} {x : Adr × B256} (h : x ∈ ks) :
    x ∈ sloadAccessedStorageKeys t ks k := by
  unfold sloadAccessedStorageKeys
  split
  · exact h
  · exact Std.HashSet.mem_insert.2 (Or.inr h)

theorem self_sloadKeys {t : Adr} {ks : KeySet} {k : B256} :
    (t, k) ∈ sloadAccessedStorageKeys t ks k := by
  unfold sloadAccessedStorageKeys
  split
  · assumption
  · exact Std.HashSet.mem_insert_self

theorem invC_acc (k : B256) : InvC (Acc sevm k) := fun a b h ha => by
  unfold Acc; rw [← h.1.2.2.1]; exact ha

theorem acc_sload {b : Devm} {k : B256} (j : B256) (h : Acc sevm k b) :
    Acc sevm k (afterSload sevm b j) := by
  unfold Acc; rw [afterSload_accessedStorageKeys]; exact mem_sloadKeys h

theorem acc_sload_self (b : Devm) (j : B256) : Acc sevm j (afterSload sevm b j) := by
  unfold Acc; rw [afterSload_accessedStorageKeys]; exact self_sloadKeys

theorem acc_sstore {b : Devm} {k : B256} (j v : B256) (h : Acc sevm k b) :
    Acc sevm k (afterSstore sevm b j v) := by
  unfold Acc; rw [afterSstore_accessedStorageKeys]; exact mem_sloadKeys h

theorem acc_sstore_self (b : Devm) (j v : B256) : Acc sevm j (afterSstore sevm b j v) := by
  unfold Acc; rw [afterSstore_accessedStorageKeys]; exact self_sloadKeys

theorem acc_log {b : Devm} {k : B256} (g : Log) (h : Acc sevm k b) : Acc sevm k (b.addLog g) := h

/-- The guard's first write at a warm key 0 costs at most 20,000 with the potential it leaves. -/
theorem psi_first {d : Devm} (v : B256) (hw : Acc sevm 0 d) :
    sstoreCost sevm d 0 v + Psi sevm (afterSstore sevm d 0 v) ≤ 20000 := by
  rw [sstoreCost_warm_eq hw]
  have hle := sstoreValueCost_le (d.getOrigStorVal sevm sevm.currentTarget 0)
    (d.getStorVal sevm.currentTarget 0) v
  have hcl' : Clean sevm 0 (afterSstore sevm d 0 v) ↔
      v = d.getOrigStorVal sevm sevm.currentTarget 0 := by
    unfold Clean; rw [sstore_self, sstore_orig]
  unfold Psi
  by_cases hv : v = d.getOrigStorVal sevm sevm.currentTarget 0
  · rw [ite_eq_left (hcl'.mpr hv)]
    have : ¬ (d.getOrigStorVal sevm sevm.currentTarget 0 = d.getStorVal sevm.currentTarget 0 ∧
        d.getStorVal sevm.currentTarget 0 ≠ v) := fun h => h.2 (h.1.symm.trans hv.symm)
    rw [sstoreValueCost_cheap this]
  · rw [ite_eq_right (fun h => hv (hcl'.mp h))]
    split_ifs at hle <;> omega

/-- A write at a warm key between blocks costs at most 20,000 against the guard's potential. -/
theorem psi_write_warm {d : Devm} (j v : B256) (hw : Acc sevm j d) :
    sstoreCost sevm d j v + Psi sevm (afterSstore sevm d j v) ≤ 20000 + Psi sevm d := by
  by_cases hj : j = 0
  · subst hj
    have := psi_first (sevm := sevm) v hw
    omega
  · have hpsi : Psi sevm (afterSstore sevm d j v) = Psi sevm d := by
      have hcl : Clean sevm 0 (afterSstore sevm d j v) ↔ Clean sevm 0 d := by
        unfold Clean; rw [sstore_ne d v hj, sstore_orig]
      unfold Psi
      exact if_congr hcl rfl rfl
    rw [hpsi, sstoreCost_warm_eq hw]
    have hle := sstoreValueCost_le (d.getOrigStorVal sevm sevm.currentTarget j)
      (d.getStorVal sevm.currentTarget j) v
    split_ifs at hle <;> omega

theorem psi_sameC {a b : Devm} (h : SameC a b) : Psi sevm a = Psi sevm b :=
  (sameStor_of_sameC h).psi

theorem pot_sameC {a b : Devm} (k M : B256) (h : SameC a b) : Pot sevm k M a = Pot sevm k M b :=
  (sameStor_of_sameC h).pot k M

theorem psi_sload (b : Devm) (j : B256) : Psi sevm (afterSload sevm b j) = Psi sevm b :=
  (sameStor_sload b j).psi.symm

theorem pot_sload (b : Devm) (k M j : B256) :
    Pot sevm k M (afterSload sevm b j) = Pot sevm k M b :=
  ((sameStor_sload b j).pot k M).symm

theorem psi_log (b : Devm) (g : Log) : Psi sevm (b.addLog g) = Psi sevm b :=
  (sameStor_log b g).psi.symm

theorem invC_le {Φ : Devm → Nat} (hΦ : ∀ x y, SameC x y → Φ x = Φ y) (p : Nat) :
    InvC fun d => Φ d ≤ p := fun x y h hx => by
  show Φ y ≤ p
  rw [← hΦ x y h]; exact hx

theorem invC_warm' (k v : B256) : InvC (Warm sevm k v) := invC_of (inv_warm sevm k v)

theorem warm_sload {b : Devm} {k v : B256} (j : B256) (h : Warm sevm k v b) :
    Warm sevm k v (afterSload sevm b j) :=
  ⟨acc_sload j h.1, (afterSload_getStorVal sevm b j _ k).trans h.2⟩

variable {Kc : List (Adr × ByteArray)}

/-- The codes `Kc` sit at their addresses and the keys `ks` are warm. -/
def AccS (sevm : Sevm) (Kc : List (Adr × ByteArray)) (ks : List B256) (d : Devm) : Prop :=
  CodesAt Kc d.state ∧ ∀ k ∈ ks, Acc sevm k d

/-- The slots `vs` hold their values. -/
def ValS (sevm : Sevm) (vs : List (B256 × B256)) (d : Devm) : Prop :=
  ∀ kv ∈ vs, d.getStorVal sevm.currentTarget kv.1 = kv.2

theorem invC_accS (ks : List B256) : InvC (AccS sevm Kc ks) := fun a b h ha =>
  ⟨h.1.1 ▸ ha.1, fun k hk => invC_acc k a b h (ha.2 k hk)⟩

theorem invC_valS (vs : List (B256 × B256)) : InvC (ValS sevm vs) := fun a b h ha kv hk => by
  rw [← ha kv hk]
  unfold Devm.getStorVal Devm.getAcct
  rw [h.1.1]

theorem accS_sload {b : Devm} {ks : List B256} (j : B256) (h : AccS sevm Kc ks b) :
    AccS sevm Kc ks (afterSload sevm b j) :=
  ⟨codes_sload Kc b j h.1, fun k hk => acc_sload j (h.2 k hk)⟩

theorem accS_sstore {b : Devm} {ks : List B256} (j v : B256) (h : AccS sevm Kc ks b) :
    AccS sevm Kc ks (afterSstore sevm b j v) :=
  ⟨codes_sstore Kc b j v h.1, fun k hk => acc_sstore j v (h.2 k hk)⟩

theorem valS_sload {b : Devm} {vs : List (B256 × B256)} (j : B256) (h : ValS sevm vs b) :
    ValS sevm vs (afterSload sevm b j) := fun kv hk =>
  (afterSload_getStorVal sevm b j _ kv.1).trans (h kv hk)

theorem valS_nil (d : Devm) : ValS sevm [] d := fun _ h => nomatch h

theorem accS_get {d : Devm} {ks : List B256} {k : B256} (h : AccS sevm Kc ks d) (hk : k ∈ ks) :
    Acc sevm k d := h.2 k hk

theorem valS_get {d : Devm} {vs : List (B256 × B256)} {k v : B256} (h : ValS sevm vs d)
    (hk : (k, v) ∈ vs) : d.getStorVal sevm.currentTarget k = v := h _ hk

/-- The walk's invariant from its parts: warm keys, slot values and the potential under `p`. -/
theorem inv_pack_of {d : Devm} {ks : List B256} {vs : List (B256 × B256)} {Φ : Devm → Nat}
    {p : Nat} (_ : (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Φ d ≤ p)
    (hΦ : ∀ x y, SameC x y → Φ x = Φ y) (hΦl : ∀ b k, Φ (afterSload sevm b k) = Φ b) :
    InvC (fun d => (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Φ d ≤ p) ∧
      (∀ b k, (AccS sevm Kc ks b ∧ ValS sevm vs b) ∧ Φ b ≤ p →
        (AccS sevm Kc ks (afterSload sevm b k) ∧ ValS sevm vs (afterSload sevm b k)) ∧
          Φ (afterSload sevm b k) ≤ p) :=
  ⟨invC_and (invC_and (invC_accS ks) (invC_valS vs)) (invC_le hΦ p),
    fun b k h => ⟨⟨accS_sload k h.1.1, valS_sload k h.1.2⟩, (hΦl b k).symm ▸ h.2⟩⟩

/-- A loaded slot joins the warm keys and the known values. -/
theorem inv_addk {d : Devm} {ks : List B256} {vs : List (B256 × B256)} {Φ : Devm → Nat}
    {p : Nat} {k v : B256} (hI : (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Φ d ≤ p)
    (hw : Warm sevm k v d) :
    (AccS sevm Kc (k :: ks) d ∧ ValS sevm ((k, v) :: vs) d) ∧ Φ d ≤ p := by
  refine ⟨⟨⟨hI.1.1.1, fun j hj => ?_⟩, fun kv hkv => ?_⟩, hI.2⟩
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact hw.1
    · exact hI.1.1.2 j hj
  · rcases List.mem_cons.mp hkv with rfl | hkv
    · exact hw.2
    · exact hI.1.2 kv hkv

/-- The known values dropped, before a write. -/
theorem inv_dropv {d : Devm} {ks : List B256} {vs : List (B256 × B256)} {Φ : Devm → Nat}
    {p : Nat} (hI : (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Φ d ≤ p) :
    (AccS sevm Kc ks d ∧ ValS sevm [] d) ∧ Φ d ≤ p := ⟨⟨hI.1.1, valS_nil d⟩, hI.2⟩

theorem accS_valS_sstore {b : Devm} {ks : List B256} (j v : B256)
    (h : AccS sevm Kc ks b ∧ ValS sevm [] b) :
    AccS sevm Kc ks (afterSstore sevm b j v) ∧ ValS sevm [] (afterSstore sevm b j v) :=
  ⟨accS_sstore j v h.1, valS_nil _⟩

theorem accS_valS_sload {b : Devm} {ks : List B256} (j : B256)
    (h : AccS sevm Kc ks b ∧ ValS sevm [] b) :
    AccS sevm Kc ks (afterSload sevm b j) ∧ ValS sevm [] (afterSload sevm b j) :=
  ⟨accS_sload j h.1, valS_nil _⟩

theorem invC_accS_valS (ks : List B256) : InvC fun d => AccS sevm Kc ks d ∧ ValS sevm [] d :=
  invC_and (invC_accS ks) (invC_valS [])

/-- A block opens: the potential moves from the guard's to the block's at a deposit of 19,900. -/
theorem inv_open {d : Devm} {ks : List B256} {vs : List (B256 × B256)} {p : Nat} (k : B256)
    (hI : (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Psi sevm d ≤ p) :
    (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Pot sevm k 0 d ≤ p + 19900 :=
  ⟨hI.1, (pot_start d k).trans (by omega)⟩

/-- A block closes for free. -/
theorem inv_close {d : Devm} {ks : List B256} {vs : List (B256 × B256)} {p : Nat} {k M : B256}
    (hI : (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Pot sevm k M d ≤ p) :
    (AccS sevm Kc ks d ∧ ValS sevm vs d) ∧ Psi sevm d ≤ p :=
  ⟨hI.1, (pot_end d k M).trans hI.2⟩

theorem acc_dep {a p x K c : Nat} (hg : a + p ≤ x + K) : a + (p + c) ≤ x + (c + K) := by omega

end Acc

/-! ## Steps -/

section Steps

variable {fs : List SFunc} {sevm : Sevm} {d : Devm} {S : List B256} {f : SFunc} {o : OutE}
  {img : Bytes} {W : Nat} {I J : Devm → Prop}

/-- `SLOAD` of a warm key: 100. -/
theorem es_sloadW {k : B256} (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img)
    (ho : d.output = []) (hfork : CoveredFork sevm.benvStat.fork)
    (hIl : ∀ b k, I b → I (afterSload sevm b k)) (hw : Acc sevm k d)
    (run : RunE fs sevm d (.next (.reg .sload) f) o) (hs : d.stack = k :: S) (hS : S.length < 1024) :
    Stopped W 100 (adj d) o ∨ ∃ d', d'.stack = d.getStorVal sevm.currentTarget k :: S ∧
      adj d = adj d' + 100 ∧ I d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  have he : sloadCost sevm d k = 100 := by
    unfold sloadCost; simp only [hw, ↓reduceIte, gasWarmAccess]
  rcases es_gen (c := sloadCost sevm d k)
      (P := fun d' => ∃ G', d' = St (afterSload sevm d k) (d.getStorVal sevm.currentTarget k :: S)
        d.memory G' ∧ adj d = adj d' + 100) ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_sload_warm (G := G) hfork.rules_stateGas_none
            hfork.rules_access hs hw rfl (by rw [hG, he]; rfl) hS⟩)
      (fun h => by
        rw [St.self hs rfl] at h
        have hc := cost_sload_St hfork h
        rw [← St.self hs rfl, he] at hc
        obtain ⟨G', hd⟩ := ri_sload hfork.shanghaiOnwards h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he'⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he'⟩
  · exact .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) (hIl _ _ hI), hm,
      (afterSload_output _ _).trans ho, run'⟩

/-- `es_sloadW` naming the read slot warm with its value. -/
theorem es_sloadWV {k : B256} (hIs : InvC I) (hI : I d) (hm : AMem W d.memory img)
    (ho : d.output = []) (hfork : CoveredFork sevm.benvStat.fork)
    (hIl : ∀ b k, I b → I (afterSload sevm b k)) (hw : Acc sevm k d)
    (run : RunE fs sevm d (.next (.reg .sload) f) o) (hs : d.stack = k :: S) (hS : S.length < 1024) :
    Stopped W 100 (adj d) o ∨ ∃ d', d'.stack = d.getStorVal sevm.currentTarget k :: S ∧
      adj d = adj d' + 100 ∧ I d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧
      Warm sevm k (d.getStorVal sevm.currentTarget k) d' ∧ RunE fs sevm d' f o := by
  have he : sloadCost sevm d k = 100 := by
    unfold sloadCost; simp only [hw, ↓reduceIte, gasWarmAccess]
  rcases es_gen (c := sloadCost sevm d k)
      (P := fun d' => ∃ G', d' = St (afterSload sevm d k) (d.getStorVal sevm.currentTarget k :: S)
        d.memory G' ∧ adj d = adj d' + 100) ho run (fun _ h => h)
      (fun G hG => ⟨_, Ninst.runCompiled_sload_warm (G := G) hfork.rules_stateGas_none
            hfork.rules_access hs hw rfl (by rw [hG, he]; rfl) hS⟩)
      (fun h => by
        rw [St.self hs rfl] at h
        have hc := cost_sload_St hfork h
        rw [← St.self hs rfl, he] at hc
        obtain ⟨G', hd⟩ := ri_sload hfork.shanghaiOnwards h
        exact ⟨G', hd, hc⟩) with ⟨hlt, e, he'⟩ | ⟨d', ⟨G', rfl, hc⟩, run'⟩
  · have hp := phi_le_W hm
    exact .inl ⟨by unfold adj; omega, e, he'⟩
  · exact .inr ⟨_, rfl, hc, hIs _ _ (sameC_St _ _ _ _) (hIl _ _ hI), hm,
      (afterSload_output _ _).trans ho, (inv_warm sevm k _) _ _ (same_St _ _ _ _)
        (warm_afterSload d k), run'⟩

/-- `SSTORE` against a potential: from `Φ d ≤ p` and the running charge `a + p ≤ adj d + K`, a
write the ledger prices at `c0` (with the potential `Φ'` it leaves) leaves `a + Φ' d' ≤ adj d' +
(c0 + K)`; the stop case charges `c0 + p + 2301`. -/
theorem es_sstoreP {k v : B256} {a p K c0 : Nat} {Φ Φ' : Devm → Nat} (hJs : InvC J) (hJ : J d)
    (hm : AMem W d.memory img) (ho : d.output = []) (hfork : CoveredFork sevm.benvStat.fork)
    (hst : sevm.isStatic = false) (hJt : ∀ b k v, J b → J (afterSstore sevm b k v))
    (run : RunE fs sevm d (.next (.reg .sstore) f) o) (hs : d.stack = k :: v :: S)
    (hp : Φ d ≤ p) (hΦ' : ∀ x y, SameC x y → Φ' x = Φ' y)
    (ham : sstoreCost sevm d k v + Φ' (afterSstore sevm d k v) ≤ c0 + Φ d)
    (hg : a + p ≤ adj d + K) :
    Stopped W (c0 + p + 2301) (adj d) o ∨ ∃ d', d'.stack = S ∧ a + Φ' d' ≤ adj d' + (c0 + K) ∧
      J d' ∧ AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  rcases es_sstoreX (c := c0 + p + 2301) hJs hJ hm ho hfork hst hJt run hs (by omega) (by omega)
    with hx | ⟨d', hs', hc, hJ', hm', ho', hsc, run'⟩
  · exact .inl hx
  · refine .inr ⟨d', hs', ?_, hJ', hm', ho', run'⟩
    rw [← hΦ' _ _ hsc]
    omega

/-- `es_sstoreP` with the invariant split as `J d ∧ Φ d ≤ p`: the step hands back the new ghost
`p'`, the invariant `J d' ∧ Φ' d' ≤ p'` and what the walk needs of it. -/
theorem es_sstoreQ {k v : B256} {a p K c0 : Nat} {Φ Φ' : Devm → Nat} (hJs : InvC J)
    (hJt : ∀ b k v, J b → J (afterSstore sevm b k v)) (hJl : ∀ b k, J b → J (afterSload sevm b k))
    (hΦ' : ∀ x y, SameC x y → Φ' x = Φ' y) (hΦ'l : ∀ b k, Φ' (afterSload sevm b k) = Φ' b)
    (hI : J d ∧ Φ d ≤ p) (hm : AMem W d.memory img) (ho : d.output = [])
    (hfork : CoveredFork sevm.benvStat.fork) (hst : sevm.isStatic = false)
    (run : RunE fs sevm d (.next (.reg .sstore) f) o) (hs : d.stack = k :: v :: S)
    (ham : sstoreCost sevm d k v + Φ' (afterSstore sevm d k v) ≤ c0 + Φ d)
    (hg : a + p ≤ adj d + K) :
    Stopped W (c0 + p + 2301) (adj d) o ∨ ∃ d' p', d'.stack = S ∧ a + p' ≤ adj d' + (c0 + K) ∧
      (J d' ∧ Φ' d' ≤ p') ∧ InvC (fun d => J d ∧ Φ' d ≤ p') ∧
      (∀ b k, J b ∧ Φ' b ≤ p' → J (afterSload sevm b k) ∧ Φ' (afterSload sevm b k) ≤ p') ∧
      AMem W d'.memory img ∧ d'.output = [] ∧ RunE fs sevm d' f o := by
  rcases es_sstoreP hJs hI.1 hm ho hfork hst hJt run hs hI.2 hΦ' ham hg with hx |
    ⟨d', hs', hg', hJ', hm', ho', run'⟩
  · exact .inl hx
  · exact .inr ⟨d', _, hs', hg', ⟨hJ', le_refl _⟩, invC_and hJs (invC_le hΦ' _),
      fun b k h => ⟨hJl b k h.1, (hΦ'l b k).symm ▸ h.2⟩, hm', ho', run'⟩

/-- Closing a stop that charged `c ≤ q + p` against a running charge `a + p ≤ x + K`. -/
theorem goal_stopP {a p x K W c q B n : Nat} {R : Devm → Prop} {o : OutE}
    (hg : a + p ≤ x + K) (h : Stopped W c x o) (hc : c ≤ q + p) (hB : K + q + memW W ≤ B) :
    Goal a B n R o := by
  obtain ⟨hx, e, rfl, he⟩ := h
  intro _
  rw [backOut_error he]
  exact ⟨by omega, Nat.zero_le _⟩

/-- A callee whose budget carries the caller's potential `p`. -/
theorem goal_fineQ {a p K c c' B n x : Nat} {R : Devm → Prop} {o : OutE} (hg : a + p ≤ x + K)
    (h : ∃ ex, o = .done ex ∧ Fine x c n ex) (hc : c ≤ c' + p) (hB : K + c' ≤ B) :
    Goal a B n R o := by
  obtain ⟨ex, rfl, hf⟩ := h
  intro hord
  obtain ⟨h1, h2⟩ := hf hord
  exact ⟨by omega, h2⟩

theorem goal_fineQ' {a p K c B n x : Nat} {R : Devm → Prop} {o : OutE} (hg : a + p ≤ x + K)
    (h : ∃ ex, o = .done ex ∧ Fine x c n ex) (hB : K + c ≤ B + p) : Goal a B n R o := by
  obtain ⟨ex, rfl, hf⟩ := h
  intro hord
  obtain ⟨h1, h2⟩ := hf hord
  exact ⟨by omega, h2⟩

theorem acc_callQ {a p x K y q z c : Nat} (hg : a + p ≤ x + K) (h1 : x = y + 8)
    (h2 : y + q ≤ z + (c + p)) : a + q ≤ z + (c + (8 + K)) := by omega

/-- `goal_fine` under a potential. -/
theorem goal_fineP {a p K c B n x : Nat} {R : Devm → Prop} {o : OutE} (hg : a + p ≤ x + K)
    (h : ∃ ex, o = .done ex ∧ Fine x c n ex) (hB : K + c ≤ B) : Goal a B n R o :=
  goal_fine (a := a) (by omega) h hB

/-- `goal_end` under a potential. -/
theorem goal_endP {a p K c m B n x : Nat} {R : Devm → Prop} {o : OutE} (hg : a + p ≤ x + K)
    (h : ∃ ex, o = .done ex ∧ Fine x c m ex) (hB : K + c ≤ B) (hn : m ≤ n) : Goal a B n R o :=
  goal_end (a := a) (by omega) h hB hn

/-- An internal call whose callee leaves a potential `q`: `adj d₁ + q ≤ adj D + c`. -/
theorem acc_callP {a x y z q c K : Nat} (hg : a ≤ x + K) (h1 : x = y + 8) (h2 : y + q ≤ z + c) :
    a + q ≤ z + (c + (8 + K)) := by omega

end Steps

end Blanc.Lift.BrainChain.SlhCallee
