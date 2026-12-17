import Blanc.Lift.BrainChain.SlhGas.Chain

/-!
# SHA-512: the gas and the frame of the single-lane compression

`Sha512Prefix._hash` compresses one 128-byte block per pass of its block loop (0x0e8e): the
message schedule (`schedule`, 0x12f2) and ten passes of the round loop (0x0ede), eight rounds
each.  Every instruction there has a fixed charge, so a block costs the same whatever it holds:
32,344 adjusted gas.  The loops run a fixed number of times, read off their counters.

Every lemma here also carries a frame (`Fr lo img0`): each store lies at or above a bound `lo`
the loop's pointers stay above, so the memory below `lo` is the caller's, unchanged.  `_hash`
takes `lo` to be the free pointer it reads.
-/

namespace Blanc.Lift.BrainChain.SlhGas

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift Blanc.Lift.BrainChain.SlhCount

variable {sevm : Sevm} {lo : Nat} {img0 : Bytes}

set_option maxHeartbeats 2000000

theorem lit80 : (Bytes.toB256 [128]).toNat = 128 := by decide
theorem litb00 : (Bytes.toB256 [11, 0]).toNat = 0xb00 := by decide
theorem litf00 : (Bytes.toB256 [15, 0]).toNat = 0xf00 := by decide
theorem lit4 : (Bytes.toB256 [4]).toNat = 4 := by decide

theorem acc_close {a b c N M T : Nat} (h1 : a = b + N) (h2 : b = c + M) (h3 : M + N = T) :
    a = c + T := by
  omega

set_option maxRecDepth 100000 in
/-- The schedule's second loop at 0x139c: `p` on top, `k` passes of 1,535 to go, then 47 to
return.  Its stores lie at `p` and `2p - base` and above. -/
theorem sched2_gas : ∀ (k : Nat) {d : Devm} {p base bp r : B256} {S : List B256} {o : Outcome},
    p.toNat + 128 * k = base.toNat + 0xf00 → base.toNat + 0x1f00 ≤ memCap → lo ≤ base.toNat →
    base.toNat + 0xb80 ≤ p.toNat →
    d.stack = p :: base :: bp :: r :: S → Ready d → Fr lo img0 d.memory →
    RunX prog sevm d t_139c_c58 o →
    ∃ D, o = .returned D ∧ D.stack = S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + (1535 * k + 47) := by
  intro k
  induction k with
  | zero =>
    intro d p base bp r S o hk hb hlo hpb hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have := lt_of_iszero_lt hw
      rw [toNat_add_small (by rw [litf00]; omega), litf00] at this
      omega
    · fwalk
      fret
      exact ⟨D, rfl, hD, hr, ⟨img, hm, hkp⟩, by omega⟩
  | succ k ih =>
    intro d p base bp r S o hk hb hlo hpb hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [toNat_add_small (by rw [litf00]; omega), litf00] at hlt
      fwalk
      fjump
      have h1 : (p + Bytes.toB256 [128]).toNat = p.toNat + 128 := by
        rw [toNat_add_small] <;> rw [lit80]; omega
      obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
        ih (by omega) hb hlo (by omega) hs hr ⟨img, hm, hkp⟩ run
      exact ⟨D, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      rw [toNat_add_small (by rw [litf00]; omega), litf00] at this
      omega

/-- A call into an entry whose every run returns: the caller continues from the callee's final
state, the call's `JUMP` charging 8. -/
theorem xn_callS {fs : List SFunc} {d : Devm} {S : List B256} {f g : SFunc} {o : Outcome}
    {t : B256} {k : Nat} {P : Devm → Devm → Prop} (hk : fs[k]? = some g)
    (run : RunX fs sevm d (.callNext k f) o) (hs : d.stack = t :: S) (hr : Ready d)
    (spec : ∀ {d₁ : Devm} {o' : Outcome}, d₁.stack = S → Ready d₁ → RunX fs sevm d₁ g o' →
      ∃ D, o' = .returned D ∧ P d₁ D) :
    ∃ d₁ D, adj d = adj d₁ + 8 ∧ P d₁ D ∧ RunX fs sevm D f o := by
  obtain ⟨d₁, hs₁, hc, hr₁, ⟨D, callee, rest⟩ | ⟨D, callee, rfl⟩⟩ := xn_call hk run hs hr
  · obtain ⟨D', hD, hP⟩ := spec hs₁ hr₁ callee
    injection hD with hD
    subst hD
    exact ⟨d₁, D, hc, hP, rest⟩
  · obtain ⟨D', hD, -⟩ := spec hs₁ hr₁ callee
    cases hD

theorem litb80 : (Bytes.toB256 [11, 0] + Bytes.toB256 []).toNat = 0xb00 := by decide

set_option maxRecDepth 100000 in
/-- The schedule's first loop at 0x12f4: `i` on top, `k` passes of 337 to go; then the second
loop's eight passes. -/
theorem sched1_gas : ∀ (k : Nat) {d : Devm} {i base bp r : B256} {S : List B256} {o : Outcome},
    i.toNat + k = 4 → base.toNat + 0x1f00 ≤ memCap → bp.toNat + 128 ≤ memCap → lo ≤ base.toNat →
    d.stack = i :: base :: bp :: r :: S → Ready d → Fr lo img0 d.memory →
    RunX prog sevm d t_12f4_c57 o →
    ∃ D, o = .returned D ∧ D.stack = S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + (337 * k + 12365) := by
  intro k
  induction k with
  | zero =>
    intro d i base bp r S o hk hb hbp hlo hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have := lt_of_iszero_lt hw
      rw [lit4] at this
      omega
    · fwalk
      fbranch
      · have hlt := lt_of_iszero_lt hw
        fwalk
        fjump
        have h1 : (base + Bytes.toB256 [11, 0] + Bytes.toB256 [128]).toNat = base.toNat + 0xb80 := by
          rw [toNat_add_small, toNat_add_small] <;> simp only [litb00, lit80] <;>
            (try rw [toNat_add_small (by rw [litb00]; omega)]) <;> (try simp only [litb00]) <;> omega
        obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ :=
          sched2_gas 7 (by omega) hb hlo (by omega) hs hr ⟨img, hm, hkp⟩ run
        exact ⟨D, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
      · have := ge_of_iszero_lt hw
        rw [toNat_add_small (by rw [litf00]; omega), litf00,
          toNat_add_small (by rw [litb00]; omega), litb00] at this
        omega
  | succ k ih =>
    intro d i base bp r S o hk hb hbp hlo hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [lit4] at hlt
      fwalk
      fjump
      have h1 : (i + Bytes.toB256 [1]).toNat = i.toNat + 1 := by
        rw [toNat_add_small] <;> rw [lit1]; omega
      obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ := ih (by omega) hb hbp hlo hs hr ⟨img, hm, hkp⟩ run
      exact ⟨D, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      rw [lit4] at this
      omega

/-- **The message schedule** (`schedule`, 0x12f2) costs 13,716 adjusted gas and stores only at
or above `base`. -/
theorem sched_gas {d : Devm} {base bp r : B256} {S : List B256} {o : Outcome}
    (hb : base.toNat + 0x1f00 ≤ memCap) (hbp : bp.toNat + 128 ≤ memCap) (hlo : lo ≤ base.toNat)
    (hs : d.stack = base :: bp :: r :: S)
    (hr : Ready d) (hF : Fr lo img0 d.memory) (run : RunX prog sevm d t_12f2_c28 o) :
    ∃ D, o = .returned D ∧ D.stack = S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + 13716 := by
  obtain ⟨img, hm, hkp⟩ := hF
  have hg : adj d = adj d + 0 := rfl
  fwalk
  fbranch
  · fwalk
    fjump
    obtain ⟨D, ho, hD, hrD, hFD, hgD⟩ := sched1_gas 3 (by decide) hb hbp hlo hs hr ⟨img, hm, hkp⟩ run
    exact ⟨D, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
  · exact absurd hw (by decide)

theorem acc_call {a x y z K c : Nat} (hg : a = x + K) (h8 : x = y + 8) (hc : y = z + c) :
    a = z + (c + (8 + K)) := by
  omega

theorem lit1e00 : (Bytes.toB256 [30, 0]).toNat = 0x1e00 := by decide
theorem lit100 : (Bytes.toB256 [1, 0]).toNat = 0x100 := by decide
theorem lit1400 : (Bytes.toB256 [20, 0]).toNat = 0x1400 := by decide

set_option maxRecDepth 100000 in
/-- The round loop at 0x0ede: counter `kw` on top, `k` passes of eight rounds to go, each 1,816;
leaving it adds the state back (292) and goes on to the next block at 0x0e8e.  It only loads. -/
theorem rounds_gas : ∀ (k : Nat) {d : Devm}
    {kw a1 a2 a3 a4 a5 a6 a7 a8 low hi x11 x12 msg : B256} {S : List B256} {o : Outcome}
    {img : Bytes},
    kw.toNat + 256 * k = hi.toNat + 0x1e00 → hi.toNat + 0x1f00 ≤ memCap →
    d.stack = kw :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: low :: hi :: x11 :: x12 ::
      msg :: S → Ready d → MemOk d.memory img → RunX prog sevm d t_0ede_c29 o →
    ∃ d' y1 y2 y3 y4 y5 y6 y7 y8, d'.stack = y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y8 :: low ::
      hi :: x11 :: x12 :: (msg + Bytes.toB256 [128]) :: S ∧ Ready d' ∧ MemOk d'.memory img ∧
      adj d = adj d' + (1816 * k + 292) ∧ RunX prog sevm d' t_0e8e_c30 o := by
  intro k
  induction k with
  | zero =>
    intro d kw a1 a2 a3 a4 a5 a6 a7 a8 low hi x11 x12 msg S o img hk hb hs hr hm run
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have := lt_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00] at this
      omega
    · fwalk
      fjump
      exact ⟨d, _, _, _, _, _, _, _, _, hs, hr, hm, by rw [hg], run⟩
  | succ k ih =>
    intro d kw a1 a2 a3 a4 a5 a6 a7 a8 low hi x11 x12 msg S o img hk hb hs hr hm run
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have hlt := lt_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00] at hlt
      fwalk
      fjump
      have h1 : (kw + Bytes.toB256 [1, 0]).toNat = kw.toNat + 0x100 := by
        rw [toNat_add_small] <;> rw [lit100]; omega
      obtain ⟨d', y1, y2, y3, y4, y5, y6, y7, y8, hs', hr', hm', hg', run'⟩ :=
        ih (by omega) hb hs hr hm run
      exact ⟨d', y1, y2, y3, y4, y5, y6, y7, y8, hs', hr', hm', acc_close hg hg' (by omega), run'⟩
    · have := ge_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00] at this
      omega

set_option maxRecDepth 100000 in
/-- The block loop at 0x0e8e: from `msg` up to `low` in steps of 128, `k` blocks of 32,344 to
go; leaving it packs the digest (166 with the return).  Its stores lie at `hi` and above. -/
theorem blocks_gas : ∀ (k : Nat) {d : Devm}
    {a1 a2 a3 a4 a5 a6 a7 a8 low hi x10 x11 msg r : B256} {S : List B256} {o : Outcome},
    low.toNat ≤ msg.toNat + 128 * k → msg.toNat + 128 * k < low.toNat + 128 →
    low.toNat + 128 ≤ memCap → hi.toNat + 0x1f00 ≤ memCap → lo ≤ hi.toNat →
    d.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: low :: hi :: x10 :: x11 :: msg :: r ::
      S → Ready d → Fr lo img0 d.memory → RunX prog sevm d t_0e8e_c30 o →
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + (32344 * k + 166) := by
  intro k
  induction k with
  | zero =>
    intro d a1 a2 a3 a4 a5 a6 a7 a8 low hi x10 x11 msg r S o hk1 hk2 hl hb hlo hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have := lt_of_iszero_lt hw
      omega
    · fwalk
      fjump
      fwalk
      fret
      exact ⟨D, _, _, rfl, hD, hr, ⟨img, hm, hkp⟩, by rw [hg]⟩
  | succ k ih =>
    intro d a1 a2 a3 a4 a5 a6 a7 a8 low hi x10 x11 msg r S o hk1 hk2 hl hb hlo hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have hlt := lt_of_iszero_lt hw
      fwalk
      have h' := yn_callS rfl run hs hr hm
        (fun hs hr hm run => sched_gas (by omega) (by omega) (by omega) hs hr ⟨_, hm, hkp⟩ run)
      clear run hs hr hm hkp
      obtain ⟨d₁, d, h8, ⟨hs, hr, ⟨img, hm, hkp⟩, hc⟩, run⟩ := h'
      replace hg := acc_call hg h8 hc
      clear h8 hc
      simp only [Nat.reduceAdd] at hg
      fwalk
      fbranch
      · have hkw := lt_of_iszero_lt hw
        fwalk
        fjump
        have h1 : (hi + Bytes.toB256 [20, 0] + Bytes.toB256 [1, 0]).toNat = hi.toNat + 0x1500 := by
          rw [toNat_add_small, toNat_add_small] <;> simp only [lit1400, lit100] <;>
            (try rw [toNat_add_small (by rw [lit1400]; omega)]) <;> (try simp only [lit1400]) <;>
            omega
        obtain ⟨d', y1, y2, y3, y4, y5, y6, y7, y8, hs', hr', hm', hg', run'⟩ :=
          rounds_gas 9 (by omega) (by omega) hs hr hm run
        have hbm : (msg + Bytes.toB256 [128]).toNat = msg.toNat + 128 := by
          rw [toNat_add_small] <;> rw [lit80]; omega
        obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
          ih (by omega) (by omega) hl hb hlo hs' hr' ⟨img, hm', hkp⟩ run'
        exact ⟨D, w1, w2, ho, hD, hrD, hFD, acc_close (acc_close hg hg' rfl) hgD (by omega)⟩
      · have := ge_of_iszero_lt hw
        rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00,
          toNat_add_small (by rw [lit1400]; omega), lit1400] at this
        omega
    · have := ge_of_iszero_lt hw
      omega


/-- The adjusted gas from the state load at 0x0e48 to the return: 335 plus 32,344 a block. -/
def tailGas (k : Nat) : Nat := 335 + 32344 * k

set_option maxRecDepth 100000 in
/-- From 0x0e48, which loads the chaining state and enters the block loop over the `n` padded
bytes at `buf`: `k`, the number of 128-byte blocks, passes of the block loop, then the return. -/
theorem tail_gas (k : Nat) {d : Devm} {n buf len low high mode st msg r : B256} {S : List B256}
    {o : Outcome} (hk1 : n.toNat ≤ 128 * k) (hk2 : 128 * k < n.toNat + 128)
    (hn : buf.toNat + n.toNat + 128 ≤ memCap) (hh : high.toNat + 0x1f00 ≤ memCap)
    (hlo : lo ≤ high.toNat)
    (hs : d.stack = n :: buf :: len :: low :: high :: mode :: st :: msg :: r :: S) (hr : Ready d)
    (hF : Fr lo img0 d.memory) (run : RunX prog sevm d t_0e48_c7 o)
    (hst : st.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + tailGas k := by
  obtain ⟨img, hm, hkp⟩ := hF
  have hg : adj d = adj d + 0 := rfl
  have hbn : (buf + n).toNat = buf.toNat + n.toNat := toNat_add_small (by omega)
  fwalk
  fbranch
  · have hlt := lt_of_iszero_lt hw
    rw [hbn] at hlt
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    fwalk
    have h' := yn_callS rfl run hs hr hm
      (fun hs hr hm run => sched_gas (by omega) (by omega) (by omega) hs hr ⟨_, hm, hkp⟩ run)
    clear run hs hr hm hkp
    obtain ⟨d₁, d, h8, ⟨hs, hr, ⟨img, hm, hkp⟩, hc⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    simp only [Nat.reduceAdd] at hg
    fwalk
    fbranch
    · have hkw := lt_of_iszero_lt hw
      fwalk
      fjump
      have h1 : (high + Bytes.toB256 [20, 0] + Bytes.toB256 [1, 0]).toNat = high.toNat + 0x1500 := by
        rw [toNat_add_small, toNat_add_small] <;> simp only [lit1400, lit100] <;>
          (try rw [toNat_add_small (by rw [lit1400]; omega)]) <;> (try simp only [lit1400]) <;>
          omega
      obtain ⟨d', y1, y2, y3, y4, y5, y6, y7, y8, hs', hr', hm', hg', run'⟩ :=
        rounds_gas 9 (by omega) (by omega) hs hr hm run
      have hbm : (buf + Bytes.toB256 [128]).toNat = buf.toNat + 128 := by
        rw [toNat_add_small] <;> rw [lit80]; omega
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        blocks_gas k (by omega) (by omega) (by omega) hh hlo hs' hr' ⟨img, hm', hkp⟩ run'
      exact ⟨D, w1, w2, ho, hD, hrD, hFD,
        acc_close (acc_close hg hg' rfl) hgD (by simp only [tailGas]; omega)⟩
    · have := ge_of_iszero_lt hw
      rw [toNat_add_small (by rw [lit1e00]; omega), lit1e00,
        toNat_add_small (by rw [lit1400]; omega), lit1400] at this
      omega
  · have hge := ge_of_iszero_lt hw
    rw [hbn] at hge
    have hk0 : k = 0 := by omega
    subst hk0
    fwalk
    fjump
    fwalk
    fret
    exact ⟨D, _, _, rfl, hD, hr, ⟨img, hm, hkp⟩, by rw [hg]; rfl⟩

/-- The adjusted gas of the padding step at 0x0de3: 20 without padding (`mode` 0), else 100. -/
def padGas (mode : B256) : Nat := if mode = 0 then 20 else 100

theorem lit32 : (Bytes.toB256 [32]).toNat = 32 := by decide

theorem mask31_toNat (x : B256) : (x &&& Bytes.toB256 [31]).toNat = x.toNat % 32 := by
  rw [B256.toNat_and, show (Bytes.toB256 [31]).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem add32_toNat {x : B256} (h : x.toNat + 32 < 2 ^ 256) :
    (x + Bytes.toB256 [32]).toNat = x.toNat + 32 ∧ (Bytes.toB256 [32] + x).toNat = x.toNat + 32 := by
  constructor
  · rw [toNat_add_small] <;> rw [lit32]; omega
  · rw [toNat_add_small] <;> rw [lit32] <;> omega

set_option maxRecDepth 100000 in
/-- From 0x0de3, the SHA-512 padding (a `0x80` byte and the bit length, unless `mode` is 0), then
the tail.  The padding writes at `buf + len` and `buf + n - 32`. -/
theorem pad_gas (k : Nat) {d : Devm} {n buf len low high mode st msg r : B256} {S : List B256}
    {o : Outcome} (hk1 : n.toNat ≤ 128 * k) (hk2 : 128 * k < n.toNat + 128)
    (hn : buf.toNat + n.toNat + 128 ≤ memCap) (hh : high.toNat + 0x1f00 ≤ memCap)
    (hlo : lo ≤ high.toNat) (hlb : lo ≤ buf.toNat) (hln : len.toNat ≤ n.toNat)
    (hpad : mode ≠ 0 → 32 ≤ n.toNat)
    (hs : d.stack = n :: buf :: len :: low :: high :: mode :: st :: msg :: r :: S) (hr : Ready d)
    (hF : Fr lo img0 d.memory) (run : RunX prog sevm d t_0de3_c6 o)
    (hst : st.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + (padGas mode + tailGas k) := by
  obtain ⟨img, hm, hkp⟩ := hF
  have hg : adj d = adj d + 0 := rfl
  fwalk
  fbranchTo
  · have hmd := eqCheck_eq_zero hw
    have h32 := hpad hmd
    fwalk_to t_0e48_c7
    obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
      tail_gas k hk1 hk2 hn hh hlo hs hr ⟨img, hm, hkp⟩ run
    exact ⟨D, w1, w2, ho, hD, hrD, hFD,
      acc_close hg hgD (by simp only [padGas, hmd, ↓reduceIte]; omega)⟩
  · have hmd := eqCheck_ne_zero hw
    obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
      tail_gas k hk1 hk2 hn hh hlo hs hr ⟨img, hm, hkp⟩ run
    exact ⟨D, w1, w2, ho, hD, hrD, hFD,
      acc_close hg hgD (by simp only [padGas, hmd, ↓reduceIte]; omega)⟩

/-- The adjusted gas of leaving the copy loop: 54 for a whole number of words, else 111 to clear
the bytes past the end. -/
def copyExitGas (len : Nat) : Nat := if len % 32 = 0 then 54 else 111

set_option maxRecDepth 100000 in
/-- The copy loop at 0x0d69: `j` on top, `c` words of 73 to go up to `len`, each stored at
`buf + j`. -/
theorem copy_gas (kb : Nat) : ∀ (c : Nat) {d : Devm} {j n buf len low high mode st msg r : B256}
    {S : List B256} {o : Outcome}, len.toNat ≤ j.toNat + 32 * c → j.toNat + 32 * c < len.toNat + 32 →
    msg.toNat + len.toNat + 64 ≤ memCap →
    n.toNat ≤ 128 * kb → 128 * kb < n.toNat + 128 →
    buf.toNat + n.toNat + 128 ≤ memCap → high.toNat + 0x1f00 ≤ memCap → lo ≤ high.toNat →
    lo ≤ buf.toNat → len.toNat ≤ n.toNat → (mode ≠ 0 → 32 ≤ n.toNat) → st.toNat + 64 ≤ memCap →
    d.stack = j :: n :: buf :: len :: low :: high :: mode :: st :: msg :: r :: S → Ready d →
    Fr lo img0 d.memory → RunX prog sevm d t_0d69_c27 o →
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + (73 * c + copyExitGas len.toNat + padGas mode + tailGas kb) := by
  intro c
  induction c with
  | zero =>
    intro d j n buf len low high mode st msg r S o hc1 hc2 hl hk1 hk2 hn hh hlo hlb hln hpad hst hs hr
      hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have := lt_of_iszero_lt hw
      omega
    · fwalk
      fbranchTo
      · have hmk := eqCheck_eq_zero hw
        have hmk' : len.toNat % 32 ≠ 0 := by
          intro h0; apply hmk
          exact B256.toNat_inj _ _ ((mask31_toNat len).trans (h0.trans B256.toNat_zero.symm))
        fwalk_to t_0de3_c6
        obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
          pad_gas kb hk1 hk2 hn hh hlo hlb hln hpad hs hr ⟨img, hm, hkp⟩ run
        exact ⟨D, w1, w2, ho, hD, hrD, hFD,
          acc_close hg hgD (by simp only [copyExitGas, hmk', ↓reduceIte]; omega)⟩
      · have hmk := eqCheck_ne_zero hw
        have hmk' : len.toNat % 32 = 0 := by
          rw [← mask31_toNat, hmk, B256.toNat_zero]
        obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
          pad_gas kb hk1 hk2 hn hh hlo hlb hln hpad hs hr ⟨img, hm, hkp⟩ run
        exact ⟨D, w1, w2, ho, hD, hrD, hFD,
          acc_close hg hgD (by simp only [copyExitGas, hmk', ↓reduceIte]; omega)⟩
  | succ c ih =>
    intro d j n buf len low high mode st msg r S o hc1 hc2 hl hk1 hk2 hn hh hlo hlb hln hpad hst hs hr
      hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have hlt := lt_of_iszero_lt hw
      fwalk
      fjump
      obtain ⟨h1, h2⟩ := add32_toNat (x := j) (by omega)
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        ih (by omega) (by omega) hl hk1 hk2 hn hh hlo hlb hln hpad hst hs hr ⟨img, hm, hkp⟩ run
      exact ⟨D, w1, w2, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      omega

set_option maxRecDepth 100000 in
/-- The zeroing loop at 0x0d51: `i` on top, `z` words of 57 to go up to `n`, each stored at
`buf + i`; then 31 into the copy loop with its counter at 0. -/
theorem zero_gas (kb c : Nat) : ∀ (z : Nat) {d : Devm} {i n buf len low high mode st msg r : B256}
    {S : List B256} {o : Outcome}, n.toNat ≤ i.toNat + 32 * z → i.toNat + 32 * z < n.toNat + 32 →
    len.toNat ≤ 32 * c → 32 * c < len.toNat + 32 → msg.toNat + len.toNat + 64 ≤ memCap →
    n.toNat ≤ 128 * kb → 128 * kb < n.toNat + 128 →
    buf.toNat + n.toNat + 128 ≤ memCap → high.toNat + 0x1f00 ≤ memCap → lo ≤ high.toNat →
    lo ≤ buf.toNat → len.toNat ≤ n.toNat → (mode ≠ 0 → 32 ≤ n.toNat) → st.toNat + 64 ≤ memCap →
    d.stack = i :: n :: buf :: len :: low :: high :: mode :: st :: msg :: r :: S → Ready d →
    Fr lo img0 d.memory → RunX prog sevm d t_0d51_c26 o →
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + (57 * z + 31 + (73 * c + copyExitGas len.toNat + padGas mode + tailGas kb)) := by
  intro z
  induction z with
  | zero =>
    intro d i n buf len low high mode st msg r S o hz1 hz2 hc1 hc2 hl hk1 hk2 hn hh hlo hlb hln hpad
      hst hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have := lt_of_iszero_lt hw
      omega
    · fwalk_to t_0d69_c26
      rw [show t_0d69_c26 = t_0d69_c27 from rfl] at run
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        copy_gas kb c (by rw [show (Bytes.toB256 []).toNat = 0 by decide]; omega)
          (by rw [show (Bytes.toB256 []).toNat = 0 by decide]; omega) hl hk1 hk2 hn hh hlo hlb hln
          hpad hst hs hr ⟨img, hm, hkp⟩ run
      exact ⟨D, w1, w2, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
  | succ z ih =>
    intro d i n buf len low high mode st msg r S o hz1 hz2 hc1 hc2 hl hk1 hk2 hn hh hlo hlb hln hpad
      hst hs hr hF run
    obtain ⟨img, hm, hkp⟩ := hF
    have hg : adj d = adj d + 0 := rfl
    fwalk
    fbranch
    · have hlt := lt_of_iszero_lt hw
      fwalk
      fjump
      obtain ⟨h1, h2⟩ := add32_toNat (x := i) (by omega)
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
        ih (by omega) (by omega) hc1 hc2 hl hk1 hk2 hn hh hlo hlb hln hpad hst hs hr ⟨img, hm, hkp⟩ run
      exact ⟨D, w1, w2, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩
    · have := ge_of_iszero_lt hw
      omega

/-- The adjusted gas of `_hash` from 0x0d4f, once the padded length `n` is known: zero the
`⌈n/32⌉` words of the buffer, copy the `⌈len/32⌉` words of the message, pad, then compress the
`⌈n/128⌉` blocks. -/
def fillGas (n len : Nat) (mode : B256) : Nat :=
  3 + 57 * ((n + 31) / 32) + 31 + (73 * ((len + 31) / 32) + copyExitGas len + padGas mode +
    tailGas ((n + 127) / 128))

set_option maxRecDepth 100000 in
/-- From 0x0d4f with the padded length `n`, the buffer `buf`, the message length `len` and the
mode on the stack, `_hash` returns its two words having lowered `adj` by exactly
`fillGas n len mode`, every store at or above `lo`. -/
theorem fill_gas {d : Devm} {n buf len low high mode st msg r : B256} {S : List B256}
    {o : Outcome} (hl : msg.toNat + len.toNat + 64 ≤ memCap) (hn : buf.toNat + n.toNat + 128 ≤ memCap)
    (hh : high.toNat + 0x1f00 ≤ memCap) (hlo : lo ≤ high.toNat) (hlb : lo ≤ buf.toNat)
    (hln : len.toNat ≤ n.toNat) (hpad : mode ≠ 0 → 32 ≤ n.toNat)
    (hs : d.stack = n :: buf :: len :: low :: high :: mode :: st :: msg :: r :: S) (hr : Ready d)
    (hF : Fr lo img0 d.memory) (run : RunX prog sevm d t_0d4f_c5 o)
    (hst : st.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr lo img0 D.memory ∧
      adj d = adj D + fillGas n.toNat len.toNat mode := by
  obtain ⟨img, hm, hkp⟩ := hF
  have hg : adj d = adj d + 0 := rfl
  fwalk_to t_0d51_c5
  rw [show t_0d51_c5 = t_0d51_c26 from rfl] at run
  have h0 : (Bytes.toB256 []).toNat = 0 := by decide
  obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
    zero_gas ((n.toNat + 127) / 128) ((len.toNat + 31) / 32) ((n.toNat + 31) / 32)
      (by rw [h0]; omega) (by rw [h0]; omega) (by omega) (by omega) hl (by omega) (by omega) hn hh
      hlo hlb hln hpad hst hs hr ⟨img, hm, hkp⟩ run
  exact ⟨D, w1, w2, ho, hD, hrD, hFD, acc_close hg hgD (by simp only [fillGas]; omega)⟩

theorem mask80_toNat (x : B256) : (x &&& Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 128]).toNat = x.toNat / 128 * 128 := by
  rw [B256.toNat_and, show (Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 128]).toNat = 2 ^ 256 - 128 by decide]
  have ha := B256.toNat_lt x
  generalize x.toNat = a at ha ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show a / 128 * 128 = (a >>> 7) <<< 7 by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,
    show 2 ^ 256 - 128 = (2 ^ 249 - 1) <<< 7 by rw [Nat.shiftLeft_eq]; norm_num,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h7 : 7 ≤ i
  · by_cases h256 : i < 256
    · simp [h7, show i - 7 < 249 by omega, show 7 + (i - 7) = i by omega]
    · have : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h7, this, show ¬ i - 7 < 249 by omega, show 7 + (i - 7) = i by omega]
  · simp [h7]

theorem lit90 : (Bytes.toB256 [144]).toNat = 144 := by decide

theorem lit1f00 : (Bytes.toB256 [31, 0]).toNat = 0x1f00 := by decide

/-- The adjusted gas of `_hash` for a message of `len` bytes: 1,252 to lay the round constants and
read the length, then the fill and compression of `fillGas`.  Without padding (`mode` 0) the
padded length is `len`; with padding it is `len + 144` rounded down to a multiple of 128, which
costs 17 more to compute. -/
def hashGas (len : Nat) (mode : B256) : Nat :=
  if mode = 0 then 1252 + fillGas len len mode
  else 1269 + fillGas ((len + 144) / 128 * 128) len mode

set_option maxRecDepth 100000 in
/-- **`_hash` from its entry, with its frame.**  With the free pointer `fp` at 0x40 and the
message's length word `len` at `msg` below it, `_hash` returns its two words having lowered `adj`
by exactly `hashGas len mode`, and every byte below `fp` is as it was. -/
theorem hash_frame {d : Devm} {mode st msg r len fp : B256} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = mode :: st :: msg :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (hL : ImgWord img msg.toNat len)
    (hfp : fp.toNat + len.toNat + 0x2100 ≤ memCap) (hmf : msg.toNat + 32 ≤ fp.toNat)
    (hlen : len.toNat ≤ 16384)
    (run : RunX prog sevm d t_086b_c66 o) (hst : st.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr fp.toNat img D.memory ∧
      adj d = adj D + hashGas len.toNat mode := by
  have hg : adj d = adj d + 0 := rfl
  have hkp : Keep 0 fp.toNat img img := Keep.refl _ _ _
  have hlo : fp.toNat ≤ fp.toNat := Nat.le_refl _
  fstep; fstep; fstep; fstep; fstep
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  fwalk
  rw [ImgWord.read (hkp.imgWord hL (Nat.zero_le _) hmf)] at hs
  have hbuf : (fp + Bytes.toB256 [31, 0]).toNat = fp.toNat + 0x1f00 := by
    rw [toNat_add_small (by rw [lit1f00]; omega), lit1f00]
  have hl90 : (len + Bytes.toB256 [144]).toNat = len.toNat + 144 := by
    rw [toNat_add_small (by rw [lit90]; omega), lit90]
  fbranchTo
  · have hm0 := eqCheck_eq_zero hw
    fwalk_to t_0d4f_c5
    obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ := fill_gas (by omega)
      (by rw [hbuf, mask80_toNat, hl90]; omega) (by omega) hlo (by rw [hbuf]; omega)
      (by rw [mask80_toNat, hl90]; omega) (fun _ => by rw [mask80_toNat, hl90]; omega) hs hr
      ⟨_, hm, hkp⟩ run
    rw [mask80_toNat, hl90] at hgD
    exact ⟨D, w1, w2, ho, hD, hrD, hFD,
      acc_close hg hgD (by simp only [hashGas, hm0, ↓reduceIte]; omega)⟩
  · have hm0 := eqCheck_ne_zero hw
    obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ := fill_gas (by omega)
      (by rw [hbuf]; omega) (by omega) hlo (by rw [hbuf]; omega) (Nat.le_refl _) (fun h => absurd hm0 h)
      hs hr ⟨_, hm, hkp⟩ run
    exact ⟨D, w1, w2, ho, hD, hrD, hFD,
      acc_close hg hgD (by simp only [hashGas, hm0, ↓reduceIte]; omega)⟩

/-- **`_hash` from its entry.**  With the free pointer `fp` at 0x40 and the message's length word
`len` at `msg` below it, `_hash` returns its two words having lowered `adj` by exactly
`hashGas len mode`, and leaves every word below `fp` as it was. -/
theorem hash_gas {d : Devm} {mode st msg r len fp : B256} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = mode :: st :: msg :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (hL : ImgWord img msg.toNat len)
    (hfp : fp.toNat + len.toNat + 0x2100 ≤ memCap) (hmf : msg.toNat + 32 ≤ fp.toNat)
    (hlen : len.toNat ≤ 16384)
    (run : RunX prog sevm d t_086b_c66 o) (hst : st.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧
      adj d = adj D + hashGas len.toNat mode ∧
      ∃ img', MemOk D.memory img' ∧
        ∀ a, a + 32 ≤ fp.toNat → img'.sliceD a 32 0 = img.sliceD a 32 0 := by
  obtain ⟨D, w1, w2, ho, hD, hrD, ⟨img', hm', hk'⟩, hgD⟩ :=
    hash_frame hs hr hm hfpw hL hfp hmf hlen run
  exact ⟨D, w1, w2, ho, hD, hrD, hgD, img', hm', hk'.words⟩

/-- `hashGas` at the padded lengths the verifier hashes: 70, 143, 116, 430 and 1,246 bytes. -/
theorem hashGas_padded {mode : B256} (h : mode ≠ 0) :
    hashGas 70 mode = 34640 ∧ hashGas 116 mode = 67285 ∧ hashGas 143 mode = 67358 ∧
      hashGas 430 mode = 133159 ∧ hashGas 1246 mode = 330416 := by
  simp only [hashGas, fillGas, copyExitGas, padGas, tailGas, h, ↓reduceIte]
  decide

/-- `hashGas` of 128 bytes without padding. -/
theorem hashGas_128 : hashGas 128 0 = 34559 := by
  simp only [hashGas, fillGas, copyExitGas, padGas, tailGas, ↓reduceIte]

/-- `ISZERO (GT x y)` is not zero: `x ≤ y`. -/
theorem le_of_iszero_gt {x y : B256} (h : B256.eqCheck (B256.gtCheck x y) 0 ≠ 0) :
    x.toNat ≤ y.toNat := by
  have h1 := eqCheck_ne_zero h
  unfold B256.gtCheck at h1
  split at h1
  · exact absurd h1 (by decide)
  · exact Nat.not_lt.mp fun hlt => ‹¬ y < x› (B256.lt_iff_toNat_lt_toNat.mpr hlt)

set_option maxRecDepth 100000 in
/-- **`finish` from its entry** (0x2204): it refuses a message over 8,192 bytes, then hashes it with
padding (`mode` 1); a successful run costs exactly 90 plus `hashGas len 1` and leaves every byte
below `fp` as it was. -/
theorem finish_gas {d : Devm} {msg st r len fp : B256} {img : Bytes} {S : List B256}
    {o : Outcome} (hs : d.stack = msg :: st :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (hL : ImgWord img msg.toNat len)
    (hfp : fp.toNat + len.toNat + 0x2100 ≤ memCap) (hmf : msg.toNat + 32 ≤ fp.toNat)
    (run : RunX prog sevm d t_2204_c39 o) (hst : st.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w1 w2, o = .returned D ∧ D.stack = w1 :: w2 :: S ∧ Ready D ∧ Fr fp.toNat img D.memory ∧
      adj d = adj D + (90 + hashGas len.toNat (Bytes.toB256 [1])) := by
  have hg : adj d = adj d + 0 := rfl
  repeat ystep0
  rw [ImgWord.read hL] at hs
  have h' := yn_branch run hs hr hm
  clear run hs hr hm
  rcases h' with ⟨hw, d, hs, hc, hr, hm, run⟩ | ⟨hw, d, hs, hc, hr, hm, run⟩ <;> xfin
  · clear hm
    xdead
  · have hle := le_of_iszero_gt hw
    rw [show (Bytes.toB256 [32, 0]).toNat = 0x2000 by decide] at hle
    repeat ystep0
    have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
        Fr fp.toNat img D.memory ∧ adj d₁ = adj D + hashGas len.toNat (Bytes.toB256 [1]))
      rfl run hs hr hm
      (fun hs hr hm run => by
        obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ :=
          hash_frame hs hr hm hfpw hL hfp hmf (by omega) run
        exact ⟨D, ho, w1, w2, hD, hrD, hFD, hgD⟩)
    clear run hs hr hm
    obtain ⟨d₁, d, h8, ⟨w1, w2, hs, hr, ⟨img', hm, hkp⟩, hc⟩, run⟩ := h'
    replace hg := acc_call hg h8 hc
    clear h8 hc
    simp only [Nat.reduceAdd] at hg
    repeat ystep0
    fret
    exact ⟨D, _, _, rfl, hD, hr, ⟨img', hm, hkp⟩, by omega⟩

theorem addr_ge {a : Nat} {h c : B256} (ha : a ≤ h.toNat) (hh : h.toNat < 2 ^ 64)
    (hc : c.toNat < 2 ^ 64) (hc32 : 32 ≤ c.toNat) : a + 32 ≤ (h + c).toNat := by
  rw [toNat_add_small (by omega)]
  omega

set_option hygiene false in
/-- A store of `_h` at `fp + c` with `32 ≤ c`: above the length word `hL` at `fp`, the free
pointer word `hF` and the frame pieces `k1` (below 0x40) and `k2` (from 0x60 to `fp`). -/
macro "hstore" : tactic => `(tactic| (
  have h' := hs_mstore run hs hr hm hF hL k1 k2
    (addr_ge (by omega) (by omega) (by decide) (by decide))
    (addr_ge (by omega) (by omega) (by decide) (by decide)) (by addr_tac) (by addr_tac)
  clear run hs hr hm hF hL k1 k2
  obtain ⟨d, img, hs, hc, hr, hm, hF, hL, k1, k2, run⟩ := h'; xfin))

set_option maxRecDepth 100000 in
/-- The body of `_h` at 0x240a: allocate 0x80 bytes, write the 70-byte block, `finish` it,
restore the free pointer `fp`, which its caller left third on the stack.  Every byte below `fp`
ends as it was. -/
theorem h100_gas {d : Devm} {x0 x1 x3 x4 x5 x6 x7 r fp : B256} {img0 : Bytes}
    {S : List B256} {o : Outcome}
    (hs : d.stack = x0 :: x1 :: fp :: x3 :: x4 :: x5 :: x6 :: x7 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img0) (hfpw : ImgWord img0 0x40 fp) (hfp : fp.toNat + 0x2200 ≤ memCap)
    (hf0 : 0x60 ≤ fp.toNat) (run : RunX prog sevm d t_240a_c100 o)
    (hx7 : x7.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ Fr fp.toNat img0 D.memory ∧
      adj d = adj D + (320 + hashGas 70 (Bytes.toB256 [1])) := by
  have hg : adj d = adj d + 0 := rfl
  have k1 : Keep 0 0x40 img0 img0 := Keep.refl _ _ _
  have k2 : Keep 0x60 fp.toNat img0 img0 := Keep.refl _ _ _
  have hfp' : fp.toNat < 2 ^ 64 := by omega
  have h40 : 0x40 ≤ fp.toNat := by omega
  have hlo : fp.toNat ≤ fp.toNat := Nat.le_refl _
  have h128 : (fp + Bytes.toB256 [128]).toNat = fp.toNat + 128 := by
    rw [toNat_add_small (by rw [lit80]; omega), lit80]
  ystep; ystep; ystep; ystep
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  ystep; ystep; ystep
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  have hL := ImgWord.write_self img0 fp.toNat (Bytes.toB256 [70])
  have hF := ImgWord.write_other (xs := (Bytes.toB256 [70]).toBytes) (n := fp.toNat) hfpw (by omega)
  replace k1 := k1.write (xs := (Bytes.toB256 [70]).toBytes) (k := fp.toNat) (.inl h40)
  replace k2 := k2.write (xs := (Bytes.toB256 [70]).toBytes) (k := fp.toNat) (.inl (Nat.le_refl _))
  generalize Bytes.writeAt img0 fp.toNat (Bytes.toB256 [70]).toBytes = img at hm hL hF k1 k2
  ystep; ystep; ystep; ystep; ystep
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  rw [show (Bytes.toB256 [64]).toNat = 64 by decide] at hm
  have hL' := ImgWord.write_below (xs := (fp + Bytes.toB256 [128]).toBytes) (n := 64) hL
    (by rw [B256.length_toBytes]; omega)
  have hF' := ImgWord.write_self img 64 (fp + Bytes.toB256 [128])
  replace k1 := k1.write (xs := (fp + Bytes.toB256 [128]).toBytes) (k := 64) (.inl (by norm_num))
  replace k2 := k2.write (xs := (fp + Bytes.toB256 [128]).toBytes) (k := 64)
    (.inr (Nat.le_of_eq (by rw [B256.length_toBytes])))
  clear hL hF
  generalize Bytes.writeAt img 64 (fp + Bytes.toB256 [128]).toBytes = img at hm hL' hF' k1 k2
  have hL := hL'; have hF := hF'
  clear hL' hF'
  repeat ystep0
  have h' := ys_calldatacopy run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  obtain ⟨img', hm', hL', hF', k1', k2'⟩ : ∃ img', MemOk d.memory img' ∧
      ImgWord img' fp.toNat (Bytes.toB256 [70]) ∧ ImgWord img' 64 (fp + Bytes.toB256 [128]) ∧
      Keep 0 0x40 img0 img' ∧ Keep 0x60 fp.toNat img0 img' :=
    ⟨_, hm, ImgWord.write_other hL (addr_ge (le_refl _) (by omega) (by decide) (by decide)),
      ImgWord.write_other hF (addr_ge (by omega) (by omega) (by decide) (by decide)),
      k1.write (.inl (by addr_tac)), k2.write (.inl (by addr_tac))⟩
  clear hm hL hF k1 k2 img
  have hm := hm'; have hL := hL'; have hF := hF'; have k1 := k1'; have k2 := k2'
  clear hm' hL' hF' k1' k2'
  repeat ystep0
  hstore
  repeat ystep0
  hstore
  repeat ystep0
  hstore
  repeat ystep0
  have h' := yn_callS (P := fun d₁ D => ∃ w1 w2, D.stack = w1 :: w2 :: _ ∧ Ready D ∧
      Fr (fp + Bytes.toB256 [128]).toNat img D.memory ∧
      adj d₁ = adj D + (90 + hashGas 70 (Bytes.toB256 [1]))) rfl run hs hr hm
    (fun hs hr hm run => by
      obtain ⟨D, w1, w2, ho, hD, hrD, hFD, hgD⟩ := finish_gas hs hr hm hF hL
        (by simp only [h128, litToNat]; omega) (by rw [h128]; omega) run
      rw [show (Bytes.toB256 [70]).toNat = 70 by decide] at hgD
      exact ⟨D, ho, w1, w2, hD, hrD, hFD, hgD⟩)
  clear run hs hr hm
  obtain ⟨d₁, d, h8, ⟨w1, w2, hs, hr, ⟨img', hm, hk'⟩, hc⟩, run⟩ := h'
  replace hg := acc_call hg h8 hc
  clear h8 hc
  rw [h128] at hk'
  replace k1 := k1.trans (hk'.mono (Nat.zero_le _) (by omega))
  replace k2 := k2.trans (hk'.mono (Nat.zero_le _) (by omega))
  clear hk' hL hF
  repeat ystep0
  have h' := ys_mstore run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  rw [show (Bytes.toB256 [64]).toNat = 64 by decide] at hm
  have kf := Keep.restore k1 k2 (by norm_num) hfpw
  repeat ystep0
  have h' := yn_ret run hs hr hm
  clear run hs hr hm
  obtain ⟨D, rfl, hD, hc, hr, hm⟩ := h'; xfin
  rw [show ceilDiv (Bytes.toB256 [70]).toNat 32 = 3 by decide] at hg
  exact ⟨D, _, rfl, hD, hr, ⟨_, hm, kf⟩, by omega⟩

set_option maxRecDepth 100000 in
/-- **`_h` from its entry, with its frame** (0x2398, SLH-DSA's `H` over a 70-byte block): with the
free pointer `fp` at 0x40, at least 0x60 and with room for 0x80 more bytes below `2 ^ 64`, it
packs the address words read from memory, lays the 70-byte message at `fp`, and returns one word
having lowered `adj` by exactly `549 + hashGas 70 1`; every byte below `fp` ends as it was. -/
theorem h_frame {d : Devm} {x0 x1 x2 x3 r fp : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x0 :: x1 :: x2 :: x3 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (hfp : fp.toNat + 0x2200 ≤ memCap)
    (hf0 : 0x60 ≤ fp.toNat) (run : RunX prog sevm d t_2398_c95 o)
    (hx2 : x2.toNat + 0xc0 ≤ memCap := by ztac) (hx3 : x3.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧ Fr fp.toNat img D.memory ∧
      adj d = adj D + (549 + hashGas 70 (Bytes.toB256 [1])) := by
  have hg : adj d = adj d + 0 := rfl
  ystep; ystep; ystep
  rw [show (Bytes.toB256 [64]).toNat = 0x40 by decide, ImgWord.read hfpw] at hs
  repeat ystep0
  have h' := yn_jump rfl run hs hr hm
  clear run hs hr hm
  obtain ⟨d, hs, hc, hr, hm, run⟩ := h'; xfin
  obtain ⟨D, w, ho, hD, hrD, hFD, hgD⟩ := h100_gas hs hr hm hfpw hfp hf0 run
  exact ⟨D, w, ho, hD, hrD, hFD, acc_close hg hgD (by omega)⟩

/-- **`_h` from its entry** (0x2398): exactly `549 + hashGas 70 1` adjusted gas, every word below
the free pointer `fp` left as it was. -/
theorem h_gas {d : Devm} {x0 x1 x2 x3 r fp : B256} {img : Bytes} {S : List B256} {o : Outcome}
    (hs : d.stack = x0 :: x1 :: x2 :: x3 :: r :: S) (hr : Ready d)
    (hm : MemOk d.memory img) (hfpw : ImgWord img 0x40 fp) (hfp : fp.toNat + 0x2200 ≤ memCap)
    (hf0 : 0x60 ≤ fp.toNat) (run : RunX prog sevm d t_2398_c95 o)
    (hx2 : x2.toNat + 0xc0 ≤ memCap := by ztac) (hx3 : x3.toNat + 64 ≤ memCap := by ztac) :
    ∃ D w, o = .returned D ∧ D.stack = w :: S ∧ Ready D ∧
      adj d = adj D + (549 + hashGas 70 (Bytes.toB256 [1])) ∧
      ∃ img', MemOk D.memory img' ∧
        ∀ a, a + 32 ≤ fp.toNat → img'.sliceD a 32 0 = img.sliceD a 32 0 := by
  obtain ⟨D, w, ho, hD, hrD, ⟨img', hm', hk'⟩, hgD⟩ := h_frame hs hr hm hfpw hfp hf0 run
  exact ⟨D, w, ho, hD, hrD, hgD, img', hm', hk'.words⟩

/-- `_h` costs 35,189 adjusted gas. -/
theorem h_gas_value : 549 + hashGas 70 (Bytes.toB256 [1]) = 35189 := by
  rw [(hashGas_padded (by decide)).1]

end Blanc.Lift.BrainChain.SlhGas
