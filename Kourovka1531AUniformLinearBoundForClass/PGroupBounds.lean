/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.PGroupBridge
public import Kourovka1531AUniformLinearBoundForClass.ThreeHalvesLie
public import Kourovka1531AUniformLinearBoundForClass.NearLinearLie
public import Kourovka1531AUniformLinearBoundForClass.RecordsLie
public import Kourovka1531AUniformLinearBoundForClass.SubexpLie
public import Kourovka1531AUniformLinearBoundForClass.SubexpFiveLie
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
End-to-end pure-kernel Lean 4 finite p-group class bounds (Kourovka 15.31):

For a group of positive class, `PGroupBridge.pgroup_to_gradedLieRing` turns
`SmallGenerators p n S` (from `Spec.lean`) into a `GradedLieRing d` with a full-support nonzero
left-normed word of length `Group.nilpotencyClass G` and per-generator active output budgets
`|H_b| ≤ n`. Class zero is handled directly. The word-length bounds of the following modules
then give, for natural numbers `n` and `A`:
  1. `ThreeHalvesLie.lean` (3/2-power bound):
       `(Group.nilpotencyClass G) ^ 2 ≤ 1024 * n ^ 3`   (`c ≤ 32 n^(3/2)`)
  2. `NearLinearLie.lean` (near-linear bound):
       `(Group.nilpotencyClass G) ^ (2 * A) ≤ (12 * K * K * 2 ^ K * (K + 1)) ^ (2 * A) * A * n ^ (2 * A + 4)`
       for all `A ≥ 1`, `K = (2 * A) ^ A`   (`c ≤ C_ε n^(1 + ε)`)
  3. `RecordsLie.lean` (records-based sub-exponential bound):
       `(Group.nilpotencyClass G) ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3)`
       for all `A ≥ 1`, `K = 4 ^ A`   (optimizing `A` as a function of `n` yields `c ≤ n exp(O(log n / log log n))`, outside Lean)
  4. `SubexpLie.lean` (window-decoding / monotone-plateau bound):
       `Group.nilpotencyClass G < n * 2 ^ (6 * A ^ 2)`
       for all `n ≥ 1`, `A ≥ 1`, `2 * n ≤ 2 ^ (A ^ 3)`   (optimizing `A` as a function of `n` yields `c ≤ n exp(O((log n)^(2/3)))`, outside Lean)
  5. `SubexpFiveLie.lean` (median-resolution window bound):
       `Group.nilpotencyClass G < n * 2 ^ (5 * A ^ 2)`
       for all `n ≥ 1`, `A ≥ 1`, `2 * n ≤ 2 ^ (A ^ 3)`   (`c < n · 2^(5 A^2)`, sharpened universal constant)

Every theorem takes only Mathlib's `[Group G] [Finite G]`, `IsPGroup p G`, and
`Kourovka1531AUniformLinearBoundForClass.SmallGenerators p n S` (imported directly from
`Spec.lean`), valid for every prime `p` (including `p = 2`), every `n ≥ 1`, and any
generator set `S` (unbounded generator count).

0 sorry, 0 native_decide, 0 _private, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.PGroupBounds

open Kourovka1531AUniformLinearBoundForClass.PGroupBridge

/-- Field-for-field adapter from `PGroupBridge.GradedLieRing` to `ThreeHalvesLie.GradedLieRing`. -/
def toThreeHalves {d : ℕ} (L : PGroupBridge.GradedLieRing d) :
    ThreeHalvesLie.GradedLieRing d where
  A := L.A
  zero := L.zero
  add := L.add
  neg := L.neg
  br := L.br
  gen := L.gen
  add_assoc := L.add_assoc
  add_comm := L.add_comm
  zero_add := L.zero_add
  add_neg := L.add_neg
  br_add_left := L.br_add_left
  br_add_right := L.br_add_right
  br_zero_left := L.br_zero_left
  br_zero_right := L.br_zero_right
  br_neg_left := L.br_neg_left
  br_neg_right := L.br_neg_right
  br_self := L.br_self
  jacobi := L.jacobi
  hasContent := L.hasContent
  hasContent_zero := L.hasContent_zero
  hasContent_add := L.hasContent_add
  hasContent_neg := L.hasContent_neg
  hasContent_gen := L.hasContent_gen
  hasContent_br := L.hasContent_br

theorem evalWord_toThreeHalves {d : ℕ} (L : PGroupBridge.GradedLieRing d) (w : List (Fin d)) :
    ThreeHalvesLie.evalWord (toThreeHalves L) w = PGroupBridge.evalWord L w := by
  cases w <;> rfl

/-- Field-for-field adapter from `PGroupBridge.GradedLieRing` to `NearLinearLie.GradedLieRing`. -/
def toNearLinear {d : ℕ} (L : PGroupBridge.GradedLieRing d) :
    NearLinearLie.GradedLieRing d where
  A := L.A
  zero := L.zero
  add := L.add
  neg := L.neg
  br := L.br
  gen := L.gen
  add_assoc := L.add_assoc
  add_comm := L.add_comm
  zero_add := L.zero_add
  add_neg := L.add_neg
  br_add_left := L.br_add_left
  br_add_right := L.br_add_right
  br_zero_left := L.br_zero_left
  br_zero_right := L.br_zero_right
  br_neg_left := L.br_neg_left
  br_neg_right := L.br_neg_right
  br_self := L.br_self
  jacobi := L.jacobi
  hasContent := L.hasContent
  hasContent_zero := L.hasContent_zero
  hasContent_add := L.hasContent_add
  hasContent_neg := L.hasContent_neg
  hasContent_gen := L.hasContent_gen
  hasContent_br := L.hasContent_br

theorem evalWord_toNearLinear {d : ℕ} (L : PGroupBridge.GradedLieRing d) (w : List (Fin d)) :
    NearLinearLie.evalWord (toNearLinear L) w = PGroupBridge.evalWord L w := by
  cases w <;> rfl

/-- Field-for-field adapter from `PGroupBridge.GradedLieRing` to `RecordsLie.GradedLieRing`. -/
def toRecords {d : ℕ} (L : PGroupBridge.GradedLieRing d) :
    RecordsLie.GradedLieRing d where
  A := L.A
  zero := L.zero
  add := L.add
  neg := L.neg
  br := L.br
  gen := L.gen
  add_assoc := L.add_assoc
  add_comm := L.add_comm
  zero_add := L.zero_add
  add_neg := L.add_neg
  br_add_left := L.br_add_left
  br_add_right := L.br_add_right
  br_zero_left := L.br_zero_left
  br_zero_right := L.br_zero_right
  br_neg_left := L.br_neg_left
  br_neg_right := L.br_neg_right
  br_self := L.br_self
  jacobi := L.jacobi
  hasContent := L.hasContent
  hasContent_zero := L.hasContent_zero
  hasContent_add := L.hasContent_add
  hasContent_neg := L.hasContent_neg
  hasContent_gen := L.hasContent_gen
  hasContent_br := L.hasContent_br

theorem evalWord_toRecords {d : ℕ} (L : PGroupBridge.GradedLieRing d) (w : List (Fin d)) :
    RecordsLie.evalWord (toRecords L) w = PGroupBridge.evalWord L w := by
  cases w <;> rfl

/-- End-to-end finite p-group 3/2 class bound:
    For every prime `p` (including `p = 2`), every `n ≥ 1`, and every finite `p`-group `G`
    generated by elements each with at most `p ^ n` conjugates,
      `(Group.nilpotencyClass G) ^ 2 ≤ 1024 * n ^ 3`  (i.e. `c ≤ 32 n^(3/2)`). -/
theorem pgroup_three_halves {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    (Group.nilpotencyClass G) ^ 2 ≤ 1024 * n ^ 3 := by
  by_cases hc : 1 ≤ Group.nilpotencyClass G
  · obtain ⟨d, L, word, hlen, hall, hnz, hRank⟩ := pgroup_to_gradedLieRing hp G hG S hS hc
    have hnz' : ThreeHalvesLie.evalWord (toThreeHalves L) word ≠ (toThreeHalves L).zero := by
      rw [evalWord_toThreeHalves]; exact hnz
    have hres := ThreeHalvesLie.three_halves_lie (toThreeHalves L) n hn hRank word hall hnz'
    rw [hlen] at hres
    have hL : (Group.nilpotencyClass G) ^ 2 = Group.nilpotencyClass G * Group.nilpotencyClass G := by ring
    have hR : 1024 * n ^ 3 = 1024 * n * n * n := by ring
    rw [hL, hR]
    exact hres
  · have hc0 : Group.nilpotencyClass G = 0 := by omega
    rw [hc0]
    exact Nat.zero_le _

/-- End-to-end finite p-group near-linear class bound:
    For every prime `p`, every `A ≥ 1` (`h = 2 * A`, `K = h ^ A`), every `n ≥ 1`, and every
    finite `p`-group `G` generated by elements each with at most `p ^ n` conjugates,
      `(Group.nilpotencyClass G) ^ h ≤ (12 * K * K * 2 ^ K * (K + 1)) ^ h * A * n ^ (h + 4)`
    (exact integer form of `c ≤ 12 K^2 A^(1/h) 2^K (K + 1) n^(1 + 2/A)`). -/
theorem pgroup_near_linear {p n A : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hn : 1 ≤ n)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    let h := 2 * A
    let K := h ^ A
    (Group.nilpotencyClass G) ^ h ≤ (12 * K * K * 2 ^ K * (K + 1)) ^ h * A * n ^ (h + 4) := by
  intro h K
  by_cases hc : 1 ≤ Group.nilpotencyClass G
  · obtain ⟨d, L, word, hlen, hall, hnz, hRank⟩ := pgroup_to_gradedLieRing hp G hG S hS hc
    have hnz' : NearLinearLie.evalWord (toNearLinear L) word ≠ (toNearLinear L).zero := by
      rw [evalWord_toNearLinear]; exact hnz
    have hres := NearLinearLie.near_linear_lie (toNearLinear L) A n hA hn hRank word hall hnz'
    rwa [hlen] at hres
  · have hc0 : Group.nilpotencyClass G = 0 := by omega
    rw [hc0, Nat.zero_pow (by omega)]
    exact Nat.zero_le _

/-- End-to-end finite p-group sub-exponential class bound:
    For every prime `p`, every `A ≥ 1` (`K = 4 ^ A`), every `n ≥ 1`, and every
    finite `p`-group `G` generated by elements each with at most `p ^ n` conjugates,
      `(Group.nilpotencyClass G) ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3)`
    (exact integer form of `c ≤ 12 A K^2 (K + 1) 2^K n^(1 + 3/A)`; optimizing `A` as a
    function of `n` yields the asymptotic estimate `c ≤ n exp(O(log n / log log n))`, which is
    outside Lean). -/
theorem pgroup_records {p n A : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hn : 1 ≤ n)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    let K := 4 ^ A
    (Group.nilpotencyClass G) ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3) := by
  intro K
  by_cases hc : 1 ≤ Group.nilpotencyClass G
  · obtain ⟨d, L, word, hlen, hall, hnz, hRank⟩ := pgroup_to_gradedLieRing hp G hG S hS hc
    have hnz' : RecordsLie.evalWord (toRecords L) word ≠ (toRecords L).zero := by
      rw [evalWord_toRecords]; exact hnz
    have hres := RecordsLie.records_lie (toRecords L) A n hA hn hRank word hall hnz'
    rwa [hlen] at hres
  · have hc0 : Group.nilpotencyClass G = 0 := by omega
    rw [hc0, Nat.zero_pow (by omega)]
    exact Nat.zero_le _

/-- End-to-end finite p-group stretched-exponential class bound (`c < n * 2 ^ (6 * A ^ 2)`):
    For every prime `p` (including `p = 2`), every `n ≥ 1`, every `A ≥ 1` with `2 * n ≤ 2 ^ (A ^ 3)`,
    and every finite `p`-group `G` generated by elements each with at most `p ^ n` conjugates,
      `Group.nilpotencyClass G < n * 2 ^ (6 * A ^ 2)`
    (valid unconditionally for all finite `p`-groups and all generator counts; optimizing `A`
    as a function of `n` yields the asymptotic estimate `c ≤ n exp(O((log n)^(2/3)))`, which is
    outside Lean). -/
theorem pgroup_subexp_two_thirds {p n A : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    Group.nilpotencyClass G < n * 2 ^ (6 * A ^ 2) := by
  by_cases hn2 : 2 ≤ n
  · by_cases hc : 1 ≤ Group.nilpotencyClass G
    · obtain ⟨d, L, word, hlen, hall, hnz, hRank⟩ := pgroup_to_gradedLieRing hp G hG S hS hc
      have hnz' : RecordsLie.evalWord (toRecords L) word ≠ (toRecords L).zero := by
        rw [evalWord_toRecords]; exact hnz
      have hres := SubexpLie.subexp_two_thirds_lie (toRecords L) n A hn2 hA h2n hRank word hall hnz'
      rwa [hlen] at hres
    · have hc0 : Group.nilpotencyClass G = 0 := by omega
      rw [hc0]
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  · have hn1 : n = 1 := by omega
    subst hn1
    have h32 := pgroup_three_halves hp (Nat.le_refl 1) G hG S hS
    have hc_le : Group.nilpotencyClass G ≤ 32 := by
      by_contra hgt
      have h33 : 33 ≤ Group.nilpotencyClass G := by omega
      have hsq : 33 ^ 2 ≤ (Group.nilpotencyClass G) ^ 2 := Nat.pow_le_pow_left h33 2
      have h1089 : (33 : ℕ) ^ 2 = 1089 := by norm_num
      have h1024 : 1024 * (1 : ℕ) ^ 3 = 1024 := by norm_num
      omega
    have h6_le : 6 ≤ 6 * A ^ 2 := by
      have hA2 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by omega)
      omega
    have hpow : 64 ≤ 2 ^ (6 * A ^ 2) := by
      have h1 : 2 ^ 6 ≤ 2 ^ (6 * A ^ 2) := Nat.pow_le_pow_right (by decide) h6_le
      have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
      omega
    rw [Nat.one_mul]
    omega

/-- End-to-end finite p-group sharpened stretched-exponential class bound (`c < n * 2 ^ (5 * A ^ 2)`):
    For every prime `p` (including `p = 2`), every `n ≥ 1`, every `A ≥ 1` with `2 * n ≤ 2 ^ (A ^ 3)`,
    and every finite `p`-group `G` generated by elements each with at most `p ^ n` conjugates,
      `Group.nilpotencyClass G < n * 2 ^ (5 * A ^ 2)`
    (unconditional `c < n · 2^(5 A^2)` via median-resolution slack rounding). -/
theorem pgroup_subexp_five {p n A : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    Group.nilpotencyClass G < n * 2 ^ (5 * A ^ 2) := by
  by_cases hc : 1 ≤ Group.nilpotencyClass G
  · obtain ⟨d, L, word, hlen, hall, hnz, hRank⟩ := pgroup_to_gradedLieRing hp G hG S hS hc
    have hnz' : RecordsLie.evalWord (toRecords L) word ≠ (toRecords L).zero := by
      rw [evalWord_toRecords]; exact hnz
    have hres := SubexpFiveLie.subexp_five_lie (toRecords L) n A hn hA h2n hRank word hall hnz'
    rwa [hlen] at hres
  · have hc0 : Group.nilpotencyClass G = 0 := by omega
    rw [hc0]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))


end Kourovka1531AUniformLinearBoundForClass.PGroupBounds
