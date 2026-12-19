/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass
public import Kourovka1531AUniformLinearBoundForClass.SanityModels
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`Kourovka1531AUniformLinearBoundForClass.Sanity`)

Provides:
1. Definition equivalence and convention checks (`generator_conjugates`,
   `smallGenerators_class_convention`, `zero_breadth`).
2. Affirmative and negative tests for `SmallGenerators` (`all_elements_abelian`,
   `empty_fails`, concrete groups `C_3`, `D_8`, `D_16`, and the non-abelian odd-prime
   Heisenberg group `H27 = UT_3(F_3)` of order 27 with `p = 3, n = 1`).
3. Canonical hypothesis-satisfiability witnesses (`_nonvacuous`) matching the exact binders
   of all seven compared theorems in `Challenge.lean`, plus concrete live applications of
   `pgroup_subexp_five`, `pgroup_sqrtlog`, and `pgroup_quarter_square` on `C_3`, `D_8`,
   `D_16`, and `H27`.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass

section ConventionAndDefChecks

variable {G : Type*} [Group G] {p n : ℕ}

theorem generator_conjugates (S : Set G) :
    SmallGenerators p n S ↔ Subgroup.closure S = ⊤ ∧
      ∀ x ∈ S, (conjugatesOf x).ncard ≤ p ^ n := by
  simp only [SmallGenerators, Subgroup.index_centralizer_eq_ncard]

theorem smallGenerators_class_convention [Finite G] (hp : p.Prime) (hG : IsPGroup p G)
    (S : Set G) (_ : SmallGenerators p n S) (b : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries b = ⊥ ↔ Group.nilpotencyClass G ≤ b := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le

theorem zero_breadth [Finite G] (S : Set G) (h : SmallGenerators p 0 S) :
    (⊤ : Subgroup G).lowerCentralSeries 1 = ⊥ := by
  rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_bot_iff_center_eq_top]
  apply top_unique
  rw [← h.1, Subgroup.closure_le]
  intro x hx
  have hle : (Subgroup.centralizer {x}).index ≤ 1 := by simpa using h.2 x hx
  have he : (Subgroup.centralizer {x}).index = 1 :=
    le_antisymm hle (Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite)
  exact Subgroup.centralizer_eq_top_iff_subset.mp
    (Subgroup.index_eq_one.mp he) (Set.mem_singleton x)

theorem all_elements_abelian [IsMulCommutative G] :
    SmallGenerators p 0 (Set.univ : Set G) := by
  refine ⟨Subgroup.closure_univ, fun x _ => ?_⟩
  have he : Subgroup.centralizer ({x} : Set G) = ⊤ := by
    rw [Subgroup.centralizer_eq_top_iff_subset, Subgroup.center_eq_top]
    exact Set.subset_univ _
  simp [he]

theorem empty_fails [Nontrivial G] : ¬ SmallGenerators p n (∅ : Set G) := by
  simp [SmallGenerators]

end ConventionAndDefChecks

/-! ## Concrete Finite `p`-Group `SmallGenerators` Witnesses (`C_3`, `D_8`, `D_16`, `H27`) -/

theorem c3_smallGenerators : SmallGenerators 3 1 S_C3 := by
  refine ⟨c3_closure_eq_top, ?_⟩
  intro x _
  have htop : Subgroup.centralizer ({x} : Set C3) = ⊤ := by
    rw [eq_top_iff]; intro g _
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact mul_comm g x
  rw [htop, Subgroup.index_top]; omega

theorem d8_smallGenerators : SmallGenerators 2 1 S_D8 := by
  refine ⟨d8_closure_eq_top, ?_⟩
  intro x hx
  have hidx_le : ∀ (H : Subgroup D8), 4 ≤ Nat.card H → H.index ≤ 2 := by
    intro H hH
    have hm := Subgroup.index_mul_card H
    rw [d8_card] at hm
    by_contra hgt
    have h3 : 3 ≤ H.index := by omega
    have hmul : 3 * 4 ≤ H.index * Nat.card H := Nat.mul_le_mul h3 hH
    omega
  rcases hx with rfl | hx
  · apply hidx_le
    let f : Fin 4 → Subgroup.centralizer ({DihedralGroup.r (1 : ZMod 4)} : Set D8) :=
      fun k => ⟨DihedralGroup.r k.val, by
        rw [Subgroup.mem_centralizer_singleton_iff]; fin_cases k <;> decide⟩
    have hinj : Function.Injective f := by
      intro a b h; have hv := congrArg Subtype.val h
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    have : Fintype (Subgroup.centralizer ({DihedralGroup.r (1 : ZMod 4)} : Set D8)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj
  · rw [Set.mem_singleton_iff] at hx; subst hx
    apply hidx_le
    let elems : Fin 4 → D8
      | 0 => DihedralGroup.r 0
      | 1 => DihedralGroup.r 2
      | 2 => DihedralGroup.sr 0
      | 3 => DihedralGroup.sr 2
    let f : Fin 4 → Subgroup.centralizer ({DihedralGroup.sr (0 : ZMod 4)} : Set D8) :=
      fun k => ⟨elems k, by
        rw [Subgroup.mem_centralizer_singleton_iff]; fin_cases k <;> decide⟩
    have hinj : Function.Injective f := by
      intro a b h; have hv := congrArg Subtype.val h
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    have : Fintype (Subgroup.centralizer ({DihedralGroup.sr (0 : ZMod 4)} : Set D8)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj

theorem d8_empty_not_smallGenerators : ¬ SmallGenerators 2 1 (∅ : Set D8) := by
  have : Nontrivial D8 := ⟨⟨DihedralGroup.r 0, DihedralGroup.r 1, by decide⟩⟩
  exact empty_fails

theorem d8_not_smallGenerators_zero : ¬ SmallGenerators 2 0 S_D8 := by
  intro h
  have h1 := zero_breadth S_D8 h
  rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_bot_iff_center_eq_top] at h1
  have hmem : DihedralGroup.r (1 : ZMod 4) ∈ Subgroup.center D8 := by
    rw [h1]; exact Subgroup.mem_top _
  have hcomm := Subgroup.mem_center_iff.mp hmem (DihedralGroup.sr (0 : ZMod 4))
  exact absurd hcomm (by decide)

theorem d16_smallGenerators : SmallGenerators 2 2 S_D16 := by
  refine ⟨d16_closure_eq_top, ?_⟩
  intro x hx
  have hidx_le : ∀ (H : Subgroup D16), 4 ≤ Nat.card H → H.index ≤ 2 ^ 2 := by
    intro H hH
    have hm := Subgroup.index_mul_card H
    rw [d16_card] at hm
    by_contra hgt
    have h5 : 5 ≤ H.index := by omega
    have hmul : 5 * 4 ≤ H.index * Nat.card H := Nat.mul_le_mul h5 hH
    omega
  rcases hx with rfl | hx
  · apply hidx_le
    let f : Fin 4 → Subgroup.centralizer ({DihedralGroup.r (1 : ZMod 8)} : Set D16) :=
      fun k => ⟨DihedralGroup.r k.val, by
        rw [Subgroup.mem_centralizer_singleton_iff]; fin_cases k <;> decide⟩
    have hinj : Function.Injective f := by
      intro a b h; have hv := congrArg Subtype.val h
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    have : Fintype (Subgroup.centralizer ({DihedralGroup.r (1 : ZMod 8)} : Set D16)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj
  · rw [Set.mem_singleton_iff] at hx; subst hx
    apply hidx_le
    let elems : Fin 4 → D16
      | 0 => DihedralGroup.r 0
      | 1 => DihedralGroup.r 4
      | 2 => DihedralGroup.sr 0
      | 3 => DihedralGroup.sr 4
    let f : Fin 4 → Subgroup.centralizer ({DihedralGroup.sr (0 : ZMod 8)} : Set D16) :=
      fun k => ⟨elems k, by
        rw [Subgroup.mem_centralizer_singleton_iff]; fin_cases k <;> decide⟩
    have hinj : Function.Injective f := by
      intro a b h; have hv := congrArg Subtype.val h
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    have : Fintype (Subgroup.centralizer ({DihedralGroup.sr (0 : ZMod 8)} : Set D16)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; simpa using Fintype.card_le_of_injective f hinj

theorem h27_smallGenerators : SmallGenerators 3 1 S_H27 := by
  refine ⟨h27_closure_eq_top, ?_⟩
  intro g hg
  have hidx_le : ∀ (H : Subgroup H27), 9 ≤ Nat.card H → H.index ≤ 3 ^ 1 := by
    intro H hH
    have hm := Subgroup.index_mul_card H
    rw [h27_card] at hm
    by_contra hgt
    have h4 : 4 ≤ H.index := by omega
    have hmul : 4 * 9 ≤ H.index * Nat.card H := Nat.mul_le_mul h4 hH
    omega
  rcases hg with rfl | hg
  · apply hidx_le
    let f : ZMod 3 × ZMod 3 → Subgroup.centralizer ({h27_x} : Set H27) :=
      fun p => ⟨⟨p.1, 0, p.2⟩, by
        rw [Subgroup.mem_centralizer_singleton_iff]
        refine H27.ext ?_ ?_ ?_
        · rw [h27_mul_a, h27_mul_a]; dsimp only [h27_x]; ring
        · rfl
        · rw [h27_mul_c, h27_mul_c]; dsimp only [h27_x]; ring⟩
    have hinj : Function.Injective f := by
      rintro ⟨a1, c1⟩ ⟨a2, c2⟩ h
      have hv := congrArg Subtype.val h
      exact Prod.ext (congrArg H27.a hv) (congrArg H27.c hv)
    have : Fintype (Subgroup.centralizer ({h27_x} : Set H27)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_prod, ZMod.card] at hle
    omega
  · rw [Set.mem_singleton_iff] at hg; subst hg
    apply hidx_le
    let f : ZMod 3 × ZMod 3 → Subgroup.centralizer ({h27_y} : Set H27) :=
      fun p => ⟨⟨0, p.1, p.2⟩, by
        rw [Subgroup.mem_centralizer_singleton_iff]
        refine H27.ext ?_ ?_ ?_
        · rfl
        · rw [h27_mul_b, h27_mul_b]; dsimp only [h27_y]; ring
        · rw [h27_mul_c, h27_mul_c]; dsimp only [h27_y]; ring⟩
    have hinj : Function.Injective f := by
      rintro ⟨b1, c1⟩ ⟨b2, c2⟩ h
      have hv := congrArg Subtype.val h
      exact Prod.ext (congrArg H27.b hv) (congrArg H27.c hv)
    have : Fintype (Subgroup.centralizer ({h27_y} : Set H27)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_prod, ZMod.card] at hle
    omega

theorem h27_nonabelian_smallGenerators :
    IsPGroup 3 H27 ∧ (∃ x y : H27, x * y ≠ y * x) ∧ SmallGenerators 3 1 S_H27 :=
  ⟨h27_isPGroup, h27_nonabelian, h27_smallGenerators⟩

theorem h27_not_smallGenerators_zero : ¬ SmallGenerators 3 0 S_H27 := by
  intro h
  have h1 := zero_breadth S_H27 h
  rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_bot_iff_center_eq_top] at h1
  obtain ⟨x, y, hxy⟩ := h27_nonabelian
  have hmem : x ∈ Subgroup.center H27 := by rw [h1]; exact Subgroup.mem_top _
  exact hxy (Subgroup.mem_center_iff.mp hmem y).symm

/-! ## Canonical Hypothesis-Satisfiability Witnesses (`_nonvacuous`, All 7 Compared Theorems) -/

section NonvacuityBinders
set_option linter.unusedVariables false

theorem pgroup_three_halves_nonvacuous :
    ∃ (p n : ℕ) (_ : p.Prime) (_ : 1 ≤ n)
      (G : Type) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G)
      (S : Set G) (_ : SmallGenerators p n S), True :=
  ⟨2, 2, Nat.prime_two, by decide, D16, inferInstance, inferInstance,
    d16_isPGroup, S_D16, d16_smallGenerators, trivial⟩

theorem pgroup_near_linear_nonvacuous :
    ∃ (p n A : ℕ) (_ : p.Prime) (_ : 1 ≤ A) (_ : 1 ≤ n)
      (G : Type) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G)
      (S : Set G) (_ : SmallGenerators p n S), True :=
  ⟨2, 2, 1, Nat.prime_two, le_rfl, by decide, D16, inferInstance, inferInstance,
    d16_isPGroup, S_D16, d16_smallGenerators, trivial⟩

theorem pgroup_records_nonvacuous :
    ∃ (p n A : ℕ) (_ : p.Prime) (_ : 1 ≤ A) (_ : 1 ≤ n)
      (G : Type) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G)
      (S : Set G) (_ : SmallGenerators p n S), True :=
  ⟨2, 2, 1, Nat.prime_two, le_rfl, by decide, D16, inferInstance, inferInstance,
    d16_isPGroup, S_D16, d16_smallGenerators, trivial⟩

theorem pgroup_subexp_two_thirds_nonvacuous :
    ∃ (p n A : ℕ) (_ : p.Prime) (_ : 1 ≤ n) (_ : 1 ≤ A) (_ : 2 * n ≤ 2 ^ (A ^ 3))
      (G : Type) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G)
      (S : Set G) (_ : SmallGenerators p n S), True :=
  ⟨2, 2, 2, Nat.prime_two, by decide, by decide, by decide, D16, inferInstance, inferInstance,
    d16_isPGroup, S_D16, d16_smallGenerators, trivial⟩

theorem pgroup_subexp_five_nonvacuous :
    ∃ (p n A : ℕ) (_ : p.Prime) (_ : 1 ≤ n) (_ : 1 ≤ A) (_ : 2 * n ≤ 2 ^ (A ^ 3))
      (G : Type) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G)
      (S : Set G) (_ : SmallGenerators p n S), True :=
  ⟨2, 2, 2, Nat.prime_two, by decide, by decide, by decide, D16, inferInstance, inferInstance,
    d16_isPGroup, S_D16, d16_smallGenerators, trivial⟩

theorem pgroup_sqrtlog_nonvacuous :
    ∃ (p n A : ℕ) (_ : p.Prime) (_ : 1 ≤ n) (_ : 8 ≤ A) (_ : 2 * n ≤ 2 ^ (A ^ 2))
      (G : Type) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G)
      (S : Set G) (_ : SmallGenerators p n S), True :=
  ⟨3, 1, 8, Nat.prime_three, le_rfl, le_rfl, by norm_num, H27, inferInstance, inferInstance,
    h27_isPGroup, S_H27, h27_smallGenerators, trivial⟩

theorem pgroup_quarter_square_nonvacuous :
    ∃ (p n : ℕ) (_ : p.Prime)
      (G : Type) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G)
      (S : Set G) (_ : SmallGenerators p n S), True :=
  ⟨2, 2, Nat.prime_two, D16, inferInstance, inferInstance,
    d16_isPGroup, S_D16, d16_smallGenerators, trivial⟩

end NonvacuityBinders

/-! ## Live Instantiations on `C_3`, `D_8`, `D_16`, and Non-Abelian Odd-`p` `H27` -/

theorem c3_subexp_five_witness :
    SmallGenerators 3 1 S_C3 ∧ Group.nilpotencyClass C3 < 1 * 2 ^ (5 * 1 ^ 2) :=
  ⟨c3_smallGenerators,
   pgroup_subexp_five Nat.prime_three le_rfl le_rfl (by decide)
     C3 c3_isPGroup S_C3 c3_smallGenerators⟩

theorem d8_subexp_five_witness :
    SmallGenerators 2 1 S_D8 ∧ Group.nilpotencyClass D8 < 1 * 2 ^ (5 * 1 ^ 2) :=
  ⟨d8_smallGenerators,
   pgroup_subexp_five Nat.prime_two le_rfl le_rfl (by decide)
     D8 d8_isPGroup S_D8 d8_smallGenerators⟩

theorem d16_subexp_five_witness :
    SmallGenerators 2 2 S_D16 ∧ Group.nilpotencyClass D16 < 2 * 2 ^ (5 * 2 ^ 2) :=
  ⟨d16_smallGenerators,
   pgroup_subexp_five Nat.prime_two (by decide) (by decide) (by decide)
     D16 d16_isPGroup S_D16 d16_smallGenerators⟩

theorem d16_sqrtlog_witness :
    SmallGenerators 2 2 S_D16 ∧ Group.nilpotencyClass D16 < 2 * 2 ^ (19 * 8) :=
  ⟨d16_smallGenerators,
   pgroup_sqrtlog Nat.prime_two (by decide) le_rfl (by norm_num)
     D16 d16_isPGroup S_D16 d16_smallGenerators⟩

theorem h27_sqrtlog_witness :
    SmallGenerators 3 1 S_H27 ∧ (∃ x y : H27, x * y ≠ y * x) ∧
      Group.nilpotencyClass H27 < 1 * 2 ^ (19 * 8) :=
  ⟨h27_smallGenerators, h27_nonabelian,
   pgroup_sqrtlog Nat.prime_three le_rfl le_rfl (by norm_num)
     H27 h27_isPGroup S_H27 h27_smallGenerators⟩

theorem d16_quarter_square_witness :
    SmallGenerators 2 2 S_D16 ∧ 4 * Group.nilpotencyClass D16 ≤ (2 + 2) ^ 2 :=
  ⟨d16_smallGenerators,
   pgroup_quarter_square Nat.prime_two D16 d16_isPGroup S_D16 d16_smallGenerators⟩

end Kourovka1531AUniformLinearBoundForClass
