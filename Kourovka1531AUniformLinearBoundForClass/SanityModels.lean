/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Concrete Finite `p`-Group Models for `Sanity.lean` (`Kourovka1531AUniformLinearBoundForClass.SanityModels`)

Defines explicit finite `p`-group models (`C3`, `D8`, `D16`, and the non-abelian odd-prime
Heisenberg group `H27 = UT_3(F_3)` of order 27 with `p = 3`) and their group-theoretic
properties (`IsPGroup`, non-abelianness, generating sets). Imported only by `Sanity.lean`.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass

abbrev C3 := Multiplicative (ZMod 3)

def S_C3 : Set C3 := {Multiplicative.ofAdd (1 : ZMod 3)}

lemma c3_card : Nat.card C3 = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma c3_isPGroup : IsPGroup 3 C3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [IsPGroup.iff_card]; exact ⟨1, by rw [c3_card]; rfl⟩

lemma c3_closure_eq_top : Subgroup.closure S_C3 = ⊤ := by
  rw [eq_top_iff]; intro g _
  have h1 : Multiplicative.ofAdd (1 : ZMod 3) ∈ Subgroup.closure S_C3 :=
    Subgroup.subset_closure (Set.mem_singleton _)
  have h2 : Multiplicative.ofAdd (2 : ZMod 3) ∈ Subgroup.closure S_C3 := by
    have h : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) =
        Multiplicative.ofAdd (2 : ZMod 3) := rfl
    rw [← h]; exact Subgroup.mul_mem _ h1 h1
  have h0 : Multiplicative.ofAdd (0 : ZMod 3) ∈ Subgroup.closure S_C3 := Subgroup.one_mem _
  fin_cases g
  · exact h0
  · exact h1
  · exact h2

abbrev D8 := DihedralGroup 4

def S_D8 : Set D8 := {DihedralGroup.r 1, DihedralGroup.sr 0}

lemma d8_card : Nat.card D8 = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma d8_isPGroup : IsPGroup 2 D8 := by
  rw [IsPGroup.iff_card]; exact ⟨3, by rw [d8_card]; rfl⟩

lemma d8_closure_eq_top : Subgroup.closure S_D8 = ⊤ := by
  rw [eq_top_iff]; intro g _
  have hr1 : DihedralGroup.r (1 : ZMod 4) ∈ Subgroup.closure S_D8 :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ Subgroup.closure S_D8 :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.closure S_D8 := by
    have h : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r (1 : ZMod 4) = DihedralGroup.r 2 := rfl
    rw [← h]; exact Subgroup.mul_mem _ hr1 hr1
  have hr3 : DihedralGroup.r (3 : ZMod 4) ∈ Subgroup.closure S_D8 := by
    have h : DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r (1 : ZMod 4) = DihedralGroup.r 3 := rfl
    rw [← h]; exact Subgroup.mul_mem _ hr2 hr1
  have hr0 : DihedralGroup.r (0 : ZMod 4) ∈ Subgroup.closure S_D8 := Subgroup.one_mem _
  have hsr : ∀ k : ZMod 4, DihedralGroup.r k ∈ Subgroup.closure S_D8 →
      DihedralGroup.sr k ∈ Subgroup.closure S_D8 := by
    intro k hk
    have h : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r k = DihedralGroup.sr k := by
      simp [DihedralGroup.sr_mul_r]
    rw [← h]; exact Subgroup.mul_mem _ hsr0 hk
  cases g with
  | r i => fin_cases i <;> assumption
  | sr i => apply hsr; fin_cases i <;> assumption

abbrev D16 := DihedralGroup 8

def S_D16 : Set D16 := {DihedralGroup.r 1, DihedralGroup.sr 0}

lemma d16_card : Nat.card D16 = 16 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma d16_isPGroup : IsPGroup 2 D16 := by
  rw [IsPGroup.iff_card]; exact ⟨4, by rw [d16_card]; rfl⟩

lemma d16_closure_eq_top : Subgroup.closure S_D16 = ⊤ := by
  rw [eq_top_iff]; intro g _
  have hr1 : DihedralGroup.r (1 : ZMod 8) ∈ Subgroup.closure S_D16 :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hsr0 : DihedralGroup.sr (0 : ZMod 8) ∈ Subgroup.closure S_D16 :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hr_nat : ∀ k : ℕ, DihedralGroup.r (k : ZMod 8) ∈ Subgroup.closure S_D16 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h : DihedralGroup.r (k : ZMod 8) * DihedralGroup.r (1 : ZMod 8) =
          DihedralGroup.r ((k + 1 : ℕ) : ZMod 8) := by
        simp [DihedralGroup.r_mul_r]
      rw [← h]; exact Subgroup.mul_mem _ ih hr1
  have hr_all : ∀ i : ZMod 8, DihedralGroup.r i ∈ Subgroup.closure S_D16 := by
    intro i; simpa using hr_nat i.val
  cases g with
  | r i => exact hr_all i
  | sr i =>
    have h : DihedralGroup.sr (0 : ZMod 8) * DihedralGroup.r i = DihedralGroup.sr i := by
      simp [DihedralGroup.sr_mul_r]
    rw [← h]; exact Subgroup.mul_mem _ hsr0 (hr_all i)

/-! ### Non-Abelian Odd-`p` Witness: Heisenberg Group `H27 = UT_3(F_3)` (`p = 3, n = 1`) -/

/-- Explicit Heisenberg group of order 27 (`UT_3(F_3)`), with multiplication
`(a₁, b₁, c₁) * (a₂, b₂, c₂) = (a₁ + a₂, b₁ + b₂, c₁ + c₂ + a₁ * b₂)` over `ZMod 3`. -/
@[ext]
structure H27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

def h27Equiv : H27 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype H27 := Fintype.ofEquiv _ h27Equiv.symm

instance : Group H27 where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z :=
    H27.ext (add_assoc x.a y.a z.a) (add_assoc x.b y.b z.b) (by
      show (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring)
  one_mul x :=
    H27.ext (zero_add x.a) (zero_add x.b) (by show 0 + x.c + 0 * x.b = x.c; ring)
  mul_one x :=
    H27.ext (add_zero x.a) (add_zero x.b) (by show x.c + 0 + x.a * 0 = x.c; ring)
  inv_mul_cancel x :=
    H27.ext (neg_add_cancel x.a) (neg_add_cancel x.b) (by
      show (-x.c + x.a * x.b) + x.c + (-x.a) * x.b = 0
      ring)

@[simp] lemma h27_mul_a (x y : H27) : (x * y).a = x.a + y.a := rfl
@[simp] lemma h27_mul_b (x y : H27) : (x * y).b = x.b + y.b := rfl
@[simp] lemma h27_mul_c (x y : H27) : (x * y).c = x.c + y.c + x.a * y.b := rfl

def h27_x : H27 := ⟨1, 0, 0⟩
def h27_y : H27 := ⟨0, 1, 0⟩
def h27_z : H27 := ⟨0, 0, 1⟩

def S_H27 : Set H27 := {h27_x, h27_y}

lemma h27_card : Nat.card H27 = 27 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr h27Equiv]
  simp only [Fintype.card_prod, ZMod.card]

theorem h27_isPGroup : IsPGroup 3 H27 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [IsPGroup.iff_card]
  exact ⟨3, by rw [h27_card]; norm_num⟩

theorem h27_nonabelian : ∃ x y : H27, x * y ≠ y * x := by
  refine ⟨h27_x, h27_y, fun h => ?_⟩
  have hc : (0 + 0 + 1 * 1 : ZMod 3) = 0 + 0 + 0 * 0 := congrArg H27.c h
  exact absurd hc (by decide)

lemma h27_comm_xy : h27_x * h27_y * h27_x⁻¹ * h27_y⁻¹ = h27_z :=
  H27.ext (by decide) (by decide) (by decide)

lemma h27_decomp (g : H27) :
    (⟨0, g.b, 0⟩ : H27) * (⟨g.a, 0, 0⟩ : H27) * (⟨0, 0, g.c⟩ : H27) = g :=
  H27.ext (by show (0 + g.a) + 0 = g.a; ring)
    (by show (g.b + 0) + 0 = g.b; ring)
    (by show (0 + 0 + 0 * 0) + g.c + (0 + g.a) * 0 = g.c; ring)

lemma h27_closure_eq_top : Subgroup.closure S_H27 = ⊤ := by
  rw [eq_top_iff]; intro g _
  have h1 : (⟨0, 0, 0⟩ : H27) ∈ Subgroup.closure S_H27 := Subgroup.one_mem _
  have hx1 : (⟨1, 0, 0⟩ : H27) ∈ Subgroup.closure S_H27 :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hx2 : (⟨2, 0, 0⟩ : H27) ∈ Subgroup.closure S_H27 := by
    have h : (⟨1, 0, 0⟩ : H27) * ⟨1, 0, 0⟩ = ⟨2, 0, 0⟩ :=
      H27.ext (by decide) (by decide) (by decide)
    rw [← h]; exact Subgroup.mul_mem _ hx1 hx1
  have hy1 : (⟨0, 1, 0⟩ : H27) ∈ Subgroup.closure S_H27 :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hy2 : (⟨0, 2, 0⟩ : H27) ∈ Subgroup.closure S_H27 := by
    have h : (⟨0, 1, 0⟩ : H27) * ⟨0, 1, 0⟩ = ⟨0, 2, 0⟩ :=
      H27.ext (by decide) (by decide) (by decide)
    rw [← h]; exact Subgroup.mul_mem _ hy1 hy1
  have hz1 : (⟨0, 0, 1⟩ : H27) ∈ Subgroup.closure S_H27 := by
    have h : h27_x * h27_y * h27_x⁻¹ * h27_y⁻¹ = (⟨0, 0, 1⟩ : H27) := h27_comm_xy
    rw [← h]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx1 hy1) (Subgroup.inv_mem _ hx1))
      (Subgroup.inv_mem _ hy1)
  have hz2 : (⟨0, 0, 2⟩ : H27) ∈ Subgroup.closure S_H27 := by
    have h : (⟨0, 0, 1⟩ : H27) * ⟨0, 0, 1⟩ = ⟨0, 0, 2⟩ :=
      H27.ext (by decide) (by decide) (by decide)
    rw [← h]; exact Subgroup.mul_mem _ hz1 hz1
  have hxa : ∀ a : ZMod 3, (⟨a, 0, 0⟩ : H27) ∈ Subgroup.closure S_H27 := by
    intro a; fin_cases a <;> assumption
  have hyb : ∀ b : ZMod 3, (⟨0, b, 0⟩ : H27) ∈ Subgroup.closure S_H27 := by
    intro b; fin_cases b <;> assumption
  have hzc : ∀ c : ZMod 3, (⟨0, 0, c⟩ : H27) ∈ Subgroup.closure S_H27 := by
    intro c; fin_cases c <;> assumption
  rw [← h27_decomp g]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hyb g.b) (hxa g.a)) (hzc g.c)

end Kourovka1531AUniformLinearBoundForClass
