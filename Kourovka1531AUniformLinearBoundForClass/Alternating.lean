/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! Local Lie identities and the separated-position obstruction. -/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass

section Lie

variable {L : Type*} [LieRing L]

theorem right_derivation (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ := by
  rw [lie_lie x y z, sub_eq_add_neg, lie_skew ⁅x, z⁆ y, add_comm]

/-- Pair an odd-position letter with its successor. -/
theorem pair_actions (x a y : L) (h : ⁅⁅x, y⁆, a⁆ = 0) :
    ⁅⁅x, a⁆, y⁆ = ⁅x, ⁅a, y⁆⁆ := by
  rw [right_derivation x a y, h, zero_add]

/-- Adjacent odd slots exchange with a sign over any Lie ring. -/
theorem alternate_slots (x a y b : L)
    (hxy : ⁅⁅x, y⁆, a⁆ = 0)
    (hya : ⁅⁅y, a⁆, b⁆ = 0) (hxb : ⁅⁅x, b⁆, a⁆ = 0) :
    ⁅⁅⁅x, a⁆, y⁆, b⁆ = -⁅⁅⁅x, b⁆, y⁆, a⁆ := by
  have h : ⁅⁅⁅x, y⁆, a⁆, b⁆ = 0 := by rw [hxy, zero_lie]
  rw [right_derivation x y a, add_lie, right_derivation x ⁅y, a⁆ b,
    hya, lie_zero, add_zero] at h
  rw [right_derivation ⁅x, b⁆ y a, hxb, zero_lie, zero_add]
  exact eq_neg_of_add_eq_zero_left h

/-- A nonzero action persists under a replacement generating the same
cyclic subgroup. The additive map represents the fixed continuation. -/
theorem transfer_neighbor (x a y v : L) (F : L →+ L) (t : ℤ)
    (h : ⁅a, v⁆ = t • ⁅a, y⁆)
    (hv : ⁅⁅x, v⁆, a⁆ = 0) (hy : ⁅⁅x, y⁆, a⁆ = 0)
    (live : F ⁅⁅x, a⁆, v⁆ ≠ 0) : F ⁅⁅x, a⁆, y⁆ ≠ 0 := by
  rw [pair_actions x a v hv, h, lie_zsmul, map_zsmul] at live
  rw [pair_actions x a y hy]
  intro hzero
  exact live (by rw [hzero, smul_zero])

end Lie

open Finset

/-- If X has n separated positions and Y contains its full boundary
as well as 1, the two budgets cannot both fit at length ≥ 2n+1. -/
theorem separated_positions (X Y : Finset ℕ) (c n : ℕ)
    (slots : ∀ i ∈ X, 1 ≤ i ∧ i < c)
    (first : 1 ∈ X) (other : 1 ∈ Y)
    (size : X.card = n) (budget : Y.card ≤ n)
    (sep : ∀ i ∈ X, i + 1 ∉ X)
    (boundary : ∀ i ∈ X, ∀ j, 1 ≤ j → j < c → j ∉ X →
      (j + 1 = i ∨ i + 1 = j) → j ∈ Y) : c ≤ 2 * n := by
  by_contra! big
  let U := X ∪ X.image Nat.succ
  have bound : U.card ≤ 2 * n := by
    have h := card_union_le X (X.image Nat.succ)
    have h' : (X.image Nat.succ).card ≤ X.card := card_image_le
    unfold U
    omega
  obtain ⟨g, hg, miss⟩ : ∃ g ∈ Icc 1 c, g ∉ U := by
    by_contra! h
    have le := card_le_card (show Icc 1 c ⊆ U from h)
    rw [Nat.card_Icc] at le
    omega
  have hg' := mem_Icc.mp hg
  have gap (i : ℕ) (hi : i ∈ X) : i + 1 < g ∨ g < i := by
    have h₁ : i ≠ g := fun e => miss (mem_union.mpr (.inl (e ▸ hi)))
    have h₂ : i + 1 ≠ g := fun e =>
      miss (mem_union.mpr (.inr (mem_image.mpr ⟨i, hi, e⟩)))
    omega
  let f := fun i : ℕ => if i < g then i + 1 else i - 1
  have hfirst := gap 1 first
  have inj : X.card ≤ (Y.erase 1).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have hi' := slots i hi
      have hg₁ := gap i hi
      have hf : 1 < f i ∧ f i < c ∧ (f i + 1 = i ∨ i + 1 = f i) := by
        unfold f
        split <;> omega
      have out : f i ∉ X := by
        intro hfi
        rcases hf.2.2 with e | e
        · exact sep (f i) hfi (by rw [e]; exact hi)
        · exact sep i hi (by rw [e]; exact hfi)
      exact mem_erase.mpr ⟨by omega, boundary i hi (f i) (by omega) hf.2.1 out hf.2.2⟩
    · intro i hi j hj e
      have h₁ := gap i hi
      have h₂ := gap j hj
      unfold f at e
      split_ifs at e <;> omega
  rw [card_erase_of_mem other] at inj
  have pos := card_pos.mpr ⟨1, other⟩
  omega

end Kourovka1531AUniformLinearBoundForClass
