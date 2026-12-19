/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.Activity

/-! Count the degrees forced by a sliding factor. Active indices here
start at zero. A predecessor degree d corresponds to index d−1. -/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass

open Finset

/-- Each external degree can pay for at most one left and one right endpoint.
The first k−1 indices are reserved for the internal metabelian comb. -/
theorem count_pairs (A : Finset ℕ) (n k t : ℕ) (budget : A.card ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n + 1)
    (inside : ∀ i < k - 1, i ∈ A)
    (pairs : ∀ j ≤ t, n + 1 + j ∈ A ∨ n + j + k ∈ A) :
    n + 2 + k + t ≤ 3 * n + 1 := by
  let lo := A.filter (fun i => i < n + 1)
  let hi := A.filter (fun i => ¬i < n + 1)
  have split : lo.card + hi.card = A.card :=
    card_filter_add_card_filter_not (fun i => i < n + 1)
  have small : (range (k - 1)).card ≤ lo.card := by
    apply card_le_card
    intro i hi'
    have h := mem_range.mp hi'
    exact mem_filter.mpr ⟨inside i h, by omega⟩
  let J := range (t + 1)
  let P := fun j => n + 1 + j ∈ A
  have parts : (J.filter P).card + (J.filter (fun j => ¬P j)).card = J.card :=
    card_filter_add_card_filter_not P
  have left : (J.filter P).card ≤ hi.card := by
    refine card_le_card_of_injOn (fun j => n + 1 + j) ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2, by change ¬ n + 1 + j < n + 1; omega⟩
    · intro i _ j _ h
      exact Nat.add_left_cancel h
  have right : (J.filter (fun j => ¬P j)).card ≤ hi.card := by
    refine card_le_card_of_injOn (fun j => n + j + k) ?_ ?_
    · intro j hj
      have h := mem_filter.mp hj
      have hjt : j < t + 1 := mem_range.mp h.1
      exact mem_filter.mpr ⟨(pairs j (by omega)).resolve_left h.2,
        by change ¬ n + j + k < n + 1; omega⟩
    · intro i _ j _ h
      exact Nat.add_left_cancel (Nat.add_right_cancel h)
  rw [card_range] at small
  have hJ : J.card = t + 1 := card_range _
  omega

/-- Apply the count to actual lower central activity. The two hypotheses
about activity still have to be obtained from the Lie ring argument. -/
theorem charge_generator {G : Type*} [Group G] [Finite G] {p n k t : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {S : Set G} (hS : SmallGenerators p n S)
    {x : G} (hx : x ∈ S) (hk : 2 ≤ k) (hkn : k ≤ n + 1)
    (inside : ∀ i < k - 1, Active x i)
    (pairs : ∀ j ≤ t, Active x (n + 1 + j) ∨ Active x (n + j + k)) :
    n + 2 + k + t ≤ 3 * n + 1 := by
  classical
  refine count_pairs _ n k t (activity_budget hp hG hS hx (n + 2 + k + t)) hk hkn ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), inside i hi⟩
  · intro j hj
    rcases pairs j hj with hl | hr
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), hl⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), hr⟩)

end Kourovka1531AUniformLinearBoundForClass
