/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.GroupTheory.Nilpotent

/-! Kourovka 15.31. Index zero of Mathlib's lower central series is the
whole group. A class bound b means the term at index b is trivial. -/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass

/-- Only members of the chosen generating set cost breadth. -/
def SmallGenerators {G : Type*} [Group G] (p n : ℕ) (S : Set G) : Prop :=
  Subgroup.closure S = ⊤ ∧ ∀ x ∈ S, (Subgroup.centralizer {x}).index ≤ p ^ n

/-- The unrestricted question. The slope precedes every group parameter. -/
def UniformBound : Prop :=
  ∃ C : ℕ, ∀ (p n : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → ∀ S : Set G, SmallGenerators p n S →
      (⊤ : Subgroup G).lowerCentralSeries (C * n + 1) = ⊥

/-- Separate restricted target for the sliding argument. -/
def DerivedThreeBound : Prop :=
  ∀ (p n : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → derivedSeries G 3 = ⊥ → ∀ S : Set G, SmallGenerators p n S →
      (⊤ : Subgroup G).lowerCentralSeries (3 * n + 1) = ⊥

end Kourovka1531AUniformLinearBoundForClass
