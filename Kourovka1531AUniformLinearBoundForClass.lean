/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.Spec
public import Kourovka1531AUniformLinearBoundForClass.Basic
public import Kourovka1531AUniformLinearBoundForClass.Activity
public import Kourovka1531AUniformLinearBoundForClass.Alternating
public import Kourovka1531AUniformLinearBoundForClass.Charging
public import Kourovka1531AUniformLinearBoundForClass.Depth
public import Kourovka1531AUniformLinearBoundForClass.Reuse
public import Kourovka1531AUniformLinearBoundForClass.Charge
public import Kourovka1531AUniformLinearBoundForClass.PGroupBridge
public import Kourovka1531AUniformLinearBoundForClass.ThreeHalvesLie
public import Kourovka1531AUniformLinearBoundForClass.NearLinearLie
public import Kourovka1531AUniformLinearBoundForClass.RecordsLie
public import Kourovka1531AUniformLinearBoundForClass.SubexpLie
public import Kourovka1531AUniformLinearBoundForClass.SubexpFiveLie
public import Kourovka1531AUniformLinearBoundForClass.PGroupBounds
public import Kourovka1531AUniformLinearBoundForClass.PGroupSqrtLog
public import Kourovka1531AUniformLinearBoundForClass.QuarterSquare

/-!
# Uniform Sub-Quadratic Nilpotency Class Bounds from Generator Breadth (Kourovka 15.31)

Root library module re-exporting the frozen specification (`SmallGenerators`),
the group-to-graded-Lie-ring bridge (`PGroupBridge`), the combinatorial and
root-game modules (`Depth`, `Reuse`, `Charge`), and all seven unconditional
end-to-end finite `p`-group class bounds matching `Challenge.lean` and
`comparator.json`. Partial progress toward Kourovka Problem 15.31; the uniform
linear bound question remains open.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass

/-- End-to-end finite `p`-group `3/2` class bound: `(Group.nilpotencyClass G) ^ 2 ≤ 1024 * n ^ 3`. -/
theorem pgroup_three_halves {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    (Group.nilpotencyClass G) ^ 2 ≤ 1024 * n ^ 3 :=
  PGroupBounds.pgroup_three_halves hp hn G hG S hS

/-- End-to-end finite `p`-group near-linear class bound (`c ≤ C_ε n^(1 + ε)` integer form). -/
theorem pgroup_near_linear {p n A : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hn : 1 ≤ n)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    let h := 2 * A
    let K := h ^ A
    (Group.nilpotencyClass G) ^ h ≤ (12 * K * K * 2 ^ K * (K + 1)) ^ h * A * n ^ (h + 4) :=
  PGroupBounds.pgroup_near_linear hp hA hn G hG S hS

/-- End-to-end finite `p`-group `n exp(O(log n / log log n))` class bound (integer form). -/
theorem pgroup_records {p n A : ℕ} (hp : p.Prime) (hA : 1 ≤ A) (hn : 1 ≤ n)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    let K := 4 ^ A
    (Group.nilpotencyClass G) ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3) :=
  PGroupBounds.pgroup_records hp hA hn G hG S hS

/-- End-to-end finite `p`-group stretched-exponential class bound:
`Group.nilpotencyClass G < n * 2 ^ (6 * A ^ 2)` for `2 * n ≤ 2 ^ (A ^ 3)`. -/
theorem pgroup_subexp_two_thirds {p n A : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    Group.nilpotencyClass G < n * 2 ^ (6 * A ^ 2) :=
  PGroupBounds.pgroup_subexp_two_thirds hp hn hA h2n G hG S hS

/-- End-to-end finite `p`-group sharpened stretched-exponential class bound:
`Group.nilpotencyClass G < n * 2 ^ (5 * A ^ 2)` for `2 * n ≤ 2 ^ (A ^ 3)`. -/
theorem pgroup_subexp_five {p n A : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    Group.nilpotencyClass G < n * 2 ^ (5 * A ^ 2) :=
  PGroupBounds.pgroup_subexp_five hp hn hA h2n G hG S hS

/-- End-to-end finite `p`-group `exp(O(√(log n)))`-type class bound:
`Group.nilpotencyClass G < n * 2 ^ (19 * A)` for `A ≥ 8`, `2 * n ≤ 2 ^ (A ^ 2)`. -/
theorem pgroup_sqrtlog {p n A : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hA : 8 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 2))
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    Group.nilpotencyClass G < n * 2 ^ (19 * A) :=
  PGroupBounds.pgroup_sqrtlog hp hn hA h2n G hG S hS

/-- End-to-end finite `p`-group quarter-square class bound:
`4 * Group.nilpotencyClass G ≤ (n + 2) ^ 2`. -/
theorem pgroup_quarter_square {p n : ℕ} (hp : p.Prime)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    4 * Group.nilpotencyClass G ≤ (n + 2) ^ 2 :=
  QuarterSquare.pgroup_quarter_square hp G hG S hS

end Kourovka1531AUniformLinearBoundForClass
