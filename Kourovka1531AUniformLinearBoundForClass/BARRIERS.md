# Formalization Scope and Open Boundaries (`Kourovka1531AUniformLinearBoundForClass`)

## What Is Proved in Lean 4
All seven end-to-end finite `p`-group nilpotency class bounds in `Challenge.lean` / `Solution.lean` /
`comparator.json` are proved unconditionally in standalone pure-kernel Lean 4 + Mathlib (`v4.35.0`)
with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]` only:

1. `Kourovka1531AUniformLinearBoundForClass.pgroup_three_halves`: `c^2 <= 1024 n^3` for `n >= 1`
2. `Kourovka1531AUniformLinearBoundForClass.pgroup_near_linear`: exact integer `c^(2A) <= (12 K^2 2^K (K + 1))^(2A) A n^(2A + 4)` for `n >= 1`, `A >= 1` (`K = (2A)^A`)
3. `Kourovka1531AUniformLinearBoundForClass.pgroup_records`: exact integer `c^A <= (12 A K^2 (K + 1) 2^K)^A n^(A + 3)` for `n >= 1`, `A >= 1` (`K = 4^A`)
4. `Kourovka1531AUniformLinearBoundForClass.pgroup_subexp_two_thirds`: `c < n * 2^(6 A^2)` for `n >= 1`, `A >= 1`, `2n <= 2^(A^3)`
5. `Kourovka1531AUniformLinearBoundForClass.pgroup_subexp_five`: `c < n * 2^(5 A^2)` for `n >= 1`, `A >= 1`, `2n <= 2^(A^3)`
6. `Kourovka1531AUniformLinearBoundForClass.pgroup_sqrtlog`: `c < n * 2^(19 A)` for `n >= 1`, `A >= 8`, `2n <= 2^(A^2)` (headline bound)
7. `Kourovka1531AUniformLinearBoundForClass.pgroup_quarter_square`: `4 * c <= (n + 2)^2` for every `n : ℕ` (improving on Mann's `n^2 - n + 1` for every `n >= 3`)

Auxiliary library modules (`Activity`, `Alternating`, `Charging`, `Depth`, `Reuse`, `Charge`, and
`SqrtLogDefs` through `SqrtLogLie`) and concrete finite `p`-group witnesses (`C_3`, `D_8`, `D_16`,
and the non-abelian odd-prime Heisenberg group `H27` of order 27 in `Sanity.lean`) are checked in
the same pure-kernel build.

## Open Problem, Crossover, and Out-of-Scope Items
- **Partial result; Kourovka 15.31 (`UniformBound`) remains open:** None of the theorems in this
  package answers Kourovka Problem 15.31 or proves a uniform linear bound `c <= C n + 1`.
- **Crossover against the quadratic baseline (`n = 2^380`):** Because `pgroup_sqrtlog` requires
  `n >= 1`, `A >= 8`, and `2n <= 2^(A^2)` and gives the strict inequality `c < n * 2^(19 A)`, beating `n^2 + 1`
  holds once `2^(19 A) <= n <= 2^(A^2 - 1)` (first satisfied at `A = 20`, `n >= 2^380`, and against
  Mann's `n^2 - n + 1` for `n >= 2` starting at `n = 2^380 + 1`); below `n = 2^380`, the bound is
  weaker than `n^2 + 1`.
- **Lean vs. prose internal constants:** Inside the `pgroup_sqrtlog` proof, `SqrtLog.term_count`
  (in `SqrtLogTerm.lean`) uses terminal density `2^(5 - 4A)` (coarser than the prose `2^(5 - 5A)`),
  `SqrtLog.forest_bound` (in `SqrtLogForest.lean`) proves `|bs| <= 2 D_0 s` (coarser than the pivoted
  bound `k <= 1 + (2s - 3) D_0`), and `SqrtLogLocal` / `SqrtLogPath` uses disjoint-triple local billing
  (`32^floor(2A/3)` prescriptions) rather than global backward charging, while achieving the same final
  inequality `c < n * 2^(19 A)`.
- **Statements outside Lean:** The finite-dimensional Lie-algebra-over-a-field theorem and asymptotic
  statements such as `c <= n exp(O(sqrt(log n)))` in the companion write-up are outside Lean (Lean
  proves the explicit integer finite `p`-group bounds and the content-graded alternating Lie-ring
  bounds on `GradedLieRing d`).
- **Literature read depth:** Vaughan-Lee and Wiegold (1983), Warren and Wiegold (1999), and Mann (2001)
  are cited from publisher synopses and zbMATH records (full texts unread); Mann (1999) and Kourovka
  Notebook v51 (Problem 15.31) were read firsthand.
