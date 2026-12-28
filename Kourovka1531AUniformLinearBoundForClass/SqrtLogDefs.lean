/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.RecordsLie
public import Kourovka1531AUniformLinearBoundForClass.SubexpLie

/-!
# Shared definitions for the sqrt-log transport formalization (c < n 2^(19A))

Cutoffs, forest-action step, tree-level stabilizer, and endpoint predicates
for the transport and per-block local-charging proof.

Core-only (no Mathlib). Every other `SqrtLog*` module except the self-contained
`SqrtLogLocal` and `SqrtLogTransport` imports this file, directly or through another
module, so that the cutoffs, the tree-level stabilizer and the endpoint predicates
are one definition each.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## Cutoffs -/

/-- Pascal binomial coefficient (core Lean has no `Nat.choose`). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => binom m k + binom m (k + 1)

/-- `D_i = n 2^(i-1)`, the branching at depth `i`. -/
abbrev dD (n i : Nat) : Nat := SubexpLie.schD n i

/-- `H₀ = A D_u` with `u = 8A`. -/
def hH (n A : Nat) : Nat := A * dD n (8 * A)

/-- `P(i,e) = (H₀+2n) binom(u−i+A−e, A−e) − 2n` with `u = 8A`. -/
def sP (n A i e : Nat) : Nat :=
  (hH n A + 2 * n) * binom (8 * A - i + A - e) (A - e) - 2 * n

/-- `c₀ = 2u P(1,1)` with `u = 8A`. -/
def c0 (n A : Nat) : Nat := 2 * (8 * A) * sP n A 1 1

/-! ## Trees, the stabilizer and pairs -/

/-- Right-nested tree `[b₁,[b₂,…,[b_m,y]]]` (`Transport.right` of `SqrtLogTransport.lean` at `br = node`). -/
def treeRight {d : Nat} : List (Tree d) → Tree d → Tree d
  | [], y => y
  | b :: bs, y => Tree.node b (treeRight bs y)

/-- Tree-level stabilizer `C = {t : F([X,t]) = 0 for every tree X of complementary content}`
for a slot functional `F` with slot content `γ`. -/
def InC {d : Nat} {L : GradedLieRing d} (F : LinearCtx L) (γ : Content d) (t : Tree d) : Prop :=
  ∀ X : Tree d, cAdd X.content t.content = γ → F.fn (L.br (X.eval L) (t.eval L)) = L.zero

/-- A surviving bracket `[x,y]` on exactly the slot content. -/
def pairAt {d : Nat} {L : GradedLieRing d} (F : LinearCtx L) (γ : Content d) (x y : Tree d) : Prop :=
  cAdd x.content y.content = γ ∧ F.fn (L.br (x.eval L) (y.eval L)) ≠ L.zero

/-- Number of slot marks whose label is unselected. -/
def unselCount {d : Nat} (sel : Fin d → Bool) (γ : Content d) : Nat :=
  ((List.finRange d).map fun c => if sel c then 0 else γ c).sum

/-! ## Endpoint predicates -/

/-- Number of entries of `T` (with multiplicity) in `[a,b]`. -/
def cnt (T : List Nat) (a b : Nat) : Nat :=
  (T.filter fun t => decide (a ≤ t ∧ t ≤ b)).length

/-- `a` is the left endpoint of an interval `I=[a,b]` with `|I| ≤ Q |I ∩ T|`. -/
def isLeftEnd (Q : Nat) (T : List Nat) (a : Nat) : Prop :=
  ∃ b, a ≤ b ∧ b + 1 - a ≤ Q * cnt T a b

/-- `b` is the right endpoint of an interval `I=[a,b]` with `|I| ≤ Q |I ∩ T|`. -/
def isRightEnd (Q : Nat) (T : List Nat) (b : Nat) : Prop :=
  ∃ a, a ≤ b ∧ b + 1 - a ≤ Q * cnt T a b

/-- Every duplicate-free list of points satisfying `P` has length at most `K`. -/
def Sparse (P : Nat → Prop) (K : Nat) : Prop :=
  ∀ ps : List Nat, ps.Nodup → (∀ p ∈ ps, P p) → ps.length ≤ K

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
