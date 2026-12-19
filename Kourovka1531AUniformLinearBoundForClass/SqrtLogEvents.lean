/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogWalk

/-!
Events of the sqrt-log transport argument, stated on the
deterministic run `stAt` of `SqrtLogWalk`:

* `termEv st0 c v`: at some stage `i ∈ [6A, 8A]` the leaf `c` is not closed (`¬ InC`);
* `pathEv st0 c v`: on every stage `6A + j`, `j ≤ 2A`, the slot carries a surviving bracket
  `[U, [c, V_j]]` whose right weights `z j = V_j.weight` step down by `0` or by the stage
  weight `wAt (6A + j + 1)`;
* `chan inc z q`: the channel offset `z·[inc true] + q·[inc false]` of the path endpoint.

Core-only Lean 4, 0 sorry, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

section Events

variable {d : Nat} (L : GradedLieRing d) (n A : Nat)
  (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)

/-- Terminal event: some stage `i ∈ [6A, 8A]` does not close the leaf `c`. -/
def termEv (st0 : StageState L) (c : Fin d) (v : List Nat) : Prop :=
  ∃ i, 6 * A ≤ i ∧ i ≤ 8 * A ∧
    ¬ InC (stAt L n A hDegRank st0 v i).ctx (stAt L n A hDegRank st0 v i).U.content
      (Tree.leaf c)

/-- Path event: surviving brackets `[U, [c, V_j]]` on the stages `6A + j`, `j ≤ 2A`, whose
right weights step down by `0` or by the next stage weight. -/
def pathEv (st0 : StageState L) (c : Fin d) (v : List Nat) : Prop :=
  ∃ z : Nat → Nat,
    (∀ j, j ≤ 2 * A → ∃ U V : Tree d, V.weight = z j ∧
      pairAt (stAt L n A hDegRank st0 v (6 * A + j)).ctx
        (stAt L n A hDegRank st0 v (6 * A + j)).U.content U
        (Tree.node (Tree.leaf c) V)) ∧
    (∀ j, j < 2 * A →
      z j = z (j + 1) ∨ z j = z (j + 1) + wAt L n A hDegRank st0 v (6 * A + j + 1))

/-- Stage `0` of the run is the initial state. -/
theorem ev_stAt_zero (st0 : StageState L) (v : List Nat) :
    stAt L n A hDegRank st0 v 0 = st0 := by
  show runFrom L n A hDegRank st0 1 (v.take 0) = st0
  rw [List.take_zero]
  rfl

end Events

/-- Channel offset of a path endpoint: `z` counts on the `true` side, `q` on the `false`
side. -/
def chan (inc : Bool → Bool) (z q : Nat) : Nat :=
  (if inc true then z else 0) + (if inc false then q else 0)

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
