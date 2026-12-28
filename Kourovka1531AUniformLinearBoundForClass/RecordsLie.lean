/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
End-to-end pure-kernel Lean 4 formalization of the records-based Lie class bound and
content multiplicity bound (`m_i + d - 2 <= n`, which together with the long-word hypothesis `2 * n < word.length` yields `3 <= d < n`):

  For every integer A >= 1, K = 4 ^ A = 2 ^ (2 * A), n >= 1, and every
  Z_{>=0}^d-graded alternating Lie ring L (valid over any field of any
  characteristic including char 2, and over Z) with per-generator active
  output bounds |H_b| <= n and a nonzero left-normed word of length c using
  all d generators:
      c ^ A <= (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3)
  (the exact integer form of c <= 12 * A * K^2 * (K + 1) * 2^K * n^(1 + 3/A),
  giving c <= n * exp(O(log n / log log n)) when optimizing A).

  Also proves the degree-budget form `records_lie_deg` requiring only
  per-generator ordinary active-degree budgets |T_b| <= n and d <= n.

Standalone zero-import Lean 4, 0 sorry, 0 native_decide, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## 1. Content vectors, Graded Lie Ring, Bracket Trees, and Linear Contexts -/

abbrev Content (d : Nat) := Fin d → Nat

def cZero (d : Nat) : Content d := fun _ => 0

def cUnit {d : Nat} (b : Fin d) : Content d :=
  fun i => if i = b then 1 else 0

def cAdd {d : Nat} (α β : Content d) : Content d :=
  fun i => α i + β i

def cSub {d : Nat} (α β : Content d) : Content d :=
  fun i => α i - β i

def cDeg {d : Nat} (α : Content d) : Nat :=
  ((List.finRange d).map α).sum

def cLe {d : Nat} (α β : Content d) : Prop :=
  ∀ i, α i ≤ β i

def wordContent {d : Nat} : List (Fin d) → Content d
  | [] => cZero d
  | b :: bs => cAdd (cUnit b) (wordContent bs)

theorem cAdd_assoc {d : Nat} (α β γ : Content d) :
    cAdd (cAdd α β) γ = cAdd α (cAdd β γ) := by
  funext i; simp [cAdd]; omega

theorem cAdd_comm {d : Nat} (α β : Content d) :
    cAdd α β = cAdd β α := by
  funext i; simp [cAdd]; omega

theorem cAdd_zero_left {d : Nat} (α : Content d) :
    cAdd (cZero d) α = α := by
  funext i; simp [cAdd, cZero]

theorem cAdd_zero_right {d : Nat} (α : Content d) :
    cAdd α (cZero d) = α := by
  funext i; simp [cAdd, cZero]

theorem cSub_add_cancel {d : Nat} (α β : Content d) :
    cSub (cAdd α β) β = α := by
  funext i; simp [cSub, cAdd]

theorem cDeg_zero (d : Nat) : cDeg (cZero d) = 0 := by
  unfold cDeg cZero
  have h : ∀ (L : List (Fin d)), (L.map (fun _ => (0 : Nat))).sum = 0 := by
    intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]
  exact h (List.finRange d)

theorem cDeg_add {d : Nat} (α β : Content d) :
    cDeg (cAdd α β) = cDeg α + cDeg β := by
  unfold cDeg cAdd
  have h : ∀ (L : List (Fin d)),
      (L.map (fun i => α i + β i)).sum = (L.map α).sum + (L.map β).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  exact h (List.finRange d)

theorem cDeg_unit {d : Nat} (b : Fin d) : cDeg (cUnit b) = 1 := by
  unfold cDeg cUnit
  have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
  have hmem : b ∈ List.finRange d := List.mem_finRange b
  have hgen : ∀ (L : List (Fin d)), L.Nodup →
      (L.map (fun i => if i = b then (1 : Nat) else 0)).sum =
      if b ∈ L then 1 else 0 := by
    intro L hnd
    induction L with
    | nil => simp
    | cons x xs ih =>
      have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
      have ih' := ih hxs
      by_cases hxb : x = b
      · subst hxb; simp [hxnot, ih']
      · have hne : b ≠ x := fun h => hxb h.symm
        simp [hxb, hne, ih']
  rw [hgen _ hnodup]
  simp [hmem]

theorem cDeg_wordContent {d : Nat} (w : List (Fin d)) :
    cDeg (wordContent w) = w.length := by
  induction w with
  | nil => simp [wordContent, cDeg_zero]
  | cons b bs ih =>
    simp [wordContent, cDeg_add, cDeg_unit, ih]
    omega

theorem wordContent_append {d : Nat} (w1 w2 : List (Fin d)) :
    wordContent (w1 ++ w2) = cAdd (wordContent w1) (wordContent w2) := by
  induction w1 with
  | nil => simp [wordContent, cAdd_zero_left]
  | cons b bs ih => simp [wordContent, ih, cAdd_assoc]

theorem wordContent_count {d : Nat} (w : List (Fin d)) (b : Fin d) :
    wordContent w b = (w.filter (fun x => decide (x = b))).length := by
  induction w with
  | nil => simp [wordContent, cZero]
  | cons x xs ih =>
    by_cases h : x = b
    · subst h; simp [wordContent, cAdd, cUnit, ih]; omega
    · have hne : b ≠ x := fun e => h e.symm
      simp [wordContent, cAdd, cUnit, h, hne, ih]

theorem mem_iff_wordContent_pos {d : Nat} (w : List (Fin d)) (b : Fin d) :
    b ∈ w ↔ 1 ≤ wordContent w b := by
  rw [wordContent_count]
  constructor
  · intro hb
    have hmem : b ∈ w.filter (fun x => decide (x = b)) :=
      List.mem_filter.mpr ⟨hb, by simp⟩
    exact List.length_pos_of_mem hmem
  · intro hpos
    cases hf : w.filter (fun x => decide (x = b)) with
    | nil => rw [hf] at hpos; simp at hpos
    | cons y ys =>
      have hy : y ∈ w.filter (fun x => decide (x = b)) := by rw [hf]; simp
      have ⟨hyw, hyb⟩ := List.mem_filter.mp hy
      have : y = b := of_decide_eq_true hyb
      exact this ▸ hyw

/-- Alternating Lie ring with `d` distinguished elements `gen b` and, for each content
    `α`, an additive subgroup `hasContent α`. The bracket adds contents. The distinguished
    elements need not generate the ring, and no direct sum decomposition is required. -/
structure GradedLieRing (d : Nat) where
  A : Type
  zero : A
  add : A → A → A
  neg : A → A
  br : A → A → A
  gen : Fin d → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  br_add_left : ∀ x y z, br (add x y) z = add (br x z) (br y z)
  br_add_right : ∀ x y z, br x (add y z) = add (br x y) (br x z)
  br_zero_left : ∀ x, br zero x = zero
  br_zero_right : ∀ x, br x zero = zero
  br_neg_left : ∀ x y, br (neg x) y = neg (br x y)
  br_neg_right : ∀ x y, br x (neg y) = neg (br x y)
  br_self : ∀ x, br x x = zero
  jacobi : ∀ x y z, br x (br y z) = add (br (br x y) z) (neg (br (br x z) y))
  hasContent : Content d → A → Prop
  hasContent_zero : ∀ α, hasContent α zero
  hasContent_add : ∀ α x y, hasContent α x → hasContent α y → hasContent α (add x y)
  hasContent_neg : ∀ α x, hasContent α x → hasContent α (neg x)
  hasContent_gen : ∀ b, hasContent (cUnit b) (gen b)
  hasContent_br : ∀ α β x y, hasContent α x → hasContent β y →
    hasContent (cAdd α β) (br x y)

namespace GradedLieRing

variable {d : Nat} (L : GradedLieRing d)

theorem add_zero (x : L.A) : L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

theorem neg_add (x : L.A) : L.add (L.neg x) x = L.zero := by
  rw [L.add_comm, L.add_neg]

theorem neg_zero : L.neg L.zero = L.zero := by
  have h := L.zero_add (L.neg L.zero)
  rw [L.add_neg] at h
  exact h.symm

theorem br_antisym (x y : L.A) : L.br x y = L.neg (L.br y x) := by
  have h0 : L.br (L.add x y) (L.add x y) = L.zero := L.br_self _
  rw [L.br_add_left, L.br_add_right, L.br_add_right, L.br_self, L.br_self,
      L.zero_add, L.add_zero] at h0
  have h1 : L.add (L.add (L.br x y) (L.br y x)) (L.neg (L.br y x)) =
      L.add L.zero (L.neg (L.br y x)) := congrArg (fun u => L.add u (L.neg (L.br y x))) h0
  rw [L.add_assoc, L.add_neg, L.add_zero, L.zero_add] at h1
  exact h1

theorem add_ne_zero_elim {x y : L.A} (h : L.add x y ≠ L.zero) :
    x ≠ L.zero ∨ y ≠ L.zero := by
  by_cases hx : x = L.zero
  · right; intro hy; apply h; rw [hx, hy, L.zero_add]
  · left; exact hx

theorem neg_ne_zero {x : L.A} (h : L.neg x ≠ L.zero) : x ≠ L.zero := by
  intro hx; apply h; rw [hx, L.neg_zero]

/-- Active output content of generator b: α ∈ H_b iff 1 ≤ α b and [A_{α - e_b}, gen b] ≠ 0. -/
def ActiveOutput (b : Fin d) (α : Content d) : Prop :=
  ∃ x : L.A, L.hasContent (cSub α (cUnit b)) x ∧ 1 ≤ α b ∧ L.br x (L.gen b) ≠ L.zero

/-- Active ordinary output degree of generator b: deg ∈ T_b. -/
def ActiveDeg (b : Fin d) (deg : Nat) : Prop :=
  ∃ α : Content d, L.ActiveOutput b α ∧ cDeg α = deg

theorem activeOutput_of_br {b : Fin d} {γ : Content d} {x : L.A}
    (hx : L.hasContent γ x) (hnz : L.br x (L.gen b) ≠ L.zero) :
    L.ActiveOutput b (cAdd γ (cUnit b)) := by
  refine ⟨x, ?_, ?_, hnz⟩
  · rw [cSub_add_cancel]; exact hx
  · simp [cAdd, cUnit]

theorem activeDeg_of_br {b : Fin d} {γ : Content d} {x : L.A}
    (hx : L.hasContent γ x) (hnz : L.br x (L.gen b) ≠ L.zero) :
    L.ActiveDeg b (cDeg γ + 1) := by
  refine ⟨cAdd γ (cUnit b), L.activeOutput_of_br hx hnz, ?_⟩
  rw [cDeg_add, cDeg_unit]

end GradedLieRing

/-- Additive outer evaluation context E : L.A -> L.A. -/
structure LinearCtx {d : Nat} (L : GradedLieRing d) where
  fn : L.A → L.A
  hadd : ∀ x y, fn (L.add x y) = L.add (fn x) (fn y)
  hneg : ∀ x, fn (L.neg x) = L.neg (fn x)

namespace LinearCtx

def id {d : Nat} (L : GradedLieRing d) : LinearCtx L where
  fn := fun x => x
  hadd := fun _ _ => rfl
  hneg := fun _ => rfl

def compBrRight {d : Nat} {L : GradedLieRing d} (E : LinearCtx L) (C : L.A) : LinearCtx L where
  fn := fun x => E.fn (L.br C x)
  hadd := fun x y => by rw [L.br_add_right, E.hadd]
  hneg := fun x => by rw [L.br_neg_right, E.hneg]

def compBrLeft {d : Nat} {L : GradedLieRing d} (E : LinearCtx L) (C : L.A) : LinearCtx L where
  fn := fun x => E.fn (L.br x C)
  hadd := fun x y => by rw [L.br_add_left, E.hadd]
  hneg := fun x => by rw [L.br_neg_left, E.hneg]

theorem map_zero {d : Nat} {L : GradedLieRing d} (E : LinearCtx L) : E.fn L.zero = L.zero := by
  have h1 : E.fn (L.add L.zero L.zero) = L.add (E.fn L.zero) (E.fn L.zero) := E.hadd L.zero L.zero
  rw [L.zero_add] at h1
  have h2 := congrArg (fun u => L.add u (L.neg (E.fn L.zero))) h1
  rw [L.add_assoc, L.add_neg, L.add_zero] at h2
  exact h2.symm

theorem ne_zero_arg {d : Nat} {L : GradedLieRing d} (E : LinearCtx L) {x : L.A}
    (h : E.fn x ≠ L.zero) : x ≠ L.zero := by
  intro hx; apply h; rw [hx, E.map_zero]

end LinearCtx

/-- Binary bracket trees over Fin d. -/
inductive Tree (d : Nat) where
  | leaf : Fin d → Tree d
  | node : Tree d → Tree d → Tree d

namespace Tree

def weight {d : Nat} : Tree d → Nat
  | leaf _ => 1
  | node t1 t2 => t1.weight + t2.weight

theorem weight_pos {d : Nat} (t : Tree d) : 1 ≤ t.weight := by
  induction t with
  | leaf _ => simp [weight]
  | node _ _ ih1 ih2 => simp [weight]; omega

def content {d : Nat} : Tree d → Content d
  | leaf b => cUnit b
  | node t1 t2 => cAdd t1.content t2.content

theorem cDeg_content {d : Nat} (t : Tree d) : cDeg t.content = t.weight := by
  induction t with
  | leaf b => simp [content, weight, cDeg_unit]
  | node t1 t2 ih1 ih2 => simp [content, weight, cDeg_add, ih1, ih2]

def eval {d : Nat} (L : GradedLieRing d) : Tree d → L.A
  | leaf b => L.gen b
  | node t1 t2 => L.br (t1.eval L) (t2.eval L)

theorem eval_hasContent {d : Nat} (L : GradedLieRing d) (t : Tree d) :
    L.hasContent t.content (t.eval L) := by
  induction t with
  | leaf b => exact L.hasContent_gen b
  | node t1 t2 ih1 ih2 => exact L.hasContent_br _ _ _ _ ih1 ih2

def combFrom {d : Nat} (acc : Tree d) : List (Fin d) → Tree d
  | [] => acc
  | b :: bs => combFrom (node acc (leaf b)) bs

theorem combFrom_append {d : Nat} (acc : Tree d) (w1 w2 : List (Fin d)) :
    combFrom acc (w1 ++ w2) = combFrom (combFrom acc w1) w2 := by
  induction w1 generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih (node acc (leaf b))

theorem combFrom_weight {d : Nat} (acc : Tree d) (w : List (Fin d)) :
    (combFrom acc w).weight = acc.weight + w.length := by
  induction w generalizing acc with
  | nil => simp [combFrom]
  | cons b bs ih => simp [combFrom, ih, weight]; omega

theorem combFrom_content {d : Nat} (acc : Tree d) (w : List (Fin d)) :
    (combFrom acc w).content = cAdd acc.content (wordContent w) := by
  induction w generalizing acc with
  | nil => simp [combFrom, wordContent, cAdd_zero_right]
  | cons b bs ih => simp [combFrom, ih, content, wordContent, cAdd_assoc]

end Tree

def fsContent {d : Nat} : List (Tree d) → Content d
  | [] => cZero d
  | t :: ts => cAdd t.content (fsContent ts)

theorem fsContent_append {d : Nat} (f1 f2 : List (Tree d)) :
    fsContent (f1 ++ f2) = cAdd (fsContent f1) (fsContent f2) := by
  induction f1 with
  | nil => simp [fsContent, cAdd_zero_left]
  | cons t ts ih => simp [fsContent, ih, cAdd_assoc]

theorem fsContent_leaves {d : Nat} (w : List (Fin d)) :
    fsContent (w.map Tree.leaf) = wordContent w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [fsContent, wordContent, Tree.content, ih]

def actFactors {d : Nat} (L : GradedLieRing d) (P : L.A) (fs : List (Tree d)) : L.A :=
  fs.foldl (fun acc t => L.br acc (t.eval L)) P

def actLetters {d : Nat} (L : GradedLieRing d) (P : L.A) (S : List (Fin d)) : L.A :=
  S.foldl (fun acc b => L.br acc (L.gen b)) P

theorem actFactors_cons {d : Nat} (L : GradedLieRing d) (P : L.A) (t : Tree d) (fs : List (Tree d)) :
    actFactors L P (t :: fs) = actFactors L (L.br P (t.eval L)) fs := rfl

theorem actLetters_cons {d : Nat} (L : GradedLieRing d) (P : L.A) (b : Fin d) (S : List (Fin d)) :
    actLetters L P (b :: S) = actLetters L (L.br P (L.gen b)) S := rfl

theorem actFactors_append {d : Nat} (L : GradedLieRing d) (P : L.A) (f1 f2 : List (Tree d)) :
    actFactors L P (f1 ++ f2) = actFactors L (actFactors L P f1) f2 := by
  simp [actFactors, List.foldl_append]

theorem actLetters_append {d : Nat} (L : GradedLieRing d) (P : L.A) (s1 s2 : List (Fin d)) :
    actLetters L P (s1 ++ s2) = actLetters L (actLetters L P s1) s2 := by
  simp [actLetters, List.foldl_append]

theorem actFactors_leaves {d : Nat} (L : GradedLieRing d) (P : L.A) (w : List (Fin d)) :
    actFactors L P (w.map Tree.leaf) = actLetters L P w := by
  induction w generalizing P with
  | nil => rfl
  | cons b bs ih => exact ih (L.br P (L.gen b))

theorem actFactors_zero {d : Nat} (L : GradedLieRing d) (fs : List (Tree d)) :
    actFactors L L.zero fs = L.zero := by
  induction fs with
  | nil => rfl
  | cons t ts ih => simp [actFactors, L.br_zero_left]; exact ih

theorem actFactors_add {d : Nat} (L : GradedLieRing d) (x y : L.A) (fs : List (Tree d)) :
    actFactors L (L.add x y) fs = L.add (actFactors L x fs) (actFactors L y fs) := by
  induction fs generalizing x y with
  | nil => rfl
  | cons t ts ih => simp [actFactors, L.br_add_left]; exact ih _ _

theorem actFactors_neg {d : Nat} (L : GradedLieRing d) (x : L.A) (fs : List (Tree d)) :
    actFactors L (L.neg x) fs = L.neg (actFactors L x fs) := by
  induction fs generalizing x with
  | nil => rfl
  | cons t ts ih => simp [actFactors, L.br_neg_left]; exact ih _

theorem actLetters_zero {d : Nat} (L : GradedLieRing d) (S : List (Fin d)) :
    actLetters L L.zero S = L.zero := by
  rw [← actFactors_leaves]; exact actFactors_zero L _

theorem actLetters_add {d : Nat} (L : GradedLieRing d) (x y : L.A) (S : List (Fin d)) :
    actLetters L (L.add x y) S = L.add (actLetters L x S) (actLetters L y S) := by
  rw [← actFactors_leaves, ← actFactors_leaves, ← actFactors_leaves]
  exact actFactors_add L x y _

theorem actLetters_neg {d : Nat} (L : GradedLieRing d) (x : L.A) (S : List (Fin d)) :
    actLetters L (L.neg x) S = L.neg (actLetters L x S) := by
  rw [← actFactors_leaves, ← actFactors_leaves]
  exact actFactors_neg L x _

theorem actFactors_hasContent {d : Nat} (L : GradedLieRing d)
    {α : Content d} {P : L.A} (hP : L.hasContent α P) (fs : List (Tree d)) :
    L.hasContent (cAdd α (fsContent fs)) (actFactors L P fs) := by
  induction fs generalizing α P with
  | nil => simpa [actFactors, fsContent, cAdd_zero_right] using hP
  | cons t ts ih =>
    have h1 := L.hasContent_br _ _ _ _ hP (t.eval_hasContent L)
    have h2 := ih h1
    simpa [actFactors, fsContent, cAdd_assoc] using h2

theorem actLetters_hasContent {d : Nat} (L : GradedLieRing d)
    {α : Content d} {P : L.A} (hP : L.hasContent α P) (S : List (Fin d)) :
    L.hasContent (cAdd α (wordContent S)) (actLetters L P S) := by
  rw [← actFactors_leaves, ← fsContent_leaves]
  exact actFactors_hasContent L hP _

theorem actLetters_prefix_ne_zero {d : Nat} (L : GradedLieRing d)
    {P : L.A} {S : List (Fin d)} (h : actLetters L P S ≠ L.zero) : P ≠ L.zero := by
  intro hP; apply h; rw [hP, actLetters_zero]

def LinearCtx.compLetters {d : Nat} {L : GradedLieRing d} (E : LinearCtx L) (S : List (Fin d)) :
    LinearCtx L where
  fn := fun x => E.fn (actLetters L x S)
  hadd := fun x y => by rw [actLetters_add, E.hadd]
  hneg := fun x => by rw [actLetters_neg, E.hneg]

def evalWord {d : Nat} (L : GradedLieRing d) : List (Fin d) → L.A
  | [] => L.zero
  | b :: bs => actLetters L (L.gen b) bs

theorem evalWord_hasContent {d : Nat} (L : GradedLieRing d) (w : List (Fin d)) :
    L.hasContent (wordContent w) (evalWord L w) := by
  cases w with
  | nil => exact L.hasContent_zero _
  | cons b bs => exact actLetters_hasContent L (L.hasContent_gen b) bs

theorem combFrom_eval_eq_actLetters {d : Nat} (L : GradedLieRing d) (acc : Tree d) (w : List (Fin d)) :
    (Tree.combFrom acc w).eval L = actLetters L (acc.eval L) w := by
  induction w generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih (Tree.node acc (Tree.leaf b))

theorem evalWord_combFrom {d : Nat} (L : GradedLieRing d) (b0 : Fin d) (bs : List (Fin d)) :
    (Tree.combFrom (Tree.leaf b0) bs).eval L = evalWord L (b0 :: bs) :=
  combFrom_eval_eq_actLetters L (Tree.leaf b0) bs

/-! ## 2. Linear-context expansion, sliding, and N <= 2*n bound -/

theorem expand_tree_to_letters_ctx {d : Nat} (L : GradedLieRing d) (E : LinearCtx L) (t : Tree d) :
    ∀ (P : L.A) (post : List (Tree d)),
      E.fn (actFactors L (L.br P (t.eval L)) post) ≠ L.zero →
      ∃ w : List (Fin d), wordContent w = t.content ∧
        E.fn (actFactors L (actLetters L P w) post) ≠ L.zero := by
  induction t with
  | leaf b =>
    intro P post hnz
    exact ⟨[b], by simp [wordContent, Tree.content, cAdd_zero_right], hnz⟩
  | node t1 t2 ih1 ih2 =>
    intro P post hnz
    have hjac : L.br P (L.br (t1.eval L) (t2.eval L)) =
        L.add (L.br (L.br P (t1.eval L)) (t2.eval L))
              (L.neg (L.br (L.br P (t2.eval L)) (t1.eval L))) := L.jacobi _ _ _
    simp only [Tree.eval] at hnz
    rw [hjac, actFactors_add, actFactors_neg, E.hadd, E.hneg] at hnz
    rcases L.add_ne_zero_elim hnz with h1 | h2
    · obtain ⟨w1, hw1, hnz1⟩ := ih1 P (t2 :: post) h1
      obtain ⟨w2, hw2, hnz2⟩ := ih2 (actLetters L P w1) post hnz1
      refine ⟨w1 ++ w2, ?_, ?_⟩
      · rw [wordContent_append, hw1, hw2]; rfl
      · rw [actLetters_append]; exact hnz2
    · have h2' := L.neg_ne_zero h2
      obtain ⟨w2, hw2, hnz2⟩ := ih2 P (t1 :: post) h2'
      obtain ⟨w1, hw1, hnz1⟩ := ih1 (actLetters L P w2) post hnz2
      refine ⟨w2 ++ w1, ?_, ?_⟩
      · rw [wordContent_append, hw2, hw1, cAdd_comm]; rfl
      · rw [actLetters_append]; exact hnz1

theorem expand_factors_to_letters_ctx {d : Nat} (L : GradedLieRing d) (E : LinearCtx L) (fs : List (Tree d)) :
    ∀ (P : L.A) (post : List (Tree d)),
      E.fn (actFactors L (actFactors L P fs) post) ≠ L.zero →
      ∃ w : List (Fin d), wordContent w = fsContent fs ∧
        E.fn (actFactors L (actLetters L P w) post) ≠ L.zero := by
  induction fs with
  | nil =>
    intro P post hnz; exact ⟨[], rfl, hnz⟩
  | cons t ts ih =>
    intro P post hnz
    have h1 : E.fn (actFactors L (L.br P (t.eval L)) (ts ++ post)) ≠ L.zero := by
      simpa [actFactors_cons, actFactors_append] using hnz
    obtain ⟨w1, hw1, hnz1⟩ := expand_tree_to_letters_ctx L E t P (ts ++ post) h1
    have h2 : E.fn (actFactors L (actFactors L (actLetters L P w1) ts) post) ≠ L.zero := by
      simpa [actFactors_append] using hnz1
    obtain ⟨w2, hw2, hnz2⟩ := ih (actLetters L P w1) post h2
    refine ⟨w1 ++ w2, ?_, ?_⟩
    · rw [wordContent_append, hw1, hw2]; rfl
    · rw [actLetters_append]; exact hnz2

theorem expand_tree_to_comb_ctx {d : Nat} (L : GradedLieRing d) (U : Tree d) :
    ∀ (E : LinearCtx L), E.fn (U.eval L) ≠ L.zero →
      ∃ (b0 : Fin d) (bs : List (Fin d)),
        (Tree.combFrom (Tree.leaf b0) bs).content = U.content ∧
        1 + bs.length = U.weight ∧
        E.fn ((Tree.combFrom (Tree.leaf b0) bs).eval L) ≠ L.zero := by
  induction U with
  | leaf b =>
    intro E hnz; exact ⟨b, [], rfl, rfl, hnz⟩
  | node t1 t2 ih1 _ =>
    intro E hnz
    obtain ⟨w2, hw2, hnz2⟩ := expand_tree_to_letters_ctx L E t2 (t1.eval L) [] hnz
    obtain ⟨b0, bs1, hct1, hw1, hnz1⟩ := ih1 (E.compLetters w2) hnz2
    refine ⟨b0, bs1 ++ w2, ?_, ?_, ?_⟩
    · rw [Tree.combFrom_append, Tree.combFrom_content, hct1, hw2]; rfl
    · have hw2len : w2.length = t2.weight := by
        rw [← cDeg_wordContent, hw2, Tree.cDeg_content]
      simp [Tree.weight, List.length_append]; omega
    · rw [Tree.combFrom_append, combFrom_eval_eq_actLetters]
      exact hnz1

/-- Sliding lemma in an arbitrary linear outer context E (also directly yields
    Persistence of Slides when applied to an updated U' of the same content!). -/
theorem slide_max_factor_ctx {d : Nat} (L : GradedLieRing d) (E : LinearCtx L)
    (P0 : L.A) (M : Content d) (U : Tree d) (W : List (Fin d))
    (hM : cAdd (wordContent W) U.content = M)
    (hmax : ∀ fs : List (Tree d), fsContent fs = M →
      (∃ t ∈ fs, U.weight < t.weight) → E.fn (actFactors L P0 fs) = L.zero)
    (r0 : Nat) (hr0 : r0 ≤ W.length)
    (hnz0 : E.fn (actFactors L (actLetters L P0 (W.take r0)) (U :: (W.drop r0).map Tree.leaf)) ≠ L.zero) :
    ∀ r ≤ W.length,
      E.fn (actFactors L (actLetters L P0 (W.take r)) (U :: (W.drop r).map Tree.leaf)) ≠ L.zero := by
  have hstep : ∀ (a : List (Fin d)) (w : Fin d) (b : List (Fin d)),
      a ++ [w] ++ b = W →
      E.fn (actFactors L (actLetters L P0 a) (U :: (w :: b).map Tree.leaf)) =
      E.fn (actFactors L (actLetters L P0 (a ++ [w])) (U :: b.map Tree.leaf)) := by
    intro a w b hW
    let P := actLetters L P0 a
    have hkill : E.fn (actFactors L P0 (a.map Tree.leaf ++ [Tree.node U (Tree.leaf w)] ++ b.map Tree.leaf)) = L.zero := by
      apply hmax
      · rw [fsContent_append, fsContent_append, fsContent_leaves, fsContent_leaves]
        simp only [fsContent, Tree.content, cAdd_zero_right]
        rw [← hM, ← hW, wordContent_append, wordContent_append]
        simp only [wordContent, cAdd_zero_right]
        funext i; simp [cAdd]; omega
      · exact ⟨Tree.node U (Tree.leaf w), by simp, by simp [Tree.weight]⟩
    have hkill' : E.fn (actLetters L (L.br P (L.br (U.eval L) (L.gen w))) b) = L.zero := by
      rw [actFactors_append, actFactors_append, actFactors_leaves, actFactors_leaves, actFactors_cons] at hkill
      exact hkill
    have hjac : L.br P (L.br (U.eval L) (L.gen w)) =
        L.add (L.br (L.br P (U.eval L)) (L.gen w))
              (L.neg (L.br (L.br P (L.gen w)) (U.eval L))) := L.jacobi _ _ _
    rw [hjac, actLetters_add, actLetters_neg, E.hadd, E.hneg] at hkill'
    have hxy : E.fn (actLetters L (L.br (L.br P (U.eval L)) (L.gen w)) b) =
        E.fn (actLetters L (L.br (L.br P (L.gen w)) (U.eval L)) b) := by
      have h1 := congrArg (fun u => L.add u (E.fn (actLetters L (L.br (L.br P (L.gen w)) (U.eval L)) b))) hkill'
      rw [L.add_assoc, L.neg_add, L.add_zero, L.zero_add] at h1
      exact h1
    rw [actFactors_cons, List.map_cons, actFactors_cons, actFactors_leaves,
        actLetters_append, actFactors_cons, actFactors_leaves]
    simpa [P, Tree.eval, actLetters] using hxy
  have hval_eq : ∀ r ≤ W.length,
      E.fn (actFactors L (actLetters L P0 (W.take r)) (U :: (W.drop r).map Tree.leaf)) =
      E.fn (actFactors L (actLetters L P0 (W.take 0)) (U :: (W.drop 0).map Tree.leaf)) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r' ih =>
      have hr' : r' < W.length := by omega
      let w := W[r']
      have hsplit : W.take r' ++ [w] ++ W.drop (r' + 1) = W := by
        have h1 : W.take r' ++ [w] = W.take (r' + 1) := by rw [List.take_succ_eq_append_getElem hr']
        rw [h1, List.take_append_drop]
      have hdrop : W.drop r' = w :: W.drop (r' + 1) := List.drop_eq_getElem_cons hr'
      have htake : W.take (r' + 1) = W.take r' ++ [w] := List.take_succ_eq_append_getElem hr'
      rw [htake, ← hstep (W.take r') w (W.drop (r' + 1)) hsplit, ← hdrop]
      exact ih (by omega)
  intro r hr
  rw [hval_eq r hr, ← hval_eq r0 hr0]
  exact hnz0

/-- Existence of a maximal-weight left-normed comb U and single-letter list W
    in an arbitrary linear context E, also returning the maximality witness `hmax`. -/
theorem exists_sliding_comb_ctx {d : Nat} (L : GradedLieRing d) (E : LinearCtx L)
    (P0 : L.A) (wInt : List (Fin d)) (hne : wInt ≠ [])
    (hnz : E.fn (actLetters L P0 wInt) ≠ L.zero) :
    ∃ (b0 : Fin d) (bs W : List (Fin d)),
      let U := Tree.combFrom (Tree.leaf b0) bs
      cAdd (wordContent W) U.content = wordContent wInt ∧
      (∀ fs : List (Tree d), fsContent fs = wordContent wInt →
        (∃ t ∈ fs, U.weight < t.weight) → E.fn (actFactors L P0 fs) = L.zero) ∧
      (∀ r ≤ W.length,
        E.fn (actFactors L (actLetters L P0 (W.take r)) (U :: (W.drop r).map Tree.leaf)) ≠ L.zero) := by
  let M := wordContent wInt
  let ell := wInt.length
  have hw_le : ∀ (fs : List (Tree d)), fsContent fs = M → ∀ t ∈ fs, t.weight ≤ ell := by
    intro fs hfs t ht
    have hdeg : ∀ (L' : List (Tree d)), ∀ u ∈ L', u.weight ≤ cDeg (fsContent L') := by
      intro L' u hu
      induction L' with
      | nil => contradiction
      | cons x xs ih =>
        simp only [fsContent, cDeg_add, Tree.cDeg_content]
        rcases List.mem_cons.mp hu with rfl | huxs
        · omega
        · have := ih huxs; omega
    have h1 := hdeg fs t ht
    rw [hfs] at h1
    simpa [M, ell, cDeg_wordContent] using h1
  let hasW (k : Nat) : Prop :=
    ∃ fs : List (Tree d), fsContent fs = M ∧ (∃ t ∈ fs, t.weight = k) ∧
      E.fn (actFactors L P0 fs) ≠ L.zero
  have hex_max : ∀ (B : Nat), (∃ k ≤ B, hasW k) →
      ∃ k ≤ B, hasW k ∧ ∀ k', k < k' → k' ≤ B → ¬ hasW k' := by
    intro B
    induction B with
    | zero =>
      intro ⟨k, hk, h⟩
      exact ⟨0, Nat.le_refl 0, (by omega : k = 0) ▸ h, fun _ h1 h2 => by omega⟩
    | succ B ih =>
      intro ⟨k, hk, h⟩
      by_cases htop : hasW (B + 1)
      · exact ⟨B + 1, Nat.le_refl _, htop, fun _ h1 h2 => by omega⟩
      · have hleB : k ≤ B := by
          by_cases heq : k = B + 1
          · exact absurd (heq ▸ h) htop
          · omega
        obtain ⟨km, hkm, hkmW, hkmMax⟩ := ih ⟨k, hleB, h⟩
        refine ⟨km, by omega, hkmW, ?_⟩
        intro k' hk1 hk2
        by_cases heq : k' = B + 1
        · exact heq ▸ htop
        · exact hkmMax k' hk1 (by omega)
  have h1 : ∃ k ≤ ell, hasW k := by
    cases hw : wInt with
    | nil => exact absurd hw hne
    | cons a as =>
      refine ⟨1, by simp [ell, hw], wInt.map Tree.leaf, fsContent_leaves wInt, ?_, ?_⟩
      · exact ⟨Tree.leaf a, by rw [hw]; simp, rfl⟩
      · rw [actFactors_leaves]; exact hnz
  obtain ⟨kmax, _, ⟨fs0, hfsM, ⟨U0, hU0mem, hU0w⟩, hfs0nz⟩, hnoBigger⟩ := hex_max ell h1
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hU0mem
  rw [hsplit] at hfsM hfs0nz
  have hpre_nz : E.fn (actFactors L (actFactors L P0 pre) (U0 :: post)) ≠ L.zero := by
    simpa [actFactors_append] using hfs0nz
  obtain ⟨w1, hw1, hnz1⟩ := expand_factors_to_letters_ctx L E pre P0 (U0 :: post) hpre_nz
  have hpost_nz : E.fn (actFactors L (actFactors L (L.br (actLetters L P0 w1) (U0.eval L)) post) []) ≠ L.zero := hnz1
  obtain ⟨w2, hw2, hnz2⟩ := expand_factors_to_letters_ctx L E post (L.br (actLetters L P0 w1) (U0.eval L)) [] hpost_nz
  let Ecomb : LinearCtx L := (E.compLetters w2).compBrRight (actLetters L P0 w1)
  have hctx_nz : Ecomb.fn (U0.eval L) ≠ L.zero := hnz2
  obtain ⟨b0, bs, hUct, hUw, hUnz⟩ := expand_tree_to_comb_ctx L U0 Ecomb hctx_nz
  let U := Tree.combFrom (Tree.leaf b0) bs
  let W := w1 ++ w2
  have hUw_eq : U.weight = kmax := by
    have : U.weight = 1 + bs.length := by simp [U, Tree.combFrom_weight, Tree.weight]
    omega
  have hWM : cAdd (wordContent W) U.content = M := by
    rw [wordContent_append, hw1, hw2, hUct, ← hfsM, fsContent_append]
    simp only [fsContent]
    funext i; simp [cAdd]; omega
  have hmax_all : ∀ fs : List (Tree d), fsContent fs = M →
      (∃ t ∈ fs, U.weight < t.weight) → E.fn (actFactors L P0 fs) = L.zero := by
    intro fs hfs ⟨t, htmem, htw⟩
    by_cases h0 : E.fn (actFactors L P0 fs) = L.zero
    · exact h0
    · exfalso
      have htle : t.weight ≤ ell := hw_le fs hfs t htmem
      exact hnoBigger t.weight (by omega) htle ⟨fs, hfs, ⟨t, htmem, rfl⟩, h0⟩
  have hr0 : w1.length ≤ W.length := by simp [W, List.length_append]
  have htake0 : W.take w1.length = w1 := by simp [W]
  have hdrop0 : W.drop w1.length = w2 := by simp [W]
  have hnz0 : E.fn (actFactors L (actLetters L P0 (W.take w1.length))
      (U :: (W.drop w1.length).map Tree.leaf)) ≠ L.zero := by
    rw [htake0, hdrop0, actFactors_cons, actFactors_leaves]
    exact hUnz
  refine ⟨b0, bs, W, hWM, hmax_all, ?_⟩
  exact slide_max_factor_ctx L E P0 M U W hWM hmax_all w1.length hr0 hnz0

/-- Basic list helpers used throughout Sections 2–7. -/
theorem filter_len_add_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

theorem nodup_le_of_subset {α : Type} [DecidableEq α] (A B : List α)
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    have hxB : x ∈ B := hsub x (by simp)
    have hsub' : ∀ y ∈ xs, y ∈ B.erase x := by
      intro y hy
      have hyx : y ≠ x := fun e => hxnot (e ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (hsub y (by simp [hy]))
    have hlen := ih (B.erase x) hxs hsub'
    have herase : (B.erase x).length + 1 = B.length := by
      have := List.length_erase_of_mem hxB
      have hpos : 0 < B.length := List.length_pos_of_mem hxB
      omega
    simp only [List.length_cons]; omega

theorem map_getElem_finRange {α : Type} (l : List α) :
    (List.finRange l.length).map (fun k => l[k]) = l := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro i hi1 hi2; simp

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun a ha b hb h => hinj a (by simp [ha]) b (by simp [hb]) h) hxs⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hyx : y = x := hinj y (by simp [hy]) x (by simp) hfy
    exact hxnot (hyx ▸ hy)

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    cases hp : p x
    · simp [hp]; exact ih hxs
    · simp [hp]; exact ⟨fun h => absurd h hxnot, ih hxs⟩

/-- Sliding bound N = W.length + 1 <= 2 * n using ONLY ordinary active degrees T_b! -/
theorem sliding_N_le_two_n_deg {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (cP0 : Content d) (P0 : L.A)
    (hP0 : L.hasContent cP0 P0)
    (b0 : Fin d) (bs W : List (Fin d))
    (hslide : ∀ r ≤ W.length,
      actLetters L (L.br (actLetters L P0 (W.take r)) ((Tree.combFrom (Tree.leaf b0) bs).eval L))
        (W.drop r) ≠ L.zero) :
    W.length + 1 ≤ 2 * n := by
  classical
  let N := W.length + 1
  let U := Tree.combFrom (Tree.leaf b0) bs
  cases hbs : bs with
  | nil =>
    obtain ⟨Tb, hTb_len, hTb_cov⟩ := hDegRank b0
    let degs := (List.range N).map (fun r => cDeg cP0 + r + 1)
    have hnd : degs.Nodup := by
      apply nodup_map_on _ List.nodup_range
      intro r1 _ r2 _ heq; omega
    have hsub : ∀ deg ∈ degs, deg ∈ Tb := by
      intro deg hdeg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hdeg
      have hrW : r ≤ W.length := by have := List.mem_range.mp hr; omega
      have hnz := hslide r hrW
      rw [hbs] at hnz
      simp only [Tree.combFrom, Tree.eval] at hnz
      have hbr := actLetters_prefix_ne_zero L hnz
      have hact := L.activeDeg_of_br (actLetters_hasContent L hP0 (W.take r)) hbr
      have hcd : cDeg (cAdd cP0 (wordContent (W.take r))) + 1 = cDeg cP0 + r + 1 := by
        simp [cDeg_add, cDeg_wordContent, List.length_take, Nat.min_eq_left hrW]
      rw [hcd] at hact
      exact hTb_cov _ hact
    have hcard := nodup_le_of_subset degs Tb hnd hsub
    simp only [degs, List.length_map, List.length_range] at hcard
    omega
  | cons b1 bs1 =>
    have hpos_bs : 0 < bs.length := by rw [hbs]; simp
    let idx := bs.length - 1
    let b := bs[idx]'(by omega)
    let V := Tree.combFrom (Tree.leaf b0) (bs.take idx)
    have htake : bs = bs.take idx ++ [b] := by
      have heq : bs.length = idx + 1 := by omega
      have h1 := List.take_succ_eq_append_getElem (l := bs) (i := idx) (by omega)
      rw [← heq, List.take_length] at h1
      exact h1
    have hU_node : U = Tree.node V (Tree.leaf b) := by
      have h1 : Tree.combFrom (Tree.leaf b0) bs = Tree.combFrom (Tree.leaf b0) (bs.take idx ++ [b]) :=
        congrArg (Tree.combFrom (Tree.leaf b0)) htake
      rw [Tree.combFrom_append] at h1
      exact h1
    obtain ⟨Tb, hTb_len, hTb_cov⟩ := hDegRank b
    have hex_r : ∀ r < N,
        L.ActiveDeg b (cDeg cP0 + r + 1) ∨ L.ActiveDeg b (cDeg cP0 + r + U.weight) := by
      intro r hr
      have hrW : r ≤ W.length := by omega
      have hnz := hslide r hrW
      change actLetters L (L.br (actLetters L P0 (W.take r)) (U.eval L)) (W.drop r) ≠ L.zero at hnz
      rw [hU_node] at hnz
      simp only [Tree.eval] at hnz
      rw [L.jacobi, actLetters_add, actLetters_neg] at hnz
      have hPr := actLetters_hasContent L hP0 (W.take r)
      have hcPr : cDeg (cAdd cP0 (wordContent (W.take r))) = cDeg cP0 + r := by
        simp [cDeg_add, cDeg_wordContent, List.length_take, Nat.min_eq_left hrW]
      rcases L.add_ne_zero_elim hnz with hR | hL
      · right
        have hbr := actLetters_prefix_ne_zero L hR
        have hPV := L.hasContent_br _ _ _ _ hPr (V.eval_hasContent L)
        have hact := L.activeDeg_of_br hPV hbr
        have hcd : cDeg (cAdd (cAdd cP0 (wordContent (W.take r))) V.content) + 1 =
            cDeg cP0 + r + U.weight := by
          have hUw : U.weight = V.weight + 1 := by rw [hU_node]; rfl
          simp [cDeg_add, hcPr, Tree.cDeg_content]; omega
        rw [hcd] at hact; exact hact
      · left
        have hL' := L.neg_ne_zero hL
        have hbr0 : L.br (actLetters L P0 (W.take r)) (L.gen b) ≠ L.zero := by
          intro h0; apply hL'; rw [h0, L.br_zero_left, actLetters_zero]
        have hact := L.activeDeg_of_br hPr hbr0
        rw [hcPr] at hact; exact hact
    let isL (r : Nat) : Bool := decide (L.ActiveDeg b (cDeg cP0 + r + 1))
    let rsL := (List.range N).filter isL
    let rsR := (List.range N).filter (fun r => !isL r)
    have hsplit : rsL.length + rsR.length = N := by
      have := filter_len_add_not (List.range N) isL
      rw [List.length_range] at this; exact this
    have hL_le : rsL.length ≤ n := by
      let degsL := rsL.map (fun r => cDeg cP0 + r + 1)
      have hnd : degsL.Nodup := by
        apply nodup_map_on _ (nodup_filter _ List.nodup_range)
        intro r1 _ r2 _ heq; omega
      have hsub : ∀ deg ∈ degsL, deg ∈ Tb := by
        intro deg hdeg
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hdeg
        exact hTb_cov _ (of_decide_eq_true (List.mem_filter.mp hr).2)
      have hcard := nodup_le_of_subset degsL Tb hnd hsub
      simp only [degsL, List.length_map] at hcard; omega
    have hR_le : rsR.length ≤ n := by
      let degsR := rsR.map (fun r => cDeg cP0 + r + U.weight)
      have hnd : degsR.Nodup := by
        apply nodup_map_on _ (nodup_filter _ List.nodup_range)
        intro r1 _ r2 _ heq; omega
      have hsub : ∀ deg ∈ degsR, deg ∈ Tb := by
        intro deg hdeg
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hdeg
        have ⟨hmem, hnotL⟩ := List.mem_filter.mp hr
        have hnot : ¬ L.ActiveDeg b (cDeg cP0 + r + 1) := by
          intro hact; have : isL r = true := decide_eq_true hact; simp [this] at hnotL
        rcases hex_r r (List.mem_range.mp hmem) with hL | hR
        · exact absurd hL hnot
        · exact hTb_cov _ hR
      have hcard := nodup_le_of_subset degsR Tb hnd hsub
      simp only [degsR, List.length_map] at hcard; omega
    omega

/-! ## 3. Content pivot charge (`m_i + d - 2 <= n`; with `2 * n < word.length`, `3 <= d < n`) -/

theorem pivot_word_to_front {d : Nat} (L : GradedLieRing d)
    (w : List (Fin d)) (y : Fin d) (hy : y ∈ w) (hnz : evalWord L w ≠ L.zero) :
    ∃ rest : List (Fin d),
      wordContent (y :: rest) = wordContent w ∧ evalWord L (y :: rest) ≠ L.zero := by
  obtain ⟨a, b, hw⟩ := List.append_of_mem hy
  cases a with
  | nil => rw [hw] at hnz ⊢; exact ⟨b, rfl, hnz⟩
  | cons a0 as =>
    have hev : evalWord L ((a0 :: as) ++ y :: b) =
        actLetters L (L.br (evalWord L (a0 :: as)) (L.gen y)) b := by
      simp [evalWord, actLetters]
    rw [hw, hev, L.br_antisym, actLetters_neg] at hnz
    have hnz' := L.neg_ne_zero hnz
    let T := Tree.combFrom (Tree.leaf a0) as
    have hTev : T.eval L = evalWord L (a0 :: as) := evalWord_combFrom L a0 as
    rw [← hTev] at hnz'
    have h1 : (LinearCtx.id L |>.compLetters b).fn (actFactors L (L.br (L.gen y) (T.eval L)) []) ≠ L.zero := hnz'
    obtain ⟨wa, hwa, hnz2⟩ := expand_tree_to_letters_ctx L ((LinearCtx.id L).compLetters b) T (L.gen y) [] h1
    refine ⟨wa ++ b, ?_, ?_⟩
    · rw [hw, wordContent, wordContent_append, wordContent_append, hwa]
      have hTct : T.content = wordContent (a0 :: as) := by
        simp [T, Tree.combFrom_content, Tree.content, wordContent]
      rw [hTct]
      funext i; simp only [wordContent, cAdd]; omega
    · simpa [LinearCtx.compLetters, LinearCtx.id, evalWord, actFactors, actLetters_append] using hnz2

def firstPos {d : Nat} (y : Fin d) : List (Fin d) → Nat
  | [] => 0
  | z :: zs => if z = y then 0 else firstPos y zs + 1

theorem firstPos_lt {d : Nat} (y : Fin d) (w : List (Fin d)) (hy : y ∈ w) :
    firstPos y w < w.length := by
  induction w with
  | nil => contradiction
  | cons z zs ih =>
    by_cases h : z = y
    · simp [firstPos, h]
    · simp [firstPos, h]
      rcases List.mem_cons.mp hy with rfl | hzs
      · exact absurd rfl h
      · have := ih hzs; omega

theorem getElem_firstPos {d : Nat} (y : Fin d) (w : List (Fin d)) (hy : y ∈ w) :
    w[firstPos y w]'(firstPos_lt y w hy) = y := by
  induction w with
  | nil => contradiction
  | cons z zs ih =>
    by_cases h : z = y
    · subst h; simp [firstPos]
    · rcases List.mem_cons.mp hy with rfl | hzs
      · exact absurd rfl h
      · have hpos : firstPos y (z :: zs) = firstPos y zs + 1 := by simp [firstPos, h]
        simp only [hpos, List.getElem_cons_succ]
        exact ih hzs

theorem not_mem_take_firstPos {d : Nat} (y : Fin d) (w : List (Fin d)) :
    y ∉ w.take (firstPos y w) := by
  induction w with
  | nil => simp [firstPos]
  | cons z zs ih =>
    by_cases h : z = y
    · simp [firstPos, h]
    · have hpos : firstPos y (z :: zs) = firstPos y zs + 1 := by simp [firstPos, h]
      rw [hpos, List.take_succ_cons]
      intro hm
      rcases List.mem_cons.mp hm with heq | hmem
      · exact h heq.symm
      · exact ih hmem

theorem mem_take_succ_firstPos_iff {d : Nat} (y z : Fin d) (w : List (Fin d)) :
    z ∈ w.take (firstPos y w + 1) → firstPos z w ≤ firstPos y w := by
  intro hmem
  by_cases hle : firstPos z w ≤ firstPos y w
  · exact hle
  · exfalso
    have hlt : firstPos y w + 1 ≤ firstPos z w := by omega
    have hsub : w.take (firstPos y w + 1) = (w.take (firstPos z w)).take (firstPos y w + 1) := by
      rw [List.take_take, Nat.min_eq_left hlt]
    rw [hsub] at hmem
    exact not_mem_take_firstPos z w (List.mem_of_mem_take hmem)

theorem first_x_activeOutput {d : Nat} (L : GradedLieRing d)
    (x y : Fin d) (rest : List (Fin d)) (hxy : x ≠ y)
    (hx : x ∈ rest) (hnz : evalWord L (y :: rest) ≠ L.zero) :
    ∃ α : Content d,
      L.ActiveOutput x α ∧ α x = 1 ∧ 1 ≤ α y ∧ cLe α (wordContent (y :: rest)) := by
  let p := firstPos x rest
  have hp : p < rest.length := firstPos_lt x rest hx
  have hget : rest[p]'hp = x := getElem_firstPos x rest hx
  let pref := rest.take p
  have hsplit : rest = pref ++ [x] ++ rest.drop (p + 1) := by
    have h1 : pref ++ [x] = rest.take (p + 1) := by
      rw [← hget]; exact (List.take_succ_eq_append_getElem hp).symm
    rw [h1, List.take_append_drop]
  have hnz' : actLetters L (L.br (actLetters L (L.gen y) pref) (L.gen x)) (rest.drop (p + 1)) ≠ L.zero := by
    have hev : evalWord L (y :: rest) =
        actLetters L (L.br (actLetters L (L.gen y) pref) (L.gen x)) (rest.drop (p + 1)) := by
      have h1 : evalWord L (y :: rest) = evalWord L (y :: (pref ++ [x] ++ rest.drop (p + 1))) :=
        congrArg (fun l => evalWord L (y :: l)) hsplit
      rw [h1]; simp [evalWord, actLetters]
    rw [← hev]; exact hnz
  have hbr_nz : L.br (actLetters L (L.gen y) pref) (L.gen x) ≠ L.zero :=
    actLetters_prefix_ne_zero L hnz'
  have hct : L.hasContent (cAdd (cUnit y) (wordContent pref)) (actLetters L (L.gen y) pref) :=
    actLetters_hasContent L (L.hasContent_gen y) pref
  let α := cAdd (cAdd (cUnit y) (wordContent pref)) (cUnit x)
  refine ⟨α, L.activeOutput_of_br hct hbr_nz, ?_, ?_, ?_⟩
  · have hxnot : x ∉ pref := not_mem_take_firstPos x rest
    have hx0 : wordContent pref x = 0 := by
      by_cases h0 : wordContent pref x = 0
      · exact h0
      · exact absurd ((mem_iff_wordContent_pos pref x).mpr (by omega)) hxnot
    simp [α, cAdd, cUnit, hxy, hx0]
  · simp [α, cAdd, cUnit]; omega
  · intro i
    rw [hsplit, wordContent, wordContent_append, wordContent_append]
    simp only [α, wordContent, cAdd]; omega

theorem content_multiplicity_bound {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    ∀ x : Fin d, wordContent word x + d ≤ n + 2 := by
  classical
  intro x
  obtain ⟨Hb, hHb_len, hHb_cov⟩ := hRank x
  obtain ⟨rest, hct_w, hnz_w⟩ := pivot_word_to_front L word x (hall x) hnz
  let xPos : List (Fin rest.length) := (List.finRange rest.length).filter (fun k => decide (rest[k] = x))
  have hxPos_len : xPos.length = wordContent rest x := by
    rw [wordContent_count]
    have hmap : (List.finRange rest.length).map (fun k => rest[k]) = rest := map_getElem_finRange rest
    have hfilt : ((List.finRange rest.length).filter (fun k => decide (rest[k] = x))).map (fun k => rest[k]) =
        rest.filter (fun z => decide (z = x)) := by
      have h1 := List.filter_map (f := fun k : Fin rest.length => rest[k])
        (p := fun z => decide (z = x)) (l := List.finRange rest.length)
      rw [hmap] at h1; exact h1.symm
    rw [← List.length_map (f := fun k : Fin rest.length => rest[k]), hfilt]
  let highOuts : List (Content d) := xPos.map (fun k => wordContent (x :: rest.take (k.val + 1)))
  have hhigh_act : ∀ α ∈ highOuts, L.ActiveOutput x α ∧ 2 ≤ α x := by
    intro α hα
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hα
    have hkx : rest[k.val]'k.isLt = x := of_decide_eq_true (List.mem_filter.mp hk).2
    let pref := rest.take k.val
    have hsplit : rest = pref ++ [x] ++ rest.drop (k.val + 1) := by
      have h1 : pref ++ [x] = rest.take (k.val + 1) := by
        rw [← hkx]; exact (List.take_succ_eq_append_getElem k.isLt).symm
      rw [h1, List.take_append_drop]
    have hev : evalWord L (x :: rest) =
        actLetters L (L.br (actLetters L (L.gen x) pref) (L.gen x)) (rest.drop (k.val + 1)) := by
      have h1 : evalWord L (x :: rest) = evalWord L (x :: (pref ++ [x] ++ rest.drop (k.val + 1))) :=
        congrArg (fun l => evalWord L (x :: l)) hsplit
      rw [h1]; simp [evalWord, actLetters]
    rw [hev] at hnz_w
    have hbr_nz := actLetters_prefix_ne_zero L hnz_w
    have hP_ct := actLetters_hasContent L (L.hasContent_gen x) pref
    have hEq : cAdd (cAdd (cUnit x) (wordContent pref)) (cUnit x) = wordContent (x :: rest.take (k.val + 1)) := by
      have h1 : rest.take (k.val + 1) = pref ++ [x] := by
        rw [← hkx]; exact List.take_succ_eq_append_getElem k.isLt
      rw [h1, wordContent, wordContent_append]
      simp only [wordContent, cAdd_zero_right]
      funext i; simp [cAdd]; omega
    constructor
    · rw [← hEq]; exact L.activeOutput_of_br hP_ct hbr_nz
    · rw [← hEq]; simp [cAdd, cUnit]
  have hhigh_nd : highOuts.Nodup := by
    apply nodup_map_on _ (nodup_filter _ (List.nodup_finRange _))
    intro k1 _ k2 _ heq
    have hd1 := congrArg cDeg heq
    rw [cDeg_wordContent, cDeg_wordContent] at hd1
    simp only [List.length_cons, List.length_take] at hd1
    have h1 : k1.val + 1 ≤ rest.length := k1.isLt
    have h2 : k2.val + 1 ≤ rest.length := k2.isLt
    exact Fin.ext (by omega)
  let others : List (Fin d) := (List.finRange d).filter (fun y => decide (y ≠ x))
  have hoth_len : others.length + 1 = d := by
    have hsum := filter_len_add_not (List.finRange d) (fun y => decide (y ≠ x))
    have h1 : ((List.finRange d).filter (fun y => !decide (y ≠ x))).length = 1 := by
      have heq : (List.finRange d).filter (fun y => !decide (y ≠ x)) = [x] := by
        have hnd := List.nodup_finRange d
        have hmem : x ∈ (List.finRange d).filter (fun y => !decide (y ≠ x)) :=
          List.mem_filter.mpr ⟨List.mem_finRange x, by simp⟩
        have hall_eq : ∀ z ∈ (List.finRange d).filter (fun y => !decide (y ≠ x)), z = x := by
          intro z hz; have := (List.mem_filter.mp hz).2; simp at this; exact this
        have hnd' : ((List.finRange d).filter (fun y => !decide (y ≠ x))).Nodup := nodup_filter _ hnd
        cases hf : (List.finRange d).filter (fun y => !decide (y ≠ x)) with
        | nil => rw [hf] at hmem; simp at hmem
        | cons a as =>
          rw [hf] at hall_eq hnd'
          have ha : a = x := hall_eq a (by simp)
          cases as with
          | nil => rw [ha]
          | cons b bs =>
            have hb : b = x := hall_eq b (by simp)
            have ⟨hanot, _⟩ := List.nodup_cons.mp hnd'
            exact absurd (by rw [ha, hb]; simp) hanot
      rw [heq]; simp
    have htot : (List.finRange d).length = d := List.length_finRange
    dsimp only [others] at *
    omega
  have hy_in_rest : ∀ y ∈ others, y ∈ rest := by
    intro y hy
    have hne : y ≠ x := of_decide_eq_true (List.mem_filter.mp hy).2
    have hpos : 1 ≤ wordContent (x :: rest) y := by
      rw [hct_w]; exact (mem_iff_wordContent_pos word y).mp (hall y)
    have hpos' : 1 ≤ wordContent rest y := by
      simp [wordContent, cAdd, cUnit, hne] at hpos; exact hpos
    exact (mem_iff_wordContent_pos rest y).mpr hpos'
  have hex_low : ∀ y : Fin d, y ∈ others →
      ∃ α : Content d, L.ActiveOutput x α ∧ α x = 1 ∧ 1 ≤ α y ∧
        cLe α (wordContent (x :: rest.take (firstPos y rest + 1))) := by
    intro y hy
    have hne : y ≠ x := of_decide_eq_true (List.mem_filter.mp hy).2
    have hyr : y ∈ rest := hy_in_rest y hy
    let py := firstPos y rest
    have hpy : py < rest.length := firstPos_lt y rest hyr
    let pref := x :: rest.take (py + 1)
    have hpref_nz : evalWord L pref ≠ L.zero := by
      have hsplit : evalWord L (x :: rest) =
          actLetters L (evalWord L pref) (rest.drop (py + 1)) := by
        simp only [pref, evalWord, ← actLetters_append, List.take_append_drop]
      rw [hsplit] at hnz_w
      exact actLetters_prefix_ne_zero L hnz_w
    have hy_in_pref : y ∈ pref := by
      have hget : rest[py]'hpy = y := getElem_firstPos y rest hyr
      have h1 : rest.take (py + 1) = rest.take py ++ [y] := by
        rw [← hget]; exact List.take_succ_eq_append_getElem hpy
      simp [pref, h1]
    obtain ⟨w_piv, hct_piv, hnz_piv⟩ := pivot_word_to_front L pref y hy_in_pref hpref_nz
    have hx_in_piv : x ∈ w_piv := by
      have hpos : 1 ≤ wordContent (y :: w_piv) x := by
        rw [hct_piv]; simp [pref, wordContent, cAdd, cUnit]
      have hpos' : 1 ≤ wordContent w_piv x := by
        have hxy : x ≠ y := fun e => hne e.symm
        simp [wordContent, cAdd, cUnit, hxy] at hpos; exact hpos
      exact (mem_iff_wordContent_pos w_piv x).mpr hpos'
    obtain ⟨α, hact, hax, hay, hale⟩ :=
      first_x_activeOutput L x y w_piv (fun e => hne e.symm) hx_in_piv hnz_piv
    rw [hct_piv] at hale
    exact ⟨α, hact, hax, hay, hale⟩
  let lowFn (y : Fin d) : Content d :=
    if hy : y ∈ others then Classical.choose (hex_low y hy) else cZero d
  let lowOuts : List (Content d) := others.map lowFn
  have hlow_spec : ∀ y (hy : y ∈ others),
      L.ActiveOutput x (lowFn y) ∧ lowFn y x = 1 ∧ 1 ≤ lowFn y y ∧
      cLe (lowFn y) (wordContent (x :: rest.take (firstPos y rest + 1))) := by
    intro y hy
    simp only [lowFn, hy, ↓reduceDIte]
    exact Classical.choose_spec (hex_low y hy)
  have hlow_nd : lowOuts.Nodup := by
    apply nodup_map_on _ (nodup_filter _ (List.nodup_finRange _))
    intro y1 hy1 y2 hy2 heq
    by_cases h12 : y1 = y2
    · exact h12
    · exfalso
      have h1r := hy_in_rest y1 hy1
      have h2r := hy_in_rest y2 hy2
      have hpne : firstPos y1 rest ≠ firstPos y2 rest := by
        intro hpeq
        have g1 := getElem_firstPos y1 rest h1r
        have g2 := getElem_firstPos y2 rest h2r
        have : rest[firstPos y1 rest]'(firstPos_lt y1 rest h1r) =
            rest[firstPos y2 rest]'(firstPos_lt y2 rest h2r) := by congr 1
        rw [g1, g2] at this; exact h12 this
      have hne1 : y1 ≠ x := of_decide_eq_true (List.mem_filter.mp hy1).2
      have hne2 : y2 ≠ x := of_decide_eq_true (List.mem_filter.mp hy2).2
      have ⟨_, _, h1y1, h1le⟩ := hlow_spec y1 hy1
      have ⟨_, _, h2y2, h2le⟩ := hlow_spec y2 hy2
      rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
      · have hpos : 1 ≤ lowFn y1 y2 := by rw [heq]; exact h2y2
        have hle2 := h1le y2
        have hpos_pref : 1 ≤ wordContent (x :: rest.take (firstPos y1 rest + 1)) y2 := by omega
        have hpos_t : 1 ≤ wordContent (rest.take (firstPos y1 rest + 1)) y2 := by
          simp [wordContent, cAdd, cUnit, hne2] at hpos_pref; exact hpos_pref
        have := mem_take_succ_firstPos_iff y1 y2 rest ((mem_iff_wordContent_pos _ y2).mpr hpos_t)
        omega
      · have hpos : 1 ≤ lowFn y2 y1 := by rw [← heq]; exact h1y1
        have hle1 := h2le y1
        have hpos_pref : 1 ≤ wordContent (x :: rest.take (firstPos y2 rest + 1)) y1 := by omega
        have hpos_t : 1 ≤ wordContent (rest.take (firstPos y2 rest + 1)) y1 := by
          simp [wordContent, cAdd, cUnit, hne1] at hpos_pref; exact hpos_pref
        have := mem_take_succ_firstPos_iff y2 y1 rest ((mem_iff_wordContent_pos _ y1).mpr hpos_t)
        omega
  have hcomb_nd : (lowOuts ++ highOuts).Nodup := by
    rw [List.nodup_append]
    refine ⟨hlow_nd, hhigh_nd, ?_⟩
    intro α hαL β hβH heq
    subst heq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hαL
    have ⟨_, h1, _, _⟩ := hlow_spec y hy
    have ⟨_, h2⟩ := hhigh_act _ hβH
    omega
  have hcomb_sub : ∀ α ∈ lowOuts ++ highOuts, α ∈ Hb := by
    intro α hα
    apply hHb_cov
    rcases List.mem_append.mp hα with hL | hH
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hL; exact (hlow_spec y hy).1
    · exact (hhigh_act α hH).1
  have hcard := nodup_le_of_subset (lowOuts ++ highOuts) Hb hcomb_nd hcomb_sub
  rw [List.length_append, List.length_map, List.length_map, hxPos_len] at hcard
  have hwx : wordContent word x = 1 + wordContent rest x := by
    rw [← hct_w]; simp [wordContent, cAdd, cUnit]
  omega

theorem content_gives_d_lt_n {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hn : 1 ≤ n)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero)
    (hlong : 2 * n < word.length) :
    3 ≤ d ∧ d < n := by
  have hmult := content_multiplicity_bound L n hRank word hall hnz
  have hsum : ((List.finRange d).map (wordContent word)).sum = word.length := cDeg_wordContent word
  have hsum_le : ∀ (b : Nat), (∀ i : Fin d, wordContent word i ≤ b) → word.length ≤ d * b := by
    intro b hb
    rw [← hsum]
    have hgen : ∀ (L' : List (Fin d)), (L'.map (wordContent word)).sum ≤ L'.length * b := by
      intro L'; induction L' with
      | nil => simp
      | cons z zs ih =>
        have hz := hb z
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    simpa [List.length_finRange] using hgen (List.finRange d)
  have hd1 : 1 ≤ d := by
    cases word with
    | nil => simp at hlong
    | cons a _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hd2 : 2 ≤ d := by
    by_cases h1 : d = 1
    · subst h1
      cases word with
      | nil => simp at hlong
      | cons a rest =>
        cases rest with
        | nil => simp at hlong; omega
        | cons b bs =>
          have hab : a = b := Fin.ext (by omega)
          subst hab
          exfalso; apply hnz
          rw [evalWord, actLetters_cons, L.br_self, actLetters_zero]
    · omega
  have hd3 : 3 ≤ d := by
    by_cases h2 : d = 2
    · have hc := hsum_le n (fun i => by have := hmult i; omega)
      have : d * n = 2 * n := by rw [h2]
      omega
    · omega
  refine ⟨hd3, ?_⟩
  by_cases hdn : d < n
  · exact hdn
  · by_cases heq : d = n
    · have hc := hsum_le 2 (fun i => by have := hmult i; omega)
      have : d * 2 = 2 * n := by rw [heq, Nat.mul_comm]
      omega
    · by_cases heq1 : d = n + 1
      · have hc := hsum_le 1 (fun i => by have := hmult i; omega)
        have : d * 1 = n + 1 := by rw [heq1, Nat.mul_one]
        omega
      · have hc := hsum_le 0 (fun i => by have := hmult i; omega)
        have : d * 0 = 0 := Nat.mul_zero d
        omega

/-! ## 4. Outside-in nested construction, Persistence of Slides, and Iterated Jacobi (1) -/

/-- Right-nested bracket tree [C_1, [C_2, ..., [C_r, b]...]]. -/
def rightNest {d : Nat} : List (Tree d) → Fin d → Tree d
  | [], b => Tree.leaf b
  | C :: rest, b => Tree.node C (rightNest rest b)

/-- Weight sum of trees selected by a Boolean mask. -/
def maskedWeightSum {d : Nat} : List (Tree d) → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | C :: cs, true :: ms => C.weight + maskedWeightSum cs ms
  | _ :: cs, false :: ms => maskedWeightSum cs ms

/-- Little-endian binary encoding of a Boolean mask into Nat. -/
def maskToNat : List Bool → Nat
  | [] => 0
  | false :: ms => 2 * maskToNat ms
  | true :: ms => 2 * maskToNat ms + 1

def bit (k s : Nat) : Bool := (s / 2 ^ k) % 2 == 1

def bitSumFrom (k : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, s => (if bit k s then w else 0) + bitSumFrom (k + 1) ws s

theorem maskToNat_lt (ms : List Bool) : maskToNat ms < 2 ^ ms.length := by
  induction ms with
  | nil => simp [maskToNat]
  | cons m ms ih =>
    cases m <;> simp only [maskToNat, List.length_cons, Nat.pow_succ] <;> omega

theorem bit_zero_maskToNat (m : Bool) (ms : List Bool) :
    bit 0 (maskToNat (m :: ms)) = m := by
  cases m <;> simp [bit, maskToNat]

theorem bit_succ_maskToNat (k : Nat) (m : Bool) (ms : List Bool) :
    bit (k + 1) (maskToNat (m :: ms)) = bit k (maskToNat ms) := by
  unfold bit
  have hdiv : maskToNat (m :: ms) / 2 ^ (k + 1) = maskToNat ms / 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
    congr 1
    cases m <;> simp [maskToNat] <;> omega
  rw [hdiv]

theorem bitSumFrom_succ_maskToNat (k : Nat) (ws : List Nat) (m : Bool) (ms : List Bool) :
    bitSumFrom (k + 1) ws (maskToNat (m :: ms)) = bitSumFrom k ws (maskToNat ms) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    simp only [bitSumFrom, bit_succ_maskToNat, ih]

theorem maskedWeightSum_eq_bitSum {d : Nat} (cs : List (Tree d)) (ms : List Bool)
    (hlen : ms.length = cs.length) :
    maskedWeightSum cs ms = bitSumFrom 0 (cs.map Tree.weight) (maskToNat ms) := by
  induction cs generalizing ms with
  | nil =>
    cases ms with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons C cs ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      simp only [List.length_cons] at hlen
      rw [List.map_cons, bitSumFrom, bit_zero_maskToNat, bitSumFrom_succ_maskToNat]
      cases m <;> simp [maskedWeightSum, ih ms (by omega)]

theorem bitSumFrom_mono (k : Nat) (ws1 ws2 : List Nat) (s : Nat)
    (hlen : ws1.length = ws2.length)
    (hle : ∀ i (h1 : i < ws1.length) (h2 : i < ws2.length), ws1[i]'h1 ≤ ws2[i]'h2) :
    bitSumFrom k ws1 s ≤ bitSumFrom k ws2 s := by
  induction ws1 generalizing ws2 k with
  | nil =>
    cases ws2 with
    | nil => simp [bitSumFrom]
    | cons _ _ => simp at hlen
  | cons w1 ws1 ih =>
    cases ws2 with
    | nil => simp at hlen
    | cons w2 ws2 =>
      simp only [List.length_cons] at hlen
      have h0 : w1 ≤ w2 := hle 0 (by simp) (by simp)
      have htail := ih (k + 1) ws2 (by omega)
        (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      simp only [bitSumFrom]
      cases bit k s <;> simp <;> omega

theorem bitSumFrom_diff_le (k : Nat) (ws1 ws2 : List Nat) (s B : Nat)
    (hlen : ws1.length = ws2.length)
    (hdiff : ∀ i (h1 : i < ws1.length) (h2 : i < ws2.length), ws2[i]'h2 ≤ ws1[i]'h1 + B) :
    bitSumFrom k ws2 s ≤ bitSumFrom k ws1 s + ws1.length * B := by
  induction ws1 generalizing ws2 k with
  | nil =>
    cases ws2 with
    | nil => simp [bitSumFrom]
    | cons _ _ => simp at hlen
  | cons w1 ws1 ih =>
    cases ws2 with
    | nil => simp at hlen
    | cons w2 ws2 =>
      simp only [List.length_cons] at hlen
      have h0 : w2 ≤ w1 + B := hdiff 0 (by simp) (by simp)
      have htail := ih (k + 1) ws2 (by omega)
        (fun i h1 h2 => hdiff (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      simp only [bitSumFrom, List.length_cons, Nat.succ_mul]
      cases bit k s <;> simp <;> omega

/-- Iterated Jacobi subset-weight formula:
    if E([X, [C_1, [C_2, ..., [C_r, b]...]]]) != 0, then some subset mask of
    {C_1, ..., C_r} satisfies deg(X) + 1 + sum(mask weights) in T_b. -/
theorem nested_jacobi_activeDeg {d : Nat} (L : GradedLieRing d)
    (b : Fin d) (cs : List (Tree d)) :
    ∀ (cX : Content d) (X : L.A) (E : LinearCtx L),
      L.hasContent cX X →
      E.fn (L.br X ((rightNest cs b).eval L)) ≠ L.zero →
      ∃ ms : List Bool, ms.length = cs.length ∧
        L.ActiveDeg b (cDeg cX + 1 + maskedWeightSum cs ms) := by
  induction cs with
  | nil =>
    intro cX X E hX hnz
    have hbr : L.br X (L.gen b) ≠ L.zero := E.ne_zero_arg hnz
    exact ⟨[], rfl, by simpa [maskedWeightSum] using L.activeDeg_of_br hX hbr⟩
  | cons C rest ih =>
    intro cX X E hX hnz
    simp only [rightNest, Tree.eval] at hnz
    rw [L.jacobi, E.hadd, E.hneg] at hnz
    rcases L.add_ne_zero_elim hnz with hInc | hSkip
    · have hXC := L.hasContent_br _ _ _ _ hX (C.eval_hasContent L)
      obtain ⟨ms, hlen, hact⟩ := ih (cAdd cX C.content) (L.br X (C.eval L)) E hXC hInc
      refine ⟨true :: ms, by simp [hlen], ?_⟩
      have hcd : cDeg (cAdd cX C.content) + 1 + maskedWeightSum rest ms =
          cDeg cX + 1 + maskedWeightSum (C :: rest) (true :: ms) := by
        simp [cDeg_add, Tree.cDeg_content, maskedWeightSum]; omega
      rw [hcd] at hact; exact hact
    · have hSkip' := L.neg_ne_zero hSkip
      obtain ⟨ms, hlen, hact⟩ := ih cX X (E.compBrLeft (C.eval L)) hX hSkip'
      exact ⟨false :: ms, by simp [hlen], by simpa [maskedWeightSum] using hact⟩

/-- State at stage j of the outside-in nested construction. -/
structure StageState {d : Nat} (L : GradedLieRing d) where
  ctx : LinearCtx L
  b0 : Fin d
  bs : List (Fin d)
  hnz : ctx.fn ((Tree.combFrom (Tree.leaf b0) bs).eval L) ≠ L.zero

def StageState.U {d : Nat} {L : GradedLieRing d} (st : StageState L) : Tree d :=
  Tree.combFrom (Tree.leaf st.b0) st.bs

def StageState.k {d : Nat} {L : GradedLieRing d} (st : StageState L) : Nat :=
  1 + st.bs.length

theorem StageState.U_weight {d : Nat} {L : GradedLieRing d} (st : StageState L) :
    st.U.weight = st.k := by
  simp [StageState.U, StageState.k, Tree.combFrom_weight, Tree.weight]

/-- Output of one stage of the outside-in construction, including Persistence of Slides. -/
structure StepData {d : Nat} (L : GradedLieRing d) (n : Nat) (cur : StageState L) (p : Nat) where
  next : StageState L
  CTree : Tree d
  cP : Content d
  P : L.A
  W : List (Fin d)
  hP : L.hasContent cP P
  hcP : cDeg cP = p
  hCTree_w : CTree.weight = p + W.length
  hctx_eq : ∀ x, next.ctx.fn x = cur.ctx.fn (L.br (CTree.eval L) x)
  hct_eq : cAdd CTree.content next.U.content = cur.U.content
  hN_le : W.length + 1 ≤ 2 * n
  hk_eq : next.k + p + W.length = cur.k
  hslide_persist : ∀ (U' : Tree d),
    U'.content = next.U.content →
    next.ctx.fn (U'.eval L) ≠ L.zero →
    ∀ r ≤ W.length, L.br (actLetters L P (W.take r)) (U'.eval L) ≠ L.zero

/-- One stage of the outside-in construction + Persistence of Slides. -/
theorem stepStage_exists {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (cur : StageState L) (p : Nat) (hp1 : 1 ≤ p) (hpk : p < cur.k) :
    Nonempty (StepData L n cur p) := by
  let prefTail := cur.bs.take (p - 1)
  let suf := cur.bs.drop (p - 1)
  have hplen : prefTail.length = p - 1 := by
    simp [prefTail, List.length_take]; dsimp [StageState.k] at hpk; omega
  have hsuf_len : suf.length = cur.bs.length - (p - 1) := List.length_drop
  have hsuf_ne : suf ≠ [] := by
    intro h0; rw [h0] at hsuf_len; simp at hsuf_len; dsimp [StageState.k] at hpk; omega
  let PTree := Tree.combFrom (Tree.leaf cur.b0) prefTail
  let P := PTree.eval L
  let cP := PTree.content
  have hP : L.hasContent cP P := PTree.eval_hasContent L
  have hcP : cDeg cP = p := by
    rw [Tree.cDeg_content]; simp [PTree, Tree.combFrom_weight, Tree.weight, hplen]; omega
  have hU_split : cur.U.eval L = actLetters L P suf := by
    have hsplit : cur.bs = prefTail ++ suf := (List.take_append_drop (p - 1) cur.bs).symm
    have h1 : Tree.combFrom (Tree.leaf cur.b0) cur.bs =
        Tree.combFrom PTree suf := by
      dsimp only [PTree]
      rw [← Tree.combFrom_append, ← hsplit]
    dsimp only [StageState.U, P]
    rw [h1, combFrom_eval_eq_actLetters]
  have hnz_suf : cur.ctx.fn (actLetters L P suf) ≠ L.zero := by
    rw [← hU_split]; exact cur.hnz
  obtain ⟨b0', bs', W, hWM, hmax, hslide⟩ :=
    exists_sliding_comb_ctx L cur.ctx P suf hsuf_ne hnz_suf
  let U' := Tree.combFrom (Tree.leaf b0') bs'
  let CTree := Tree.combFrom PTree W
  have hCTree_eval : CTree.eval L = actLetters L P W := combFrom_eval_eq_actLetters L PTree W
  have hCTree_w : CTree.weight = p + W.length := by
    simp [CTree, PTree, Tree.combFrom_weight, Tree.weight, hplen]; omega
  have hnz_last : cur.ctx.fn (L.br (CTree.eval L) (U'.eval L)) ≠ L.zero := by
    have h := hslide W.length (Nat.le_refl _)
    rw [List.take_length, List.drop_length, List.map_nil, actFactors_cons, ← hCTree_eval] at h
    exact h
  let next : StageState L :=
    ⟨cur.ctx.compBrRight (CTree.eval L), b0', bs', hnz_last⟩
  have hct_eq : cAdd CTree.content next.U.content = cur.U.content := by
    have hsplit : cur.bs = prefTail ++ suf := (List.take_append_drop (p - 1) cur.bs).symm
    have hcur_ct : cur.U.content = cAdd PTree.content (wordContent suf) := by
      dsimp only [StageState.U, PTree]
      rw [Tree.combFrom_content, Tree.combFrom_content, hsplit, wordContent_append, cAdd_assoc]
    have hCT_ct : CTree.content = cAdd PTree.content (wordContent W) := Tree.combFrom_content PTree W
    change cAdd CTree.content ((Tree.leaf b0').combFrom bs').content = cur.U.content
    rw [hCT_ct, cAdd_assoc, hWM, ← hcur_ct]
  have hN_le : W.length + 1 ≤ 2 * n := by
    apply sliding_N_le_two_n_deg L n hDegRank cP P hP b0' bs' W
    intro r hr
    have h := cur.ctx.ne_zero_arg (hslide r hr)
    rw [actFactors_cons, actFactors_leaves] at h
    exact h
  have hk_eq : next.k + p + W.length = cur.k := by
    have hd := congrArg cDeg hct_eq
    rw [cDeg_add, Tree.cDeg_content, Tree.cDeg_content, Tree.cDeg_content, hCTree_w,
        StageState.U_weight, StageState.U_weight] at hd
    omega
  have hpersist : ∀ (Uupd : Tree d),
      Uupd.content = next.U.content →
      next.ctx.fn (Uupd.eval L) ≠ L.zero →
      ∀ r ≤ W.length, L.br (actLetters L P (W.take r)) (Uupd.eval L) ≠ L.zero := by
    intro Uupd hct_u hnz_u r hr
    have hM_u : cAdd (wordContent W) Uupd.content = wordContent suf := by
      rw [hct_u]; exact hWM
    have hw_u : Uupd.weight = U'.weight := by
      rw [← Tree.cDeg_content, ← Tree.cDeg_content, hct_u]; rfl
    have hmax_u : ∀ fs : List (Tree d), fsContent fs = wordContent suf →
        (∃ t ∈ fs, Uupd.weight < t.weight) → cur.ctx.fn (actFactors L P fs) = L.zero := by
      intro fs hfs ⟨t, htm, htw⟩
      dsimp only [U'] at hw_u
      exact hmax fs hfs ⟨t, htm, by omega⟩
    have hnz0_u : cur.ctx.fn (actFactors L (actLetters L P (W.take W.length))
        (Uupd :: (W.drop W.length).map Tree.leaf)) ≠ L.zero := by
      rw [List.take_length, List.drop_length, List.map_nil, actFactors_cons, ← hCTree_eval]
      exact hnz_u
    have hsl := slide_max_factor_ctx L cur.ctx P (wordContent suf) Uupd W hM_u hmax_u W.length (Nat.le_refl _) hnz0_u r hr
    have hinner := cur.ctx.ne_zero_arg hsl
    rw [actFactors_cons, actFactors_leaves] at hinner
    exact actLetters_prefix_ne_zero L hinner
  exact ⟨⟨next, CTree, cP, P, W, hP, hcP, hCTree_w, fun _ => rfl, hct_eq, hN_le, hk_eq, hpersist⟩⟩

/-- Helper: weight list [w_{j+1}, ..., w_m, k_m - 1] from steps, tList, kList. -/
def wTail (steps tList : List Nat) (km : Nat) (j m : Nat) : List Nat :=
  (List.range (m - j)).map (fun idx => steps.getD (j + 1 + idx) 0 + tList.getD (j + 1 + idx) 0) ++ [km - 1]

/-- Helper: known-prefix weight list [p_{j+1}, ..., p_m, k_m - 1] (depends only on steps.drop (j+1) and km!). -/
def pTail (tailSteps : List Nat) (km : Nat) (len : Nat) : List Nat :=
  (List.range len).map (fun idx => tailSteps.getD idx 0) ++ [km - 1]

/-- Result of running all `steps.length` stages of the outside-in nested construction. -/
structure ChainOut {d : Nat} (L : GradedLieRing d) (n : Nat) (cur : StageState L) (steps : List Nat) where
  tList : List Nat
  kList : List Nat
  bList : List (Fin d)
  ht_len : tList.length = steps.length
  hk_len : kList.length = steps.length
  hb_len : bList.length = steps.length
  ht_lt : ∀ j (hj : j < tList.length), tList[j]'hj + 1 ≤ 2 * n
  hk_ge2 : ∀ j (hj : j < kList.length), 2 ≤ kList[j]'hj
  hActiveK : ∀ m (hm : m < steps.length),
    L.ActiveDeg (bList[m]'(by rw [hb_len]; exact hm)) (kList[m]'(by rw [hk_len]; exact hm))
  trees : ∀ m, m < steps.length → List (Tree d)
  htrees_ct : ∀ m (hm : m < steps.length),
    (rightNest (trees m hm) (bList[m]'(by rw [hb_len]; exact hm))).content = cur.U.content
  htrees_nz : ∀ m (hm : m < steps.length),
    cur.ctx.fn ((rightNest (trees m hm) (bList[m]'(by rw [hb_len]; exact hm))).eval L) ≠ L.zero
  htrees_w : ∀ m (hm : m < steps.length),
    (trees m hm).map Tree.weight =
      (List.range (m + 1)).map (fun idx => steps.getD idx 0 + tList.getD idx 0) ++
        [(kList[m]'(by rw [hk_len]; exact hm)) - 1]
  hjacobi : ∀ j m (hj : j ≤ m) (hm : m < steps.length) (r : Nat),
    r ≤ tList[j]'(by rw [ht_len]; omega) →
    ∃ s : Nat, s < 2 ^ ((m - j) + 1) ∧
      L.ActiveDeg (bList[m]'(by rw [hb_len]; exact hm))
        (steps[j]'(by omega) + 1 + r + bitSumFrom 0 (wTail steps tList (kList[m]'(by rw [hk_len]; exact hm)) j m) s)

theorem buildChain_exists {d : Nat} (L : GradedLieRing d) (n M : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb) :
    ∀ (steps : List Nat) (cur : StageState L),
      (∀ p ∈ steps, 1 ≤ p ∧ p ≤ M) →
      steps.length * (M + 2 * n) + 2 ≤ cur.k →
      Nonempty (ChainOut L n cur steps) := by
  intro steps
  induction steps with
  | nil =>
    intro cur _ _
    exact ⟨⟨[], [], [], rfl, rfl, rfl,
      fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => absurd h (by simp),
      fun _ h => absurd h (by simp), fun _ h => absurd h (by simp),
      fun _ h => absurd h (by simp), fun _ _ _ h => absurd h (by simp)⟩⟩
  | cons p rest ih =>
    intro cur hbounds hbud
    have ⟨hp1, hpM⟩ := hbounds p (by simp)
    have hpk : p < cur.k := by simp only [List.length_cons, Nat.succ_mul] at hbud; omega
    obtain ⟨st⟩ := stepStage_exists L n hDegRank cur p hp1 hpk
    have hbud' : rest.length * (M + 2 * n) + 2 ≤ st.next.k := by
      have := st.hk_eq
      have := st.hN_le
      rw [List.length_cons, Nat.succ_mul] at hbud
      omega
    obtain ⟨res⟩ := ih st.next (fun x hx => hbounds x (by simp [hx])) hbud'
    -- Decompose st.next.U = Tree.node V0 (Tree.leaf b0_last) since st.next.k >= 2!
    have hk_next_ge2 : 2 ≤ st.next.k := by omega
    have hbs_pos : 0 < st.next.bs.length := by dsimp [StageState.k] at hk_next_ge2; omega
    let idx0 := st.next.bs.length - 1
    let b0_last := st.next.bs[idx0]'(by omega)
    let V0 := Tree.combFrom (Tree.leaf st.next.b0) (st.next.bs.take idx0)
    have htake0 : st.next.bs = st.next.bs.take idx0 ++ [b0_last] := by
      have heq : st.next.bs.length = idx0 + 1 := by omega
      have h1 := List.take_succ_eq_append_getElem (l := st.next.bs) (i := idx0) (by omega)
      rw [← heq, List.take_length] at h1; exact h1
    have hU0_node : st.next.U = Tree.node V0 (Tree.leaf b0_last) := by
      have h1 : Tree.combFrom (Tree.leaf st.next.b0) st.next.bs =
          Tree.combFrom (Tree.leaf st.next.b0) (st.next.bs.take idx0 ++ [b0_last]) :=
        congrArg (Tree.combFrom (Tree.leaf st.next.b0)) htake0
      rw [Tree.combFrom_append] at h1; exact h1
    have hV0_w : V0.weight = st.next.k - 1 := by
      have hw : st.next.U.weight = V0.weight + 1 := by rw [hU0_node]; rfl
      rw [StageState.U_weight] at hw; omega
    have hActive0 : L.ActiveDeg b0_last st.next.k := by
      have hnz0 : st.next.U.eval L ≠ L.zero := st.next.ctx.ne_zero_arg st.next.hnz
      rw [hU0_node] at hnz0
      have hact := L.activeDeg_of_br (V0.eval_hasContent L) hnz0
      rw [Tree.cDeg_content, hV0_w] at hact
      have : st.next.k - 1 + 1 = st.next.k := by omega
      rw [this] at hact; exact hact
    let tList' := st.W.length :: res.tList
    let kList' := st.next.k :: res.kList
    let bList' := b0_last :: res.bList
    let trees' : ∀ m (hm : m < (p :: rest).length), List (Tree d) := fun m hm =>
      match m with
      | 0 => [st.CTree, V0]
      | m' + 1 => st.CTree :: res.trees m' (by simp at hm; omega)
    refine ⟨⟨tList', kList', bList',
      by simp [tList', res.ht_len], by simp [kList', res.hk_len], by simp [bList', res.hb_len],
      ?_, ?_, ?_, trees', ?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      cases j with
      | zero => exact st.hN_le
      | succ j' => exact res.ht_lt j' (by simp [tList'] at hj; omega)
    · intro j hj
      cases j with
      | zero => exact hk_next_ge2
      | succ j' => exact res.hk_ge2 j' (by simp [kList'] at hj; omega)
    · intro m hm
      cases m with
      | zero => exact hActive0
      | succ m' => exact res.hActiveK m' (by simp at hm; omega)
    · intro m hm
      cases m with
      | zero =>
        simp only [trees', rightNest, Tree.content, bList', List.getElem_cons_zero]
        have : Tree.node V0 (Tree.leaf b0_last) = st.next.U := hU0_node.symm
        change cAdd st.CTree.content (Tree.node V0 (Tree.leaf b0_last)).content = cur.U.content
        rw [this]; exact st.hct_eq
      | succ m' =>
        simp only [trees', rightNest, Tree.content, bList', List.getElem_cons_succ]
        rw [res.htrees_ct m' (by simp at hm; omega)]
        exact st.hct_eq
    · intro m hm
      cases m with
      | zero =>
        simp only [trees', rightNest, Tree.eval, bList', List.getElem_cons_zero]
        have : L.br (V0.eval L) (L.gen b0_last) = st.next.U.eval L := by rw [hU0_node]; rfl
        rw [this, ← st.hctx_eq]
        exact st.next.hnz
      | succ m' =>
        simp only [trees', rightNest, Tree.eval, bList', List.getElem_cons_succ]
        rw [← st.hctx_eq]
        exact res.htrees_nz m' (by simp at hm; omega)
    · intro m hm
      cases m with
      | zero =>
        simp [trees', st.hCTree_w, hV0_w, tList', kList']
      | succ m' =>
        have hm' : m' < rest.length := by simp at hm; omega
        simp only [trees', List.map_cons, st.hCTree_w, res.htrees_w m' hm', kList', List.getElem_cons_succ]
        have hrange : (List.range (m' + 1 + 1)).map (fun idx => (p :: rest).getD idx 0 + tList'.getD idx 0) =
            (p + st.W.length) :: (List.range (m' + 1)).map (fun idx => rest.getD idx 0 + res.tList.getD idx 0) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
        rw [hrange, List.cons_append]
    · intro j m hjm hm r hr
      cases j with
      | zero =>
        cases m with
        | zero =>
          have hrW : r ≤ st.W.length := hr
          have hbr := st.hslide_persist (rightNest [V0] b0_last)
            (by rw [hU0_node]; rfl) (by rw [show rightNest [V0] b0_last = st.next.U from hU0_node.symm]; exact st.next.hnz) r hrW
          have hPr := actLetters_hasContent L st.hP (st.W.take r)
          obtain ⟨ms, hms_len, hact⟩ := nested_jacobi_activeDeg L b0_last [V0] _ _ (LinearCtx.id L) hPr hbr
          refine ⟨maskToNat ms, by have := maskToNat_lt ms; rw [hms_len] at this; exact this, ?_⟩
          rw [maskedWeightSum_eq_bitSum _ _ hms_len] at hact
          have hcd : cDeg (cAdd st.cP (wordContent (st.W.take r))) + 1 = p + 1 + r := by
            simp [cDeg_add, st.hcP, cDeg_wordContent, List.length_take, Nat.min_eq_left hrW]; omega
          rw [hcd] at hact
          simpa [wTail, hV0_w, bList', kList'] using hact
        | succ m' =>
          have hm' : m' < rest.length := by simp at hm; omega
          have hrW : r ≤ st.W.length := hr
          let b_m := res.bList[m']'(by rw [res.hb_len]; exact hm')
          let ts := res.trees m' hm'
          have hbr := st.hslide_persist (rightNest ts b_m)
            (res.htrees_ct m' hm') (res.htrees_nz m' hm') r hrW
          have hPr := actLetters_hasContent L st.hP (st.W.take r)
          obtain ⟨ms, hms_len, hact⟩ := nested_jacobi_activeDeg L b_m ts _ _ (LinearCtx.id L) hPr hbr
          have hts_w := res.htrees_w m' hm'
          have hts_len : ts.length = m' + 2 := by
            have := congrArg List.length hts_w
            simp at this; exact this
          refine ⟨maskToNat ms, by have := maskToNat_lt ms; rw [hms_len, hts_len] at this; exact this, ?_⟩
          rw [maskedWeightSum_eq_bitSum _ _ hms_len, hts_w] at hact
          have hcd : cDeg (cAdd st.cP (wordContent (st.W.take r))) + 1 = p + 1 + r := by
            simp [cDeg_add, st.hcP, cDeg_wordContent, List.length_take, Nat.min_eq_left hrW]; omega
          rw [hcd] at hact
          have hw_eq :
              (List.range (m' + 1)).map (fun idx => rest.getD idx 0 + res.tList.getD idx 0) ++
                [(res.kList[m']'(by rw [res.hk_len]; exact hm')) - 1] =
              wTail (p :: rest) tList' (kList'[m' + 1]'(by simp [kList', res.hk_len]; exact hm')) 0 (m' + 1) := by
            simp only [wTail, Nat.sub_zero, tList', kList', List.getElem_cons_succ]
            congr 1
            apply List.map_congr_left
            intro idx _
            simp [Nat.add_comm 1 idx]
          rw [hw_eq] at hact
          exact hact
      | succ j' =>
        cases m with
        | zero => omega
        | succ m' =>
          have hm' : m' < rest.length := by simp at hm; omega
          obtain ⟨s, hs, hact⟩ := res.hjacobi j' m' (by omega) hm' r hr
          have hsub : m' + 1 - (j' + 1) = m' - j' := by omega
          refine ⟨s, ?_, ?_⟩
          · rw [hsub]; exact hs
          · have hw_eq :
                wTail rest res.tList (res.kList[m']'(by rw [res.hk_len]; exact hm')) j' m' =
                wTail (p :: rest) tList' (kList'[m' + 1]'(by simp [kList', res.hk_len]; exact hm')) (j' + 1) (m' + 1) := by
              simp only [wTail, tList', kList', List.getElem_cons_succ]
              rw [hsub]
              congr 1
              apply List.map_congr_left
              intro idx _
              have hidx : j' + 1 + 1 + idx = (j' + 1 + idx) + 1 := by omega
              rw [hidx]; simp
            rw [← hw_eq]
            exact hact

/-! ## 5. Record-dominating bin selection (`select`) and `window_count` -/

/-- Select h strictly increasing positions in [start, start + 2^t) (when A + h <= t)
    such that each chosen entry dominates all entries from itself through the last
    chosen position. -/
theorem select (t A h start : Nat) (seq : Nat → Nat)
    (budget : A + h ≤ t)
    (bounds : ∀ x, start ≤ x → x < start + 2 ^ t → 1 ≤ seq x ∧ seq x ≤ A) :
    ∃ f : Nat → Nat,
      (∀ i < h, start ≤ f i ∧ f i < start + 2 ^ t) ∧
      (∀ i j, i < j → j < h → f i < f j) ∧
      (∀ i j x, i < h → j < h → f i ≤ x → x ≤ f j → seq x ≤ seq (f i)) := by
  induction t generalizing A h start with
  | zero =>
    have := bounds start (by omega) (by simp)
    omega
  | succ t ih =>
    rw [Nat.pow_succ] at bounds ⊢
    cases h with
    | zero => exact ⟨fun _ => start, by simp⟩
    | succ h =>
      by_cases top : ∃ y, start ≤ y ∧ y < start + 2 ^ t ∧ seq y = A
      · obtain ⟨y, yl, yu, val⟩ := top
        obtain ⟨g, fit, strict, recs⟩ := ih A h (start + 2 ^ t)
          (by omega) (fun x l u => bounds x (by omega) (by omega))
        let f : Nat → Nat := fun i => match i with
          | 0 => y
          | j + 1 => g j
        have loc : ∀ i < h + 1, start ≤ f i ∧ f i < start + 2 ^ t * 2 := by
          intro i hi
          cases i with
          | zero => change start ≤ y ∧ y < _; omega
          | succ i =>
            have := fit i (by omega)
            change start ≤ g i ∧ g i < _
            omega
        refine ⟨f, loc, ?_, ?_⟩
        · intro i j lt up
          cases j with
          | zero => omega
          | succ j =>
            cases i with
            | zero =>
              have := fit j (by omega)
              change y < g j
              omega
            | succ i => exact strict i j (by omega) (by omega)
        · intro i j x hi hj le ge
          cases i with
          | zero =>
            have ix := loc 0 hi
            have jx := loc j hj
            have := bounds x (by omega) (by omega)
            change seq x ≤ seq y
            omega
          | succ i =>
            cases j with
            | zero =>
              have := fit i (by omega)
              change g i ≤ x at le
              change x ≤ y at ge
              omega
            | succ j => exact recs i j x (by omega) (by omega) le ge
      · have pos := bounds start (by omega)
          (by have : 0 < (2 : Nat) ^ t := Nat.pow_pos (by decide); omega)
        obtain ⟨f, loc, strict, recs⟩ :=
          ih (A - 1) (h + 1) start (by omega) (by
            intro x l u
            have := bounds x l (by omega)
            have ne : seq x ≠ A := fun eq => top ⟨x, l, u, eq⟩
            omega)
        refine ⟨f, ?_, strict, recs⟩
        intro i hi
        have := loc i hi
        omega

def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

theorem pair_count {α β : Type} (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

theorem member_pairs {α β : Type} (xs : List α) (ys : List β) (p : α × β) :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p; simp [pairs]

theorem unique_pairs {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
    change ((ys.map (fun y => (x, y))) ++ pairs xs ys).Nodup
    rw [List.Nodup, List.pairwise_append]
    refine ⟨?_, ih ht, ?_⟩
    · rw [List.pairwise_map]; simpa [List.Nodup, ne_eq] using hy
    · intro a ha b hb eq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      subst b
      exact hn ((member_pairs xs ys (x, u)).mp hb).1

/-- Window double-counting lemma. -/
theorem window_count (ps T : List Nat) (B J W : Nat) (D : Nat → Nat)
    (code delta : Nat → Nat → Nat) (distinct : ps.Nodup)
    (hits : ∀ p ∈ ps, ∀ r < B,
      let s := code p r
      s < J ∧ p + 1 + r + delta p s ∈ T ∧
        D s ≤ delta p s ∧ r + delta p s < D s + W) :
    ps.length * B ≤ J * (T.length * W) := by
  let encode : Nat × Nat → Nat × Nat × Nat := fun (p, r) =>
    let s := code p r
    (s, p + 1 + r + delta p s, r + delta p s - D s)
  let source := pairs ps (List.range B)
  let target := pairs (List.range J) (pairs T (List.range W))
  have incl : ∀ z ∈ source.map encode, z ∈ target := by
    intro z hz
    obtain ⟨⟨p, r⟩, hpr, rfl⟩ := List.mem_map.mp hz
    simp only [source, member_pairs, List.mem_range] at hpr
    have hit := hits p hpr.1 r hpr.2
    simp only [target, member_pairs, encode, List.mem_range]
    exact ⟨hit.1, hit.2.1, by dsimp at hit; omega⟩
  have nd : (source.map encode).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have src : source.Nodup := unique_pairs distinct List.nodup_range
    apply List.Pairwise.imp_of_mem _ src
    rintro ⟨p, r⟩ ⟨q, t⟩ hp hq ne eq
    simp only [source, member_pairs, List.mem_range] at hp hq
    have h := hits p hp.1 r hp.2
    have g := hits q hq.1 t hq.2
    simp only [encode, Prod.mk.injEq] at eq
    dsimp only at h g
    obtain ⟨same, e1, e2⟩ := eq
    rw [same] at h e1 e2
    have pq : p = q := by omega
    subst q
    have rt : r = t := by omega
    exact ne (by rw [rt])
  have h := nodup_le_of_subset (source.map encode) target nd incl
  simpa only [source, target, List.length_map, pair_count, List.length_range] using h

/-- Ceiling-root step: an integer `R` that stands in for `(2n)^(1/A)`. -/
theorem exists_ceilRoot (n A : Nat) (hn : 1 ≤ n) (hA : 1 ≤ A) :
    ∃ R : Nat, 2 ≤ R ∧ 2 * n ≤ R ^ A ∧ R ^ A ≤ 3 ^ A * n := by
  have hex : ∃ R ≤ 2 * n, 2 * n ≤ R ^ A := by
    refine ⟨2 * n, Nat.le_refl _, ?_⟩
    have h1 : (2 * n) ^ 1 ≤ (2 * n) ^ A := Nat.pow_le_pow_right (by omega) hA
    simpa using h1
  have hleast : ∀ B, (∃ R ≤ B, 2 * n ≤ R ^ A) →
      ∃ R ≤ B, 2 * n ≤ R ^ A ∧ ∀ R' < R, R' ^ A < 2 * n := by
    intro B
    induction B with
    | zero =>
      intro ⟨R, hR, hpow⟩
      exact ⟨0, Nat.le_refl 0, (by omega : R = 0) ▸ hpow, fun _ h => by omega⟩
    | succ B ih =>
      intro ⟨R, hR, hpow⟩
      by_cases hprev : ∃ R' ≤ B, 2 * n ≤ R' ^ A
      · obtain ⟨R0, hR0, hp0, hm0⟩ := ih hprev
        exact ⟨R0, by omega, hp0, hm0⟩
      · refine ⟨B + 1, Nat.le_refl _, ?_, ?_⟩
        · have : R = B + 1 := by
            by_cases hle : R ≤ B
            · exact absurd ⟨R, hle, hpow⟩ hprev
            · omega
          exact this ▸ hpow
        · intro R' hR'
          by_cases hge : 2 * n ≤ R' ^ A
          · exact absurd ⟨R', by omega, hge⟩ hprev
          · omega
  obtain ⟨R, _, hge, hmin⟩ := hleast (2 * n) hex
  have hR2 : 2 ≤ R := by
    by_cases hlt : R < 2
    · have : R = 0 ∨ R = 1 := by omega
      rcases this with rfl | rfl
      · have : 0 ^ A = 0 := Nat.zero_pow (by omega)
        omega
      · simp at hge; omega
    · omega
  refine ⟨R, hR2, hge, ?_⟩
  by_cases hA1 : A = 1
  · subst hA1
    have hlt : R - 1 < 2 * n := by simpa using hmin (R - 1) (by omega)
    simp; omega
  · have hA2 : 2 ≤ A := by omega
    have hprev : (R - 1) ^ A < 2 * n := hmin (R - 1) (by omega)
    have hR_le : R ≤ 2 * (R - 1) := by omega
    have hpow1 : R ^ A ≤ (2 * (R - 1)) ^ A := Nat.pow_le_pow_left hR_le A
    rw [Nat.mul_pow] at hpow1
    have hpow2 : 2 ^ A * (R - 1) ^ A ≤ 2 ^ A * (2 * n) := Nat.mul_le_mul_left _ (Nat.le_of_lt hprev)
    have h23 : ∀ k, 2 ≤ k → 2 ^ k * 2 ≤ 3 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk1 : k = 1
        · subst hk1; decide
        · have ih' := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
    have h2A : 2 ^ A * 2 ≤ 3 ^ A := h23 A hA2
    have hmul : 2 ^ A * (2 * n) ≤ 3 ^ A * n := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n h2A
    omega

/-- Binning step: places `N` between two consecutive powers of `R`. -/
theorem exists_bin (R A N : Nat) (_hR : 1 ≤ R) (hA : 1 ≤ A) (hN1 : 1 ≤ N) (hNA : N ≤ R ^ A) :
    ∃ a : Nat, 1 ≤ a ∧ a ≤ A ∧ R ^ (a - 1) ≤ N ∧ N ≤ R ^ a := by
  have hleast : ∀ B, 1 ≤ B → N ≤ R ^ B →
      ∃ a : Nat, 1 ≤ a ∧ a ≤ B ∧ R ^ (a - 1) ≤ N ∧ N ≤ R ^ a := by
    intro B
    induction B with
    | zero => intro h; omega
    | succ B ih =>
      intro _ hle
      by_cases hB0 : B = 0
      · subst hB0; exact ⟨1, by omega, by omega, by simpa using hN1, hle⟩
      · by_cases hprev : N ≤ R ^ B
        · obtain ⟨a, ha1, haB, hlo, hhi⟩ := ih (by omega) hprev
          exact ⟨a, ha1, by omega, hlo, hhi⟩
        · exact ⟨B + 1, by omega, Nat.le_refl _, by simp; omega, hle⟩
  exact hleast A hA hNA

/-! ## 6. Backwards suffix decoding over all tuples [1, M]^K -/

def allTuples (M : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | K + 1 => (List.range M).flatMap fun a => (allTuples M K).map fun t => (a + 1) :: t

theorem allTuples_length (M K : Nat) : (allTuples M K).length = M ^ K := by
  induction K with
  | zero => simp [allTuples]
  | succ K ih =>
    simp only [allTuples, Nat.pow_succ]
    have hflat : ∀ (L : List Nat),
        (L.flatMap fun a => (allTuples M K).map fun t => (a + 1) :: t).length =
        L.length * (allTuples M K).length := by
      intro L; induction L with
      | nil => simp
      | cons _ _ ihL =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ihL, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    rw [hflat, List.length_range, ih, Nat.mul_comm]

theorem allTuples_nodup (M K : Nat) : (allTuples M K).Nodup := by
  induction K with
  | zero => simp [allTuples]
  | succ K ih =>
    simp only [allTuples]
    have hgen : ∀ (L : List Nat), L.Nodup →
        (L.flatMap fun a => (allTuples M K).map fun t => (a + 1) :: t).Nodup := by
      intro L hnd
      induction L with
      | nil => simp
      | cons a as ihL =>
        have ⟨hanot, has⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihL has, ?_⟩
        · apply nodup_map_on _ ih
          intro x _ y _ h; cases h; rfl
        · intro u hu v hv heq
          subst heq
          obtain ⟨t1, _, rfl⟩ := List.mem_map.mp hu
          obtain ⟨a2, ha2, hv'⟩ := List.mem_flatMap.mp hv
          obtain ⟨t2, _, h2⟩ := List.mem_map.mp hv'
          have : a2 = a := by cases h2; omega
          exact hanot (this ▸ ha2)
    exact hgen (List.range M) List.nodup_range

theorem allTuples_spec (M K : Nat) :
    ∀ v ∈ allTuples M K, v.length = K ∧ ∀ x ∈ v, 1 ≤ x ∧ x ≤ M := by
  induction K with
  | zero =>
    intro v hv; simp [allTuples] at hv; subst hv; simp
  | succ K ih =>
    intro v hv
    obtain ⟨a, ha, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv'
    have ⟨htlen, htx⟩ := ih t ht
    have ha' := List.mem_range.mp ha
    refine ⟨by simp [htlen], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · exact htx x hxt

theorem mem_allTuples (M K : Nat) (v : List Nat)
    (hlen : v.length = K) (hb : ∀ x ∈ v, 1 ≤ x ∧ x ≤ M) : v ∈ allTuples M K := by
  induction K generalizing v with
  | zero =>
    cases v with
    | nil => simp [allTuples]
    | cons _ _ => simp at hlen
  | succ K ih =>
    cases v with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons] at hlen
      have ⟨ha1, haM⟩ := hb a (by simp)
      refine List.mem_flatMap.mpr ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
      refine List.mem_map.mpr ⟨as, ih as (by omega) (fun x hx => hb x (by simp [hx])), ?_⟩
      have : a - 1 + 1 = a := by omega
      rw [this]

/-- All `K^h` tuples of length `h` with entries in `[0, K-1]`, for enumerating selected indices. -/
def allIdxTuples (K : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | h + 1 => (List.range K).flatMap fun a => (allIdxTuples K h).map fun t => a :: t

theorem allIdxTuples_length (K h : Nat) : (allIdxTuples K h).length = K ^ h := by
  induction h with
  | zero => simp [allIdxTuples]
  | succ h ih =>
    simp only [allIdxTuples, Nat.pow_succ]
    have hflat : ∀ (L : List Nat),
        (L.flatMap fun a => (allIdxTuples K h).map fun t => a :: t).length =
        L.length * (allIdxTuples K h).length := by
      intro L; induction L with
      | nil => simp
      | cons _ _ ihL =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ihL, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    rw [hflat, List.length_range, ih, Nat.mul_comm]

theorem mem_allIdxTuples (K h : Nat) (v : List Nat)
    (hlen : v.length = h) (hb : ∀ x ∈ v, x < K) : v ∈ allIdxTuples K h := by
  induction h generalizing v with
  | zero =>
    cases v with
    | nil => simp [allIdxTuples]
    | cons _ _ => simp at hlen
  | succ h ih =>
    cases v with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons] at hlen
      refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (hb a (by simp)), ?_⟩
      exact List.mem_map.mpr ⟨as, ih as (by omega) (fun x hx => hb x (by simp [hx])), rfl⟩

/-- Simple deduplication helper preserving membership and yielding Nodup. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

theorem mem_dedupList {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a as ih =>
    by_cases h : a ∈ as
    · simp only [dedupList, h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact h
        · exact hx
    · simp [dedupList, h, ih]

theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons a as ih =>
    by_cases h : a ∈ as
    · simp only [dedupList, h, ↓reduceIte]; exact ih
    · simp only [dedupList, h, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h ((mem_dedupList as a).mp hm), ih⟩

theorem dedupList_length_eq_of_nodup {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) :
    (dedupList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ⟨hanot, has⟩ := List.nodup_cons.mp hnd
    simp [dedupList, hanot, ih has]

/-- Backwards suffix-decoding fiber bound for a fixed set S of K-tuples in [1, M]^K
    sharing a fixed set `idxs` of h selected indices in [0, K-1] where each selected
    position j allows at most `C` prefixes p for every fixed suffix `tail`. -/
theorem backwards_suffix_bound (K M h C : Nat) (idxs : List Nat) (S : List (List Nat))
    (hndS : S.Nodup)
    (hS_spec : ∀ v ∈ S, v.length = K ∧ ∀ x ∈ v, 1 ≤ x ∧ x ≤ M)
    (hidxs_nd : idxs.Nodup) (hidxs_len : idxs.length = h) (hidxs_lt : ∀ x ∈ idxs, x < K)
    (hstep_sel : ∀ r, r ∈ idxs → ∀ (tail : List Nat),
      let ps := dedupList ((S.filter (fun v => decide (v.drop (r + 1) = tail))).map (fun v => v.getD r 0))
      ps.length ≤ C) :
    S.length ≤ M ^ (K - h) * C ^ h := by
  let sufSet (r : Nat) : List (List Nat) := dedupList (S.map (fun v => v.drop r))
  let selCnt (r : Nat) : Nat := (idxs.filter (fun x => decide (r ≤ x))).length
  have hsel_le : ∀ q ≤ K, selCnt (K - q) ≤ q := by
    intro q hq
    have hsub : ∀ x ∈ idxs.filter (fun x => decide (K - q ≤ x)),
        x ∈ (List.range q).map (fun t => K - q + t) := by
      intro x hx
      have ⟨hxi, hxge⟩ := List.mem_filter.mp hx
      have hxlt := hidxs_lt x hxi
      have hge := of_decide_eq_true hxge
      exact List.mem_map.mpr ⟨x - (K - q), List.mem_range.mpr (by omega), by omega⟩
    have hcard := nodup_le_of_subset _ _ (nodup_filter _ hidxs_nd) hsub
    simpa [selCnt] using hcard
  have hind : ∀ q ≤ K, (sufSet (K - q)).length ≤ M ^ (q - selCnt (K - q)) * C ^ (selCnt (K - q)) := by
    intro q
    induction q with
    | zero =>
      intro _
      have hsub : ∀ u ∈ sufSet K, u ∈ ([[]] : List (List Nat)) := by
        intro u hu
        obtain ⟨v, hvS, rfl⟩ := List.mem_map.mp ((mem_dedupList _ u).mp hu)
        have hvlen := (hS_spec v hvS).1
        simp [List.drop_eq_nil_iff, hvlen]
      have hcard := nodup_le_of_subset (sufSet K) [[]] (nodup_dedupList _) hsub
      have hsel0 : selCnt K = 0 := by
        cases hf : idxs.filter (fun x => decide (K ≤ x)) with
        | nil => simp [selCnt, hf]
        | cons x _ =>
          have hx : x ∈ idxs.filter (fun x => decide (K ≤ x)) := by rw [hf]; simp
          have ⟨hxi, hxge⟩ := List.mem_filter.mp hx
          have := hidxs_lt x hxi
          have := of_decide_eq_true hxge
          omega
      simp only [Nat.sub_zero, hsel0, Nat.pow_zero, Nat.mul_one] at hcard ⊢
      exact hcard
    | succ q ih =>
      intro hqK
      let r := K - (q + 1)
      have hr_lt : r < K := by omega
      have hr_succ : r + 1 = K - q := by omega
      have hih := ih (by omega)
      -- Bound sufSet r by summing fibers over tail in sufSet (r + 1)
      let fiber (tail : List Nat) : List Nat :=
        dedupList ((S.filter (fun v => decide (v.drop (r + 1) = tail))).map (fun v => v.getD r 0))
      have hsub_u : ∀ u ∈ sufSet r,
          u ∈ (sufSet (r + 1)).flatMap (fun tail => (fiber tail).map (fun p => p :: tail)) := by
        intro u hu
        obtain ⟨v, hvS, rfl⟩ := List.mem_map.mp ((mem_dedupList _ u).mp hu)
        have hvlen := (hS_spec v hvS).1
        have hrv : r < v.length := by omega
        have hdrop_eq : v.drop r = v[r]'hrv :: v.drop (r + 1) := List.drop_eq_getElem_cons hrv
        have hgetD : v.getD r 0 = v[r]'hrv := by simp [List.getD_eq_getElem?_getD, hrv]
        refine List.mem_flatMap.mpr ⟨v.drop (r + 1), ?_, ?_⟩
        · exact (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨v, hvS, rfl⟩)
        · refine List.mem_map.mpr ⟨v.getD r 0, ?_, by rw [hgetD, hdrop_eq]⟩
          exact (mem_dedupList _ _).mpr
            (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hvS, by simp⟩, rfl⟩)
      have hcard_r := nodup_le_of_subset (sufSet r) _ (nodup_dedupList _) hsub_u
      have hflat_le : ∀ (B : Nat), (∀ tail ∈ sufSet (r + 1), (fiber tail).length ≤ B) →
          ((sufSet (r + 1)).flatMap (fun tail => (fiber tail).map (fun p => p :: tail))).length ≤
          (sufSet (r + 1)).length * B := by
        intro B hB
        have hgen : ∀ (L' : List (List Nat)), (∀ t ∈ L', (fiber t).length ≤ B) →
            (L'.flatMap (fun tail => (fiber tail).map (fun p => p :: tail))).length ≤ L'.length * B := by
          intro L' hL'
          induction L' with
          | nil => simp
          | cons t ts ihL =>
            have ht := hL' t (by simp)
            have hts := ihL (fun x hx => hL' x (by simp [hx]))
            rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
            omega
        exact hgen (sufSet (r + 1)) hB
      -- Relate selCnt r and selCnt (r + 1)
      have hsel_step : selCnt r = selCnt (r + 1) + (if r ∈ idxs then 1 else 0) := by
        have hgen : ∀ (L' : List Nat), L'.Nodup →
            (L'.filter (fun x => decide (r ≤ x))).length =
            (L'.filter (fun x => decide (r + 1 ≤ x))).length + (if r ∈ L' then 1 else 0) := by
          intro L' hnd
          induction L' with
          | nil => simp
          | cons x xs ihL =>
            have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
            have ih' := ihL hxs
            by_cases hxr : x = r
            · subst hxr
              simp [hxnot, ih']
            · have hrx : r ≠ x := fun e => hxr e.symm
              by_cases hlt : r < x
              · have h1 : decide (r ≤ x) = true := decide_eq_true (by omega)
                have h2 : decide (r + 1 ≤ x) = true := decide_eq_true (by omega)
                by_cases hmem : r ∈ xs <;> simp [h1, h2, hrx, hmem, ih'] <;> omega
              · have h1 : decide (r ≤ x) = false := decide_eq_false (by omega)
                have h2 : decide (r + 1 ≤ x) = false := decide_eq_false (by omega)
                by_cases hmem : r ∈ xs <;> simp [h1, h2, hrx, hmem, ih']
        exact hgen idxs hidxs_nd
      have hsel_q := hsel_le q (by omega)
      by_cases hrin : r ∈ idxs
      · have hB : ∀ tail ∈ sufSet (r + 1), (fiber tail).length ≤ C := fun tail _ => hstep_sel r hrin tail
        have hle1 := Nat.le_trans hcard_r (hflat_le C hB)
        rw [hr_succ] at hle1 hsel_step
        have hsel_eq : selCnt r = selCnt (K - q) + 1 := by simpa [hrin] using hsel_step
        have hsub_eq : q + 1 - (selCnt (K - q) + 1) = q - selCnt (K - q) := by omega
        have hmul := Nat.mul_le_mul_right C hih
        change (sufSet r).length ≤ M ^ (q + 1 - selCnt r) * C ^ (selCnt r)
        rw [hsel_eq, hsub_eq, Nat.pow_succ, ← Nat.mul_assoc]
        exact Nat.le_trans hle1 hmul
      · have hB : ∀ tail ∈ sufSet (r + 1), (fiber tail).length ≤ M := by
          intro tail _
          have hsub_p : ∀ p ∈ fiber tail, p ∈ (List.range M).map (· + 1) := by
            intro p hp
            obtain ⟨v, hvF, rfl⟩ := List.mem_map.mp ((mem_dedupList _ p).mp hp)
            have hvS := (List.mem_filter.mp hvF).1
            have ⟨hvlen, hvb⟩ := hS_spec v hvS
            have hrv : r < v.length := by omega
            have hgetD : v.getD r 0 = v[r]'hrv := by simp [List.getD_eq_getElem?_getD, hrv]
            have ⟨hp1, hpM⟩ := hvb (v[r]'hrv) (List.getElem_mem hrv)
            rw [hgetD]
            exact List.mem_map.mpr ⟨v[r]'hrv - 1, List.mem_range.mpr (by omega), by omega⟩
          have hc := nodup_le_of_subset (fiber tail) _ (nodup_dedupList _) hsub_p
          simpa using hc
        have hle1 := Nat.le_trans hcard_r (hflat_le M hB)
        rw [hr_succ] at hle1 hsel_step
        have hsel_eq : selCnt r = selCnt (K - q) := by simpa [hrin] using hsel_step
        have hsub_eq : q + 1 - selCnt (K - q) = (q - selCnt (K - q)) + 1 := by omega
        have hmul := Nat.mul_le_mul_right M hih
        change (sufSet r).length ≤ M ^ (q + 1 - selCnt r) * C ^ (selCnt r)
        rw [hsel_eq, hsub_eq, Nat.pow_succ]
        have hcomm : M ^ (q - selCnt (K - q)) * C ^ selCnt (K - q) * M =
            M ^ (q - selCnt (K - q)) * M * C ^ selCnt (K - q) := by
          rw [Nat.mul_right_comm]
        rw [hcomm] at hmul
        exact Nat.le_trans hle1 hmul
  have hfinal := hind K (Nat.le_refl K)
  have hsel0 : selCnt 0 = h := by
    have hall : idxs.filter (fun x => decide (0 ≤ x)) = idxs := by
      induction idxs with
      | nil => rfl
      | cons x xs _ => rw [List.filter_cons]; simp
    dsimp only [selCnt]
    rw [hall, hidxs_len]
  have hsuf0 : (sufSet 0).length = S.length := by
    have hmap : S.map (fun v => v.drop 0) = S := by
      induction S with | nil => rfl | cons x xs ih => simp
    simp only [sufSet, hmap]
    exact dedupList_length_eq_of_nodup S hndS
  simpa only [Nat.sub_self, hsuf0, hsel0] using hfinal

/-- Sum of fiber lengths across a finite covering tag list. -/
theorem length_le_of_tag_cover {α β : Type} [DecidableEq β]
    (xs : List α) (tags : List β) (tagOf : α → β) (bound : Nat)
    (hcov : ∀ x ∈ xs, tagOf x ∈ tags)
    (hfiber : ∀ t ∈ tags, (xs.filter (fun x => decide (tagOf x = t))).length ≤ bound) :
    xs.length ≤ tags.length * bound := by
  induction tags generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x _ => exact absurd (hcov x (by simp)) (by simp)
  | cons t ts ih =>
    let xs_t := xs.filter (fun x => decide (tagOf x = t))
    let xs_rest := xs.filter (fun x => !decide (tagOf x = t))
    have hsplit : xs_t.length + xs_rest.length = xs.length :=
      filter_len_add_not xs (fun x => decide (tagOf x = t))
    have ht_le : xs_t.length ≤ bound := hfiber t (by simp)
    have hcov_rest : ∀ x ∈ xs_rest, tagOf x ∈ ts := by
      intro x hx
      have ⟨hxs, hne⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hcov x hxs) with heq | hts
      · simp [heq] at hne
      · exact hts
    have hfib_rest : ∀ t' ∈ ts, (xs_rest.filter (fun x => decide (tagOf x = t'))).length ≤ bound := by
      intro t' ht'
      have hsub : (xs_rest.filter (fun x => decide (tagOf x = t'))).length ≤
          (xs.filter (fun x => decide (tagOf x = t'))).length := by
        have hgen : ∀ (L' : List α) (p q : α → Bool),
            ((L'.filter p).filter q).length ≤ (L'.filter q).length := by
          intro L' p q
          induction L' with
          | nil => simp
          | cons a as ihL =>
            cases hp : p a
            · rw [List.filter_cons, hp]; simp only [Bool.false_eq_true, ↓reduceIte]
              cases hq : q a <;> rw [List.filter_cons, hq] <;>
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
            · rw [List.filter_cons, hp]; simp only [↓reduceIte]
              cases hq : q a <;> rw [List.filter_cons, List.filter_cons, hq] <;>
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
        exact hgen xs _ _
      exact Nat.le_trans hsub (hfiber t' (by simp [ht']))
    have hih := ih xs_rest hcov_rest hfib_rest
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-! ## 7. Final End-to-End Theorems (`records_lie_deg` and `records_lie`) -/

/-- Auxiliary inequality: A <= 4 ^ A for every natural number A. -/
theorem le_four_pow (A : Nat) : A ≤ 4 ^ A := by
  induction A with
  | zero => decide
  | succ A ih =>
    have h1 : 1 ≤ 4 ^ A := Nat.one_le_pow A 4 (by decide)
    rw [Nat.pow_succ]
    omega

/-- Exact integer arithmetic step for the records bound: from
      M^K <= K^A * A^A * n^2 * M^(K-A) * (2^K * (K+1) * n * R)^A,
      c <= 4 * K * M, K = 4^A, R^A <= 3^A * n,
    deduce
      c^A <= (12 * A * K * K * (K + 1) * 2^K)^A * n^(A + 3). -/
theorem records_final_arith (A n c M R : Nat)
    (_hA : 1 ≤ A) (_hn : 1 ≤ n)
    (hM_pos : 1 ≤ M) (hcM : c ≤ 4 * (4 ^ A) * M)
    (hRA : R ^ A ≤ 3 ^ A * n)
    (hmain : M ^ (4 ^ A) ≤
      (4 ^ A) ^ A * A ^ A * (n * n) * M ^ (4 ^ A - A) *
      (2 ^ (4 ^ A) * (4 ^ A + 1) * n * R) ^ A) :
    let K := 4 ^ A
    c ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3) := by
  intro K
  have hK_ge_A : A ≤ K := le_four_pow A
  -- Cancel M^(K - A) >= 1 from hmain
  have hMkA_pos : 0 < M ^ (K - A) := Nat.pow_pos (by omega)
  have hsplit_M : M ^ K = M ^ A * M ^ (K - A) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hK_ge_A]
  have hmain_re : M ^ A * M ^ (K - A) ≤
      (K ^ A * A ^ A * (n * n) * (2 ^ K * (K + 1) * n * R) ^ A) * M ^ (K - A) := by
    rw [← hsplit_M]
    calc M ^ K
        ≤ K ^ A * A ^ A * (n * n) * M ^ (K - A) * (2 ^ K * (K + 1) * n * R) ^ A := hmain
      _ = (K ^ A * A ^ A * (n * n) * (2 ^ K * (K + 1) * n * R) ^ A) * M ^ (K - A) := by
          rw [Nat.mul_right_comm]
  have hMA : M ^ A ≤ K ^ A * A ^ A * (n * n) * (2 ^ K * (K + 1) * n * R) ^ A :=
    Nat.le_of_mul_le_mul_right hmain_re hMkA_pos
  -- Multiply by (4 * K)^A and combine factors
  have hc_pow : c ^ A ≤ (4 * K) ^ A * M ^ A := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hcM A
  have hstep1 : (4 * K) ^ A * M ^ A ≤
      (4 * K) ^ A * (K ^ A * A ^ A * (n * n) * (2 ^ K * (K + 1) * n * R) ^ A) :=
    Nat.mul_le_mul_left _ hMA
  have hpow_split : (2 ^ K * (K + 1) * n * R) ^ A = (2 ^ K * (K + 1)) ^ A * n ^ A * R ^ A := by
    rw [Nat.mul_pow, Nat.mul_pow]
  have hcomb :
      (4 * K) ^ A * (K ^ A * A ^ A * (n * n) * ((2 ^ K * (K + 1)) ^ A * n ^ A * R ^ A)) =
      (4 * A * K * K * (K + 1) * 2 ^ K) ^ A * (n ^ A * (n * n)) * R ^ A := by
    have hbase : (4 * A * K * K * (K + 1) * 2 ^ K) ^ A =
        (4 * K) ^ A * K ^ A * A ^ A * (2 ^ K * (K + 1)) ^ A := by
      rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
      congr 1; ac_rfl
    rw [hbase]
    ac_rfl
  rw [hpow_split, hcomb] at hstep1
  have hstep2 :
      (4 * A * K * K * (K + 1) * 2 ^ K) ^ A * (n ^ A * (n * n)) * R ^ A ≤
      (4 * A * K * K * (K + 1) * 2 ^ K) ^ A * (n ^ A * (n * n)) * (3 ^ A * n) :=
    Nat.mul_le_mul_left _ hRA
  have hfinal_eq :
      (4 * A * K * K * (K + 1) * 2 ^ K) ^ A * (n ^ A * (n * n)) * (3 ^ A * n) =
      (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3) := by
    have h12 : (12 * A * K * K * (K + 1) * 2 ^ K) ^ A =
        (4 * A * K * K * (K + 1) * 2 ^ K) ^ A * 3 ^ A := by
      rw [← Nat.mul_pow]
      congr 1
      rw [show (12 : Nat) = 4 * 3 by decide]; ac_rfl
    have hn3 : n ^ (A + 3) = n ^ A * (n * n) * n := by
      rw [Nat.pow_add]
      have : n ^ 3 = (n * n) * n := by
        simp [Nat.pow_succ, Nat.mul_assoc]
      rw [this, ← Nat.mul_assoc]
    rw [h12, hn3]
    ac_rfl
  rw [hfinal_eq] at hstep2
  exact Nat.le_trans hc_pow (Nat.le_trans hstep1 hstep2)

/-- Small-class absorption (c < 8 * K * n): trivially satisfies the records class bound. -/
theorem records_short_case (A n c : Nat) (hA : 1 ≤ A) (hn : 1 ≤ n)
    (hshort : c < 8 * (4 ^ A) * n) :
    let K := 4 ^ A
    c ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3) := by
  intro K
  have hK1 : 1 ≤ K := Nat.one_le_pow A 4 (by decide)
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  have hcoeff : 8 * K ≤ 12 * A * K * K * (K + 1) * 2 ^ K := by
    have h1 : 8 * K ≤ 12 * K := by omega
    have h2 : 12 * K ≤ 12 * A * K := by
      have : 12 * 1 ≤ 12 * A := Nat.mul_le_mul_left 12 hA
      simpa using Nat.mul_le_mul_right K this
    have h3 : 12 * A * K ≤ 12 * A * K * K := by
      calc 12 * A * K = 12 * A * K * 1 := (Nat.mul_one _).symm
        _ ≤ 12 * A * K * K := Nat.mul_le_mul_left _ hK1
    have h4 : 12 * A * K * K ≤ 12 * A * K * K * (K + 1) := by
      calc 12 * A * K * K = 12 * A * K * K * 1 := (Nat.mul_one _).symm
        _ ≤ 12 * A * K * K * (K + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : 12 * A * K * K * (K + 1) ≤ 12 * A * K * K * (K + 1) * 2 ^ K := by
      calc 12 * A * K * K * (K + 1) = 12 * A * K * K * (K + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ 12 * A * K * K * (K + 1) * 2 ^ K := Nat.mul_le_mul_left _ h2K
    omega
  have hc_le : c ≤ (12 * A * K * K * (K + 1) * 2 ^ K) * n :=
    Nat.le_trans (Nat.le_of_lt hshort) (Nat.mul_le_mul_right n hcoeff)
  have hpow : c ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ A := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hc_le A
  have hnA : n ^ A ≤ n ^ (A + 3) := Nat.pow_le_pow_right hn (by omega)
  exact Nat.le_trans hpow (Nat.mul_le_mul_left _ hnA)

/-- End-to-end pure-kernel Lean 4 records-based Lie bound (degree-budget form):
    Requires only per-generator ordinary active-degree budgets |T_b| <= n and d <= n. -/
theorem records_lie_deg {d : Nat} (L : GradedLieRing d) (A n : Nat)
    (hA : 1 ≤ A) (hn : 1 ≤ n) (hdn : d ≤ n)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (word : List (Fin d)) (hnz : evalWord L word ≠ L.zero) :
    let K := 4 ^ A
    word.length ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3) := by
  classical
  intro K
  let c := word.length
  by_cases hshort : c < 8 * K * n
  · exact records_short_case A n c hA hn hshort
  · have hc_ge : 8 * K * n ≤ c := by omega
    have hK_pow2 : 2 ^ (2 * A) = K := by
      dsimp only [K]
      rw [Nat.pow_mul]
    have hK_ge_A : A ≤ K := le_four_pow A
    have hK_ge2 : 2 ≤ K := by
      have h1 : 4 ^ 1 ≤ 4 ^ A := Nat.pow_le_pow_right (by decide) hA
      dsimp only [K]; simp at h1; omega
    let M := c / (2 * K)
    have hM_ge : 4 * n ≤ M := by
      have : 2 * K * (4 * n) ≤ c := by
        have h8 : 2 * K * (4 * n) = 8 * K * n := by
          rw [show (8 : Nat) = 2 * 4 by decide]; ac_rfl
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
    have hM_pos : 1 ≤ M := by omega
    have hcM : c ≤ 4 * K * M := by
      have hrem : c < 2 * K * (M + 1) := by
        have hdiv := Nat.lt_div_mul_add (a := c) (b := 2 * K) (by omega)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * K) M]
        exact hdiv
      have h2K : 2 * K * (M + 1) ≤ 4 * K * M := by
        rw [Nat.mul_add, Nat.mul_one]
        have : 2 * K ≤ 2 * K * M := by
          calc 2 * K = 2 * K * 1 := (Nat.mul_one _).symm
            _ ≤ 2 * K * M := Nat.mul_le_mul_left _ hM_pos
        have : 4 * K * M = 2 * K * M + 2 * K * M := by
          rw [show 4 * K = 2 * K + 2 * K by omega, Nat.add_mul]
        omega
      omega
    -- Initial state from nonempty word
    cases hword : word with
    | nil => rw [hword] at hnz; exact absurd rfl hnz
    | cons a0 as0 =>
      let st0 : StageState L :=
        ⟨LinearCtx.id L, a0, as0, by rw [evalWord_combFrom, ← hword]; exact hnz⟩
      have hst0_k : st0.k = c := by simp [st0, StageState.k, c, hword]; omega
      have hbud0 : K * (M + 2 * n) + 2 ≤ st0.k := by
        have h2KM : 2 * K * M ≤ c := by
          have := Nat.div_mul_le_self c (2 * K)
          rw [Nat.mul_comm] at this; exact this
        have hmul : K * (M + 2 * n) = K * M + 2 * K * n := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K 2]
        rw [hst0_k, hmul]
        have h1 : 4 * (K * M) = 2 * (2 * K * M) := by simp only [← Nat.mul_assoc]
        have h2 : 4 * (2 * K * n) = 8 * K * n := by simp only [← Nat.mul_assoc]
        have h3 : 8 ≤ 8 * K * n := by
          have hKn : 1 ≤ K * n := by
            calc 1 = 1 * 1 := rfl
              _ ≤ K * n := Nat.mul_le_mul (by omega) hn
          have : 8 * 1 ≤ 8 * (K * n) := Nat.mul_le_mul_left 8 hKn
          rw [Nat.mul_assoc]; omega
        omega
      -- Canonical Tb list per generator
      let Tb (b : Fin d) : List Nat := Classical.choose (hDegRank b)
      have hTb_len : ∀ b, (Tb b).length ≤ n := fun b => (Classical.choose_spec (hDegRank b)).1
      have hTb_cov : ∀ b deg, L.ActiveDeg b deg → deg ∈ Tb b := fun b => (Classical.choose_spec (hDegRank b)).2
      -- Ceil root R >= 2 with 2*n <= R^A <= 3^A * n
      obtain ⟨R, hR2, h2n_RA, hRA_3n⟩ := exists_ceilRoot n A hn hA
      -- Build chain + RecordsLie.select for every tuple v in allTuples M K
      let allV := allTuples M K
      have hex_chain : ∀ v, v ∈ allV → Nonempty (ChainOut L n st0 v) := by
        intro v hv
        have ⟨hvlen, hvb⟩ := allTuples_spec M K v hv
        exact buildChain_exists L n M hDegRank v st0 hvb (by rw [hvlen]; exact hbud0)
      let chainOf (v : List Nat) (hv : v ∈ allV) : ChainOut L n st0 v :=
        Classical.choice (hex_chain v hv)
      -- For each v in allV, extract (idxs, bins, b, km) via RecordsLie.select
      have hex_tag : ∀ v (hv : v ∈ allV),
          let ch := chainOf v hv
          ∃ t : List Nat × List Nat × Fin d × Nat,
            let idxs := t.1
            let bins := t.2.1
            let b := t.2.2.1
            let km := t.2.2.2
            idxs.length = A ∧ idxs.Nodup ∧ (∀ x ∈ idxs, x < K) ∧
            bins.length = A ∧ (∀ a ∈ bins, 1 ≤ a ∧ a ≤ A) ∧
            (∃ hm : idxs.getD (A - 1) 0 < K,
              b = ch.bList[idxs.getD (A - 1) 0]'(by rw [ch.hb_len, (allTuples_spec M K v hv).1]; exact hm) ∧
              km = ch.kList[idxs.getD (A - 1) 0]'(by rw [ch.hk_len, (allTuples_spec M K v hv).1]; exact hm) ∧
              km ∈ Tb b ∧
              (∀ i, i < A →
                let r := idxs.getD i 0
                let a := bins.getD i 1
                1 ≤ a ∧ a ≤ A ∧ r ≤ idxs.getD (A - 1) 0 ∧
                R ^ (a - 1) ≤ ch.tList.getD r 0 + 1 ∧
                (∀ l, l < K → r ≤ l → l ≤ idxs.getD (A - 1) 0 →
                  ch.tList.getD l 0 + 1 ≤ R ^ a))) := by
        intro v hv
        let ch := chainOf v hv
        have hvlen : v.length = K := (allTuples_spec M K v hv).1
        have hbin_ex : ∀ x, x < K →
            ∃ a, 1 ≤ a ∧ a ≤ A ∧
              R ^ (a - 1) ≤ ch.tList.getD x 0 + 1 ∧
              ch.tList.getD x 0 + 1 ≤ R ^ a := by
          intro x hx
          have hN := ch.ht_lt x (by rw [ch.ht_len, hvlen]; exact hx)
          have hget : ch.tList.getD x 0 = ch.tList[x]'(by rw [ch.ht_len, hvlen]; exact hx) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ch.ht_len, hvlen]; exact hx)]; rfl
          rw [hget]
          exact exists_bin R A _ (by omega) hA (by omega) (Nat.le_trans hN h2n_RA)
        let seq (x : Nat) : Nat :=
          if hx : x < K then Classical.choose (hbin_ex x hx) else 1
        have hseq_spec : ∀ x (hx : x < K),
            1 ≤ seq x ∧ seq x ≤ A ∧
            R ^ (seq x - 1) ≤ ch.tList.getD x 0 + 1 ∧
            ch.tList.getD x 0 + 1 ≤ R ^ (seq x) := by
          intro x hx
          simp only [seq, hx, ↓reduceDIte]
          exact Classical.choose_spec (hbin_ex x hx)
        obtain ⟨f, hfit, hstrict, hbetween⟩ :=
          select (2 * A) A A 0 seq (by omega) (fun x _ hx => by
            simp only [Nat.zero_add, hK_pow2] at hx
            have hs := hseq_spec x hx
            exact ⟨hs.1, hs.2.1⟩)
        let idxs := (List.range A).map f
        let bins := (List.range A).map (fun i => seq (f i))
        have hidxs_len : idxs.length = A := by simp [idxs]
        have hbins_len : bins.length = A := by simp [bins]
        have hidxs_nd : idxs.Nodup := by
          apply nodup_map_on _ List.nodup_range
          intro i1 hi1 i2 hi2 heq
          have h1 := List.mem_range.mp hi1
          have h2 := List.mem_range.mp hi2
          by_cases hlt : i1 < i2
          · have := hstrict i1 i2 hlt h2; omega
          · by_cases hgt : i2 < i1
            · have := hstrict i2 i1 hgt h1; omega
            · omega
        have hidxs_lt : ∀ x ∈ idxs, x < K := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          have := hfit i (List.mem_range.mp hi)
          simpa [hK_pow2] using this.2
        have hbins_rng : ∀ a ∈ bins, 1 ≤ a ∧ a ≤ A := by
          intro a ha
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
          have hfi_lt : f i < K := by have := hfit i (List.mem_range.mp hi); simpa [hK_pow2] using this.2
          have hs := hseq_spec (f i) hfi_lt
          exact ⟨hs.1, hs.2.1⟩
        have hidxs_get : ∀ i < A, idxs.getD i 0 = f i := by
          intro i hi
          have hlt : i < idxs.length := by rw [hidxs_len]; exact hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp [idxs]
        have hbins_get : ∀ i < A, bins.getD i 1 = seq (f i) := by
          intro i hi
          have hlt : i < bins.length := by rw [hbins_len]; exact hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp [bins]
        have hlast_eq : idxs.getD (A - 1) 0 = f (A - 1) := hidxs_get (A - 1) (by omega)
        have hm_lt : idxs.getD (A - 1) 0 < K := by
          rw [hlast_eq]
          have := hfit (A - 1) (by omega)
          simpa [hK_pow2] using this.2
        let m := idxs.getD (A - 1) 0
        let b := ch.bList[m]'(by rw [ch.hb_len, hvlen]; exact hm_lt)
        let km := ch.kList[m]'(by rw [ch.hk_len, hvlen]; exact hm_lt)
        have hkm_mem : km ∈ Tb b := hTb_cov b km (ch.hActiveK m (by rw [hvlen]; exact hm_lt))
        refine ⟨(idxs, bins, b, km), hidxs_len, hidxs_nd, hidxs_lt, hbins_len, hbins_rng,
                hm_lt, rfl, rfl, hkm_mem, ?_⟩
        intro i hi
        dsimp only
        rw [hidxs_get i hi, hbins_get i hi, hlast_eq]
        have hfi_lt : f i < K := by have := hfit i hi; simpa [hK_pow2] using this.2
        have hle_m : f i ≤ f (A - 1) := by
          by_cases heq : i = A - 1
          · subst heq; exact Nat.le_refl _
          · exact Nat.le_of_lt (hstrict i (A - 1) (by omega) (by omega))
        have hs_fi := hseq_spec (f i) hfi_lt
        refine ⟨hs_fi.1, hs_fi.2.1, hle_m, hs_fi.2.2.1, ?_⟩
        intro l hl hfil hlm
        have hseq_le : seq l ≤ seq (f i) := hbetween i (A - 1) l hi (by omega) hfil hlm
        have hs_l := hseq_spec l hl
        exact Nat.le_trans hs_l.2.2.2 (Nat.pow_le_pow_right (by omega) hseq_le)
      -- Tag type: List Nat × List Nat × Fin d × Nat
      let tagOf (v : List Nat) : List Nat × List Nat × Fin d × Nat :=
        if hv : v ∈ allV then Classical.choose (hex_tag v hv) else ([], [], a0, 0)
      -- Build finite tag universe of size <= K^A * A^A * n^2
      let tagUniv : List (List Nat × List Nat × Fin d × Nat) :=
        (allIdxTuples K A).flatMap fun idxs =>
          (allTuples A A).flatMap fun bins =>
            (List.finRange d).flatMap fun b =>
              (Tb b).map fun km => (idxs, bins, b, km)
      have htagUniv_len : tagUniv.length ≤ K ^ A * A ^ A * (n * n) := by
        have hlen_flat : ∀ {α β : Type} (L : List α) (f : α → List β) (B : Nat),
            (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
          intro α β L f B hB
          induction L with
          | nil => simp
          | cons x xs ih =>
            have hx := hB x (by simp)
            have hxs := ih (fun y hy => hB y (by simp [hy]))
            rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            omega
        have h1 : tagUniv.length ≤ (allIdxTuples K A).length * ((allTuples A A).length * (d * n)) := by
          apply hlen_flat
          intro idxs _
          have h2 : ((allTuples A A).flatMap fun bins =>
              (List.finRange d).flatMap fun b => (Tb b).map fun km => (idxs, bins, b, km)).length ≤
              (allTuples A A).length * (d * n) := by
            apply hlen_flat
            intro bins _
            have h3 : ((List.finRange d).flatMap fun b => (Tb b).map fun km => (idxs, bins, b, km)).length ≤
                (List.finRange d).length * n := by
              apply hlen_flat
              intro b _; rw [List.length_map]; exact hTb_len b
            simpa [List.length_finRange] using h3
          exact h2
        rw [allIdxTuples_length, allTuples_length] at h1
        have hdn2 : d * n ≤ n * n := Nat.mul_le_mul_right n hdn
        have hmul : K ^ A * (A ^ A * (d * n)) ≤ K ^ A * A ^ A * (n * n) := by
          rw [Nat.mul_assoc (K ^ A) (A ^ A) (n * n)]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdn2)
        exact Nat.le_trans h1 hmul
      have htag_cov : ∀ v ∈ allV, tagOf v ∈ tagUniv := by
        intro v hv
        simp only [tagOf, hv, ↓reduceDIte]
        have hsp := Classical.choose_spec (hex_tag v hv)
        rcases hteq : Classical.choose (hex_tag v hv) with ⟨idxs, bins, b, km⟩
        rw [hteq] at hsp
        dsimp only at hsp
        refine List.mem_flatMap.mpr ⟨idxs, mem_allIdxTuples K A idxs hsp.1 hsp.2.2.1, ?_⟩
        refine List.mem_flatMap.mpr ⟨bins, mem_allTuples A A bins hsp.2.2.2.1 hsp.2.2.2.2.1, ?_⟩
        refine List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩
        obtain ⟨_, _, _, hkm_mem, _⟩ := hsp.2.2.2.2.2
        exact List.mem_map.mpr ⟨km, hkm_mem, rfl⟩
      -- Bound each tag fiber via backwards_suffix_bound + window_count (using per-index bin a_r)!
      let C := 2 ^ K * (K + 1) * n * R
      have hfiber_bound : ∀ t ∈ tagUniv,
          (allV.filter (fun v => decide (tagOf v = t))).length ≤ M ^ (K - A) * C ^ A := by
        intro t _
        let S := allV.filter (fun v => decide (tagOf v = t))
        cases hS : S with
        | nil => change S.length ≤ _; rw [hS]; simp
        | cons v0 vs0 =>
          have hv0S : v0 ∈ S := by rw [hS]; simp
          have ⟨hv0V, hv0t⟩ := List.mem_filter.mp hv0S
          have ht_eq : tagOf v0 = t := of_decide_eq_true hv0t
          subst ht_eq
          rcases t_def : tagOf v0 with ⟨idxs, bins, b, km⟩
          have htag_v : ∀ v (hv : v ∈ S),
              ∃ hvV : v ∈ allV,
                let ch := chainOf v hvV
                idxs.length = A ∧ idxs.Nodup ∧ (∀ x ∈ idxs, x < K) ∧
                bins.length = A ∧ (∀ a ∈ bins, 1 ≤ a ∧ a ≤ A) ∧
                ∃ hm : idxs.getD (A - 1) 0 < K,
                  b = ch.bList[idxs.getD (A - 1) 0]'(by rw [ch.hb_len, (allTuples_spec M K v hvV).1]; exact hm) ∧
                  km = ch.kList[idxs.getD (A - 1) 0]'(by rw [ch.hk_len, (allTuples_spec M K v hvV).1]; exact hm) ∧
                  km ∈ Tb b ∧
                  (∀ i, i < A →
                    let r := idxs.getD i 0
                    let a := bins.getD i 1
                    1 ≤ a ∧ a ≤ A ∧ r ≤ idxs.getD (A - 1) 0 ∧
                    R ^ (a - 1) ≤ ch.tList.getD r 0 + 1 ∧
                    (∀ l, l < K → r ≤ l → l ≤ idxs.getD (A - 1) 0 →
                      ch.tList.getD l 0 + 1 ≤ R ^ a)) := by
            intro v hvS
            have ⟨hvV, hvt⟩ := List.mem_filter.mp hvS
            have heq_t : tagOf v = (idxs, bins, b, km) := by rw [of_decide_eq_true hvt, t_def]
            simp only [tagOf, hvV, ↓reduceDIte] at heq_t
            have hsp := Classical.choose_spec (hex_tag v hvV)
            rw [heq_t] at hsp
            exact ⟨hvV, hsp⟩
          have ⟨_, hidxs_len, hidxs_nd, hidxs_lt, _, _, hm_lt, _, _, _, _⟩ := htag_v v0 hv0S
          have hS_goal : (allV.filter (fun v => decide (tagOf v = (idxs, bins, b, km)))).length = S.length := by
            simp [S, t_def]
          rw [hS_goal]
          apply backwards_suffix_bound K M A C idxs S (nodup_filter _ (allTuples_nodup M K))
            (fun v hv => allTuples_spec M K v (List.mem_filter.mp hv).1)
            hidxs_nd hidxs_len hidxs_lt
          intro r hr tail
          -- Find the unique index pos < A with idxs[pos] = r, and its fixed bin a := bins.getD pos 1
          obtain ⟨pos, hpos_len, hpos_eq⟩ := List.mem_iff_getElem.mp hr
          have hpos_A : pos < A := by omega
          have hpos_getD : idxs.getD pos 0 = r := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_len]
            exact hpos_eq
          let a := bins.getD pos 1
          have ha_bounds : 1 ≤ a ∧ a ≤ A := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hpos_spec⟩ := htag_v v0 hv0S
            have hs0 := hpos_spec pos hpos_A
            exact ⟨hs0.1, hs0.2.1⟩
          let ps := dedupList ((S.filter (fun v => decide (v.drop (r + 1) = tail))).map (fun v => v.getD r 0))
          let m := idxs.getD (A - 1) 0
          have hex_wp : ∀ p, p ∈ ps →
              ∃ v ∈ S, v.drop (r + 1) = tail ∧ v.getD r 0 = p := by
            intro p hp
            obtain ⟨v, hvF, hgp⟩ := List.mem_map.mp ((mem_dedupList _ p).mp hp)
            have ⟨hvS, hdrop⟩ := List.mem_filter.mp hvF
            exact ⟨v, hvS, of_decide_eq_true hdrop, hgp⟩
          let Dfn (s : Nat) : Nat := bitSumFrom 0 (pTail tail km (m - r)) s
          let deltaFn (p s : Nat) : Nat :=
            if hp : p ∈ ps then
              let v := Classical.choose (hex_wp p hp)
              have hvS : v ∈ S := (Classical.choose_spec (hex_wp p hp)).1
              let hvV : v ∈ allV := (List.mem_filter.mp hvS).1
              bitSumFrom 0 (wTail v (chainOf v hvV).tList km r m) s
            else 0
          have hwin_det : ∀ p (hp : p ∈ ps), ∀ r' < R ^ (a - 1),
              ∃ s : Nat, s < 2 ^ K ∧
                p + 1 + r' + deltaFn p s ∈ Tb b ∧
                Dfn s ≤ deltaFn p s ∧ r' + deltaFn p s < Dfn s + (K + 1) * R ^ a := by
            intro p hp r' hr'
            let v := Classical.choose (hex_wp p hp)
            have hv_spec := Classical.choose_spec (hex_wp p hp)
            have hvS : v ∈ S := hv_spec.1
            have hdrop : v.drop (r + 1) = tail := hv_spec.2.1
            have hgetp : v.getD r 0 = p := hv_spec.2.2
            obtain ⟨hvV, _, _, _, _, _, hm_lt', hb_eq, hkm_eq, _, hpos_spec⟩ := htag_v v hvS
            have hr_spec := hpos_spec pos hpos_A
            dsimp only at hr_spec
            rw [hpos_getD] at hr_spec
            obtain ⟨_, _, hrm, hNr_ge, hl_spec⟩ := hr_spec
            let ch := chainOf v hvV
            have hvlen : v.length = K := (allTuples_spec M K v hvV).1
            have hr_lt : r < K := hidxs_lt r hr
            have hgetTr : ch.tList.getD r 0 = ch.tList[r]'(by rw [ch.ht_len, hvlen]; exact hr_lt) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ch.ht_len, hvlen]; exact hr_lt)]; rfl
            have hr'_le_t : r' ≤ ch.tList[r]'(by rw [ch.ht_len, hvlen]; exact hr_lt) := by
              dsimp only [ch, a] at hgetTr hr' hNr_ge ⊢; rw [← hgetTr]; omega
            obtain ⟨s, hs_lt, hact⟩ := ch.hjacobi r m hrm (by rw [hvlen]; exact hm_lt') r' hr'_le_t
            have hs_K : s < 2 ^ K := Nat.lt_of_lt_of_le hs_lt (Nat.pow_le_pow_right (by omega) (by omega))
            have hvp : v[r]'(by omega) = p := by
              have h1 : v.getD r 0 = v[r]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              exact h1.symm.trans hgetp
            rw [hvp, ← hb_eq, ← hkm_eq] at hact
            have hdelta_eq : deltaFn p s = bitSumFrom 0 (wTail v ch.tList km r m) s := by
              simp only [deltaFn, hp, ↓reduceDIte]; rfl
            let ws := wTail v ch.tList km r m
            let ps_tail := pTail tail km (m - r)
            have hlen_eq : ps_tail.length = ws.length := by simp [ps_tail, pTail, ws, wTail]
            have hget_tail : ∀ idx < m - r, tail.getD idx 0 = v.getD (r + 1 + idx) 0 := by
              intro idx hidx
              rw [← hdrop]
              have h1 : r + 1 + idx < v.length := by omega
              have h2 : idx < (v.drop (r + 1)).length := by simp [List.length_drop]; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
              simp [List.getElem_drop]
            have hle_ws : ∀ idx (h1 : idx < ps_tail.length) (h2 : idx < ws.length),
                ps_tail[idx]'h1 ≤ ws[idx]'h2 := by
              intro idx h1 h2
              by_cases hlt : idx < m - r
              · have h1' : ps_tail[idx]'h1 = tail.getD idx 0 := by
                  simp only [ps_tail, pTail]; rw [List.getElem_append_left (by simp; exact hlt)]; simp
                have h2' : ws[idx]'h2 = v.getD (r + 1 + idx) 0 + ch.tList.getD (r + 1 + idx) 0 := by
                  simp only [ws, wTail]; rw [List.getElem_append_left (by simp; exact hlt)]; simp
                rw [h1', h2', hget_tail idx hlt]; omega
              · have hidx_eq : idx = m - r := by simp [ps_tail, pTail] at h1; omega
                subst hidx_eq
                have h1' : ps_tail[m - r]'h1 = km - 1 := by
                  simp only [ps_tail, pTail]; rw [List.getElem_append_right (by simp)]; simp
                have h2' : ws[m - r]'h2 = km - 1 := by
                  simp only [ws, wTail]; rw [List.getElem_append_right (by simp)]; simp
                rw [h1', h2']; exact Nat.le_refl _
            have hdiff_ws : ∀ idx (h1 : idx < ps_tail.length) (h2 : idx < ws.length),
                ws[idx]'h2 ≤ ps_tail[idx]'h1 + R ^ a := by
              intro idx h1 h2
              by_cases hlt : idx < m - r
              · have h1' : ps_tail[idx]'h1 = tail.getD idx 0 := by
                  simp only [ps_tail, pTail]; rw [List.getElem_append_left (by simp; exact hlt)]; simp
                have h2' : ws[idx]'h2 = v.getD (r + 1 + idx) 0 + ch.tList.getD (r + 1 + idx) 0 := by
                  simp only [ws, wTail]; rw [List.getElem_append_left (by simp; exact hlt)]; simp
                have hl_lt : r + 1 + idx < K := by omega
                have ht_le := hl_spec (r + 1 + idx) hl_lt (by omega) (by omega)
                rw [h1', h2', hget_tail idx hlt]; dsimp only [ch, a] at ht_le ⊢; omega
              · have hidx_eq : idx = m - r := by simp [ps_tail, pTail] at h1; omega
                subst hidx_eq
                have h1' : ps_tail[m - r]'h1 = km - 1 := by
                  simp only [ps_tail, pTail]; rw [List.getElem_append_right (by simp)]; simp
                have h2' : ws[m - r]'h2 = km - 1 := by
                  simp only [ws, wTail]; rw [List.getElem_append_right (by simp)]; simp
                rw [h1', h2']; omega
            have hD_le : Dfn s ≤ bitSumFrom 0 ws s := bitSumFrom_mono 0 ps_tail ws s hlen_eq hle_ws
            have hdiff := bitSumFrom_diff_le 0 ps_tail ws s (R ^ a) hlen_eq hdiff_ws
            have hlen_ps : ps_tail.length ≤ K := by simp [ps_tail, pTail]; omega
            have hr'_lt_Ra : r' < R ^ a :=
              Nat.lt_of_lt_of_le hr' (Nat.pow_le_pow_right (by omega) (by omega))
            have hKmul : ps_tail.length * R ^ a ≤ K * R ^ a := Nat.mul_le_mul_right _ hlen_ps
            have hK1 : (K + 1) * R ^ a = K * R ^ a + R ^ a := by rw [Nat.add_mul, Nat.one_mul]
            refine ⟨s, hs_K, ?_, ?_, ?_⟩
            · rw [hdelta_eq]; exact hTb_cov b _ hact
            · rw [hdelta_eq]; exact hD_le
            · rw [hdelta_eq]; dsimp only [Dfn, ws, ps_tail] at hdiff hKmul ⊢; omega
          let codeFn (p r' : Nat) : Nat :=
            if hpr : p ∈ ps ∧ r' < R ^ (a - 1) then Classical.choose (hwin_det p hpr.1 r' hpr.2) else 0
          have hwc := window_count ps (Tb b) (R ^ (a - 1)) (2 ^ K) ((K + 1) * R ^ a)
            Dfn codeFn deltaFn (nodup_dedupList _) (fun p hp r' hr' => by
              simp only [codeFn, hp, hr', and_self, ↓reduceDIte]
              exact Classical.choose_spec (hwin_det p hp r' hr'))
          -- Cancel R^(a - 1) >= 1 using R^a = R * R^(a - 1) and (Tb b).length <= n!
          have hRa_split : R ^ a = R * R ^ (a - 1) := by
            have h1 : R ^ a = R ^ ((a - 1) + 1) := congrArg (R ^ ·) (by omega)
            rw [h1, Nat.pow_succ, Nat.mul_comm]
          have hTb_n : (Tb b).length ≤ n := hTb_len b
          have hbound_mul : 2 ^ K * ((Tb b).length * ((K + 1) * R ^ a)) ≤ C * R ^ (a - 1) := by
            rw [hRa_split]
            have h1 : 2 ^ K * ((Tb b).length * ((K + 1) * (R * R ^ (a - 1)))) ≤
                2 ^ K * (n * ((K + 1) * (R * R ^ (a - 1)))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hTb_n)
            have heq : 2 ^ K * (n * ((K + 1) * (R * R ^ (a - 1)))) = C * R ^ (a - 1) := by
              dsimp only [C]; ac_rfl
            rw [heq] at h1; exact h1
          have hRpos : 0 < R ^ (a - 1) := Nat.pow_pos (by omega)
          exact Nat.le_of_mul_le_mul_right (Nat.le_trans hwc hbound_mul) hRpos
      -- Global cover bound: M^K <= tagUniv.length * (M^(K-A) * C^A)
      have hcov_all := length_le_of_tag_cover allV tagUniv tagOf (M ^ (K - A) * C ^ A) htag_cov hfiber_bound
      rw [allTuples_length] at hcov_all
      have hmain : M ^ K ≤ K ^ A * A ^ A * (n * n) * M ^ (K - A) * C ^ A := by
        calc M ^ K
            ≤ tagUniv.length * (M ^ (K - A) * C ^ A) := hcov_all
          _ ≤ (K ^ A * A ^ A * (n * n)) * (M ^ (K - A) * C ^ A) := Nat.mul_le_mul_right _ htagUniv_len
          _ = K ^ A * A ^ A * (n * n) * M ^ (K - A) * C ^ A := by rw [← Nat.mul_assoc]
      have hres := records_final_arith A n c M R hA hn hM_pos hcM hRA_3n hmain
      simpa [c, hword] using hres

/-- Unconditional end-to-end pure-kernel Lean 4 records-based Lie bound:
    For every integer A >= 1 (K = 4 ^ A), every n >= 1, and every char-free
    content-graded alternating Lie ring L : GradedLieRing d with per-generator active
    output budget |H_b| <= n, any nonzero full-support left-normed word satisfies
      word.length ^ A <= (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3)
    (exact integer form of c <= 12 * A * K^2 * (K + 1) * 2^K * n^(1 + 3/A)). -/
theorem records_lie {d : Nat} (L : GradedLieRing d) (A n : Nat)
    (hA : 1 ≤ A) (hn : 1 ≤ n)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    let K := 4 ^ A
    word.length ^ A ≤ (12 * A * K * K * (K + 1) * 2 ^ K) ^ A * n ^ (A + 3) := by
  intro K
  by_cases hshort : word.length < 8 * K * n
  · exact records_short_case A n word.length hA hn hshort
  · have hK2 : 2 ≤ K := by
      have h1 : 4 ^ 1 ≤ 4 ^ A := Nat.pow_le_pow_right (by decide) hA
      dsimp only [K]; simp at h1; omega
    have hlong : 2 * n < word.length := by
      have : 16 * n ≤ 8 * K * n := by
        have : 16 ≤ 8 * K := by omega
        exact Nat.mul_le_mul_right n this
      omega
    have ⟨_, hdn⟩ := content_gives_d_lt_n L n hn hRank word hall hnz hlong
    have hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb := by
      intro b
      obtain ⟨Hb, hlen, hcov⟩ := hRank b
      refine ⟨Hb.map cDeg, by simpa using hlen, ?_⟩
      intro deg ⟨α, hact, hdeg⟩
      exact List.mem_map.mpr ⟨α, hcov α hact, hdeg⟩
    exact records_lie_deg L A n hA hn (Nat.le_of_lt hdn) hDegRank word hnz


end Kourovka1531AUniformLinearBoundForClass.RecordsLie
