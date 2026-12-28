/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
End-to-end pure-kernel Lean 4 formalization of the Lie-algebraic core of
the 3/2-power Lie class bound and content multiplicity bound (`m_i + d - 2 <= n`, which together with the long-word hypothesis `2 * n < word.length` yields `3 <= d < n`):

  For every Z_{>=0}^d-graded alternating Lie ring L (valid over any field
  of any characteristic including char 2, and over Z) with generator active
  output bounds |H_b| <= n (n >= 1) and a nonzero left-normed word of length
  c using all d generators:
      c^2 <= 1024 * n^3    (i.e. c <= 32 * n^(3/2))
  and if c >= 36 * n:
      c^2 <= 1024 * d * n^2.

Standalone zero-import Lean 4, 0 sorry, 0 native_decide, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.ThreeHalvesLie

/-! ## 1. Content vectors and Graded Lie Ring interface -/

abbrev Content (d : Nat) := Fin d → Nat

def cZero (d : Nat) : Content d := fun _ => 0

def cUnit {d : Nat} (b : Fin d) : Content d :=
  fun i => if i = b then 1 else 0

def cAdd {d : Nat} (α β : Content d) : Content d :=
  fun i => α i + β i

def cSub {d : Nat} (α β : Content d) : Content d :=
  fun i => α i - β i

def cProj {d : Nat} (inB : Fin d → Bool) (α : Content d) : Content d :=
  fun i => if inB i then 0 else α i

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
      · subst hxb
        simp [hxnot, ih']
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
  | cons b bs ih =>
    simp [wordContent, ih, cAdd_assoc]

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

theorem cDeg_sub_le {d : Nat} (α β : Content d) (hle : cLe β α) :
    cDeg (cSub α β) + cDeg β = cDeg α := by
  have heq : cAdd (cSub α β) β = α := by
    funext i; simp [cAdd, cSub]; have := hle i; omega
  rw [← cDeg_add, heq]

theorem cDeg_proj_word {d : Nat} (w : List (Fin d)) (inB : Fin d → Bool) :
    cDeg (cProj inB (wordContent w)) = (w.filter (fun x => !inB x)).length := by
  induction w with
  | nil =>
    have : cProj inB (cZero d) = cZero d := by funext i; simp [cProj, cZero]
    simp [wordContent, this, cDeg_zero]
  | cons x xs ih =>
    have hproj_add : cProj inB (cAdd (cUnit x) (wordContent xs)) =
        cAdd (cProj inB (cUnit x)) (cProj inB (wordContent xs)) := by
      funext i; cases hi : inB i <;> simp [cProj, cAdd, hi]
    rw [wordContent, hproj_add, cDeg_add, ih]
    cases hx : inB x
    · have hu : cProj inB (cUnit x) = cUnit x := by
        funext i; by_cases hi : i = x
        · subst hi; simp [cProj, cUnit, hx]
        · simp [cProj, cUnit, hi]
      rw [hu, cDeg_unit]
      simp [hx]; omega
    · have hu : cProj inB (cUnit x) = cZero d := by
        funext i; by_cases hi : i = x
        · subst hi; simp [cProj, cZero, hx]
        · simp [cProj, cUnit, cZero, hi]
      rw [hu, cDeg_zero]
      simp [hx]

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

theorem activeOutput_of_br {b : Fin d} {γ : Content d} {x : L.A}
    (hx : L.hasContent γ x) (hnz : L.br x (L.gen b) ≠ L.zero) :
    L.ActiveOutput b (cAdd γ (cUnit b)) := by
  refine ⟨x, ?_, ?_, hnz⟩
  · rw [cSub_add_cancel]; exact hx
  · simp [cAdd, cUnit]

end GradedLieRing

/-! ## 2. Bracket trees, factor lists, and evaluation -/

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

def comb {d : Nat} (b0 : Fin d) : List (Fin d) → Tree d
  | [] => leaf b0
  | b :: bs => combList (node (leaf b0) (leaf b)) bs
where
  combList : Tree d → List (Fin d) → Tree d
    | acc, [] => acc
    | acc, b :: bs => combList (node acc (leaf b)) bs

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
  | cons b bs ih =>
    simp [combFrom, ih, weight]
    omega

theorem combFrom_content {d : Nat} (acc : Tree d) (w : List (Fin d)) :
    (combFrom acc w).content = cAdd acc.content (wordContent w) := by
  induction w generalizing acc with
  | nil => simp [combFrom, wordContent, cAdd_zero_right]
  | cons b bs ih =>
    simp [combFrom, ih, content, wordContent, cAdd_assoc]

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

theorem actFactors_prefix_ne_zero {d : Nat} (L : GradedLieRing d)
    {P : L.A} {fs : List (Tree d)} (h : actFactors L P fs ≠ L.zero) : P ≠ L.zero := by
  intro hP; apply h; rw [hP, actFactors_zero]

theorem actLetters_prefix_ne_zero {d : Nat} (L : GradedLieRing d)
    {P : L.A} {S : List (Fin d)} (h : actLetters L P S ≠ L.zero) : P ≠ L.zero := by
  intro hP; apply h; rw [hP, actLetters_zero]

/-- Evaluating a full nonempty left-normed word. -/
def evalWord {d : Nat} (L : GradedLieRing d) : List (Fin d) → L.A
  | [] => L.zero
  | b :: bs => actLetters L (L.gen b) bs

theorem evalWord_hasContent {d : Nat} (L : GradedLieRing d) (w : List (Fin d)) :
    L.hasContent (wordContent w) (evalWord L w) := by
  cases w with
  | nil => exact L.hasContent_zero _
  | cons b bs => exact actLetters_hasContent L (L.hasContent_gen b) bs

theorem evalWord_combFrom {d : Nat} (L : GradedLieRing d) (b0 : Fin d) (bs : List (Fin d)) :
    (Tree.combFrom (Tree.leaf b0) bs).eval L = evalWord L (b0 :: bs) := by
  have h : ∀ (acc : Tree d) (w : List (Fin d)),
      (Tree.combFrom acc w).eval L = actLetters L (acc.eval L) w := by
    intro acc w
    induction w generalizing acc with
    | nil => rfl
    | cons b bs ih => exact ih (Tree.node acc (Tree.leaf b))
  exact h (Tree.leaf b0) bs

/-! ## 3. Expanding factors to singletons and trees to left-normed combs -/

/-- Expand a single factor tree t into single-letter actions preserving total content. -/
theorem expand_tree_to_letters {d : Nat} (L : GradedLieRing d) (t : Tree d) :
    ∀ (P : L.A) (post : List (Tree d)) (S : List (Fin d)),
      actLetters L (actFactors L (L.br P (t.eval L)) post) S ≠ L.zero →
      ∃ w : List (Fin d), wordContent w = t.content ∧
        actLetters L (actFactors L (actLetters L P w) post) S ≠ L.zero := by
  induction t with
  | leaf b =>
    intro P post S hnz
    exact ⟨[b], by simp [wordContent, Tree.content, cAdd_zero_right], hnz⟩
  | node t1 t2 ih1 ih2 =>
    intro P post S hnz
    have hjac : L.br P (L.br (t1.eval L) (t2.eval L)) =
        L.add (L.br (L.br P (t1.eval L)) (t2.eval L))
              (L.neg (L.br (L.br P (t2.eval L)) (t1.eval L))) := L.jacobi _ _ _
    simp only [Tree.eval] at hnz
    rw [hjac, actFactors_add, actFactors_neg, actLetters_add, actLetters_neg] at hnz
    rcases L.add_ne_zero_elim hnz with h1 | h2
    · -- [[P, t1], t2]
      have h1' : actLetters L (actFactors L (L.br P (t1.eval L)) (t2 :: post)) S ≠ L.zero := h1
      obtain ⟨w1, hw1, hnz1⟩ := ih1 P (t2 :: post) S h1'
      obtain ⟨w2, hw2, hnz2⟩ := ih2 (actLetters L P w1) post S hnz1
      refine ⟨w1 ++ w2, ?_, ?_⟩
      · rw [wordContent_append, hw1, hw2]; rfl
      · rw [actLetters_append]; exact hnz2
    · -- [[P, t2], t1]
      have h2' := L.neg_ne_zero h2
      have h2'' : actLetters L (actFactors L (L.br P (t2.eval L)) (t1 :: post)) S ≠ L.zero := h2'
      obtain ⟨w2, hw2, hnz2⟩ := ih2 P (t1 :: post) S h2''
      obtain ⟨w1, hw1, hnz1⟩ := ih1 (actLetters L P w2) post S hnz2
      refine ⟨w2 ++ w1, ?_, ?_⟩
      · rw [wordContent_append, hw2, hw1, cAdd_comm]; rfl
      · rw [actLetters_append]; exact hnz1

/-- Expand a list of factors to single letters preserving total content. -/
theorem expand_factors_to_letters {d : Nat} (L : GradedLieRing d) (fs : List (Tree d)) :
    ∀ (P : L.A) (post : List (Tree d)) (S : List (Fin d)),
      actLetters L (actFactors L (actFactors L P fs) post) S ≠ L.zero →
      ∃ w : List (Fin d), wordContent w = fsContent fs ∧
        actLetters L (actFactors L (actLetters L P w) post) S ≠ L.zero := by
  induction fs with
  | nil =>
    intro P post S hnz
    exact ⟨[], rfl, hnz⟩
  | cons t ts ih =>
    intro P post S hnz
    have h1 : actLetters L (actFactors L (L.br P (t.eval L)) (ts ++ post)) S ≠ L.zero := by
      simpa [actFactors, actFactors_append] using hnz
    obtain ⟨w1, hw1, hnz1⟩ := expand_tree_to_letters L t P (ts ++ post) S h1
    have h2 : actLetters L (actFactors L (actFactors L (actLetters L P w1) ts) post) S ≠ L.zero := by
      simpa [actFactors_append] using hnz1
    obtain ⟨w2, hw2, hnz2⟩ := ih (actLetters L P w1) post S h2
    refine ⟨w1 ++ w2, ?_, ?_⟩
    · rw [wordContent_append, hw1, hw2]; rfl
    · rw [actLetters_append]; exact hnz2

/-- Express a tree U as a left-normed comb `combFrom (leaf b0) bs` inside any
    additive nonzero context, preserving exact content and weight! -/
theorem expand_tree_to_comb {d : Nat} (L : GradedLieRing d) (U : Tree d) :
    ∀ (ctx : L.A → L.A),
      (∀ x y, ctx (L.add x y) = L.add (ctx x) (ctx y)) →
      (∀ x, ctx (L.neg x) = L.neg (ctx x)) →
      ctx (U.eval L) ≠ L.zero →
      ∃ (b0 : Fin d) (bs : List (Fin d)),
        (Tree.combFrom (Tree.leaf b0) bs).content = U.content ∧
        1 + bs.length = U.weight ∧
        ctx ((Tree.combFrom (Tree.leaf b0) bs).eval L) ≠ L.zero := by
  induction U with
  | leaf b =>
    intro ctx _ _ hnz
    exact ⟨b, [], rfl, rfl, hnz⟩
  | node t1 t2 ih1 _ =>
    intro ctx hadd hneg hnz
    -- Expand t2 into single letters acting on t1.eval L!
    -- Wait: we need expand_tree_to_letters in an arbitrary additive context ctx!
    -- Even cleaner: prove a general `expand_right_in_ctx` by induction on t2.
    have hright : ∀ (t : Tree d) (X : L.A),
        ctx (L.br X (t.eval L)) ≠ L.zero →
        ∃ w : List (Fin d), wordContent w = t.content ∧
          ctx (actLetters L X w) ≠ L.zero := by
      intro t
      induction t with
      | leaf b =>
        intro X hX
        exact ⟨[b], by simp [wordContent, Tree.content, cAdd_zero_right], hX⟩
      | node a b iha ihb =>
        intro X hX
        simp only [Tree.eval] at hX
        rw [L.jacobi, hadd, hneg] at hX
        rcases L.add_ne_zero_elim hX with h1 | h2
        · -- ctx [[X, a], b] ≠ 0: apply ihb to [X, a], then iha in ctx(actLetters _ w2)
          obtain ⟨wb, hwb, hnzb⟩ := ihb (L.br X (a.eval L)) h1
          -- Now ctx (actLetters L (L.br X (a.eval L)) wb) ≠ 0
          have hctx' : ∀ (t' : Tree d) (Y : L.A) (S' : List (Fin d)),
              ctx (actLetters L (L.br Y (t'.eval L)) S') ≠ L.zero →
              ∃ w' : List (Fin d), wordContent w' = t'.content ∧
                ctx (actLetters L (actLetters L Y w') S') ≠ L.zero := by
            intro t'
            induction t' with
            | leaf c =>
              intro Y S' hY
              exact ⟨[c], by simp [wordContent, Tree.content, cAdd_zero_right], hY⟩
            | node u v ihu ihv =>
              intro Y S' hY
              simp only [Tree.eval] at hY
              rw [L.jacobi, actLetters_add, actLetters_neg, hadd, hneg] at hY
              rcases L.add_ne_zero_elim hY with hu | hv
              · obtain ⟨wv, hwv, hnzv⟩ := ihv (L.br Y (u.eval L)) S' hu
                have hu' : ctx (actLetters L (L.br Y (u.eval L)) (wv ++ S')) ≠ L.zero := by
                  rw [actLetters_append]; exact hnzv
                obtain ⟨wu, hwu, hnzu⟩ := ihu Y (wv ++ S') hu'
                refine ⟨wu ++ wv, ?_, ?_⟩
                · rw [wordContent_append, hwu, hwv]; rfl
                · rw [actLetters_append, ← actLetters_append]; exact hnzu
              · have hv' := L.neg_ne_zero hv
                obtain ⟨wu, hwu, hnzu⟩ := ihu (L.br Y (v.eval L)) S' hv'
                have hv'' : ctx (actLetters L (L.br Y (v.eval L)) (wu ++ S')) ≠ L.zero := by
                  rw [actLetters_append]; exact hnzu
                obtain ⟨wv, hwv, hnzv⟩ := ihv Y (wu ++ S') hv''
                refine ⟨wv ++ wu, ?_, ?_⟩
                · rw [wordContent_append, hwv, hwu, cAdd_comm]; rfl
                · rw [actLetters_append, ← actLetters_append]; exact hnzv
          obtain ⟨wa, hwa, hnza⟩ := hctx' a X wb hnzb
          refine ⟨wa ++ wb, ?_, ?_⟩
          · rw [wordContent_append, hwa, hwb]; rfl
          · rw [actLetters_append]; exact hnza
        · have h2' := L.neg_ne_zero h2
          obtain ⟨wa, hwa, hnza⟩ := iha (L.br X (b.eval L)) h2'
          have hctx' : ∀ (t' : Tree d) (Y : L.A) (S' : List (Fin d)),
              ctx (actLetters L (L.br Y (t'.eval L)) S') ≠ L.zero →
              ∃ w' : List (Fin d), wordContent w' = t'.content ∧
                ctx (actLetters L (actLetters L Y w') S') ≠ L.zero := by
            intro t'
            induction t' with
            | leaf c =>
              intro Y S' hY
              exact ⟨[c], by simp [wordContent, Tree.content, cAdd_zero_right], hY⟩
            | node u v ihu ihv =>
              intro Y S' hY
              simp only [Tree.eval] at hY
              rw [L.jacobi, actLetters_add, actLetters_neg, hadd, hneg] at hY
              rcases L.add_ne_zero_elim hY with hu | hv
              · obtain ⟨wv, hwv, hnzv⟩ := ihv (L.br Y (u.eval L)) S' hu
                have hu' : ctx (actLetters L (L.br Y (u.eval L)) (wv ++ S')) ≠ L.zero := by
                  rw [actLetters_append]; exact hnzv
                obtain ⟨wu, hwu, hnzu⟩ := ihu Y (wv ++ S') hu'
                refine ⟨wu ++ wv, ?_, ?_⟩
                · rw [wordContent_append, hwu, hwv]; rfl
                · rw [actLetters_append, ← actLetters_append]; exact hnzu
              · have hv' := L.neg_ne_zero hv
                obtain ⟨wu, hwu, hnzu⟩ := ihu (L.br Y (v.eval L)) S' hv'
                have hv'' : ctx (actLetters L (L.br Y (v.eval L)) (wu ++ S')) ≠ L.zero := by
                  rw [actLetters_append]; exact hnzu
                obtain ⟨wv, hwv, hnzv⟩ := ihv Y (wu ++ S') hv''
                refine ⟨wv ++ wu, ?_, ?_⟩
                · rw [wordContent_append, hwv, hwu, cAdd_comm]; rfl
                · rw [actLetters_append, ← actLetters_append]; exact hnzv
          obtain ⟨wb, hwb, hnzb⟩ := hctx' b X wa hnza
          refine ⟨wb ++ wa, ?_, ?_⟩
          · rw [wordContent_append, hwb, hwa, cAdd_comm]; rfl
          · rw [actLetters_append]; exact hnzb
    obtain ⟨w2, hw2, hnz2⟩ := hright t2 (t1.eval L) hnz
    -- Now apply ih1 in the additive context fun x => ctx (actLetters L x w2)
    have hadd' : ∀ x y, ctx (actLetters L (L.add x y) w2) =
        L.add (ctx (actLetters L x w2)) (ctx (actLetters L y w2)) := by
      intro x y; rw [actLetters_add, hadd]
    have hneg' : ∀ x, ctx (actLetters L (L.neg x) w2) =
        L.neg (ctx (actLetters L x w2)) := by
      intro x; rw [actLetters_neg, hneg]
    obtain ⟨b0, bs1, hct1, hw1, hnz1⟩ := ih1 (fun x => ctx (actLetters L x w2)) hadd' hneg' hnz2
    refine ⟨b0, bs1 ++ w2, ?_, ?_, ?_⟩
    · rw [Tree.combFrom_append, Tree.combFrom_content, hct1, hw2]; rfl
    · have hw2len : w2.length = t2.weight := by
        rw [← cDeg_wordContent, hw2, Tree.cDeg_content]
      simp [Tree.weight, List.length_append]
      omega
    · rw [Tree.combFrom_append]
      have hev : (Tree.combFrom (Tree.combFrom (Tree.leaf b0) bs1) w2).eval L =
          actLetters L ((Tree.combFrom (Tree.leaf b0) bs1).eval L) w2 := by
        have h : ∀ (acc : Tree d) (w : List (Fin d)),
            (Tree.combFrom acc w).eval L = actLetters L (acc.eval L) w := by
          intro acc w; induction w generalizing acc with
          | nil => rfl
          | cons b bs ih => exact ih (Tree.node acc (Tree.leaf b))
        exact h _ w2
      rw [hev]
      exact hnz1

/-! ## 4. Sliding maximal-k factor U and N-step Jacobi peeling -/

/-- Sliding lemma: if k = U.weight is maximal over all factor lists of content M
    giving nonzero evaluation in (P0, S0), then U slides past every single letter
    in W without changing nonzero evaluation. -/
theorem slide_max_factor {d : Nat} (L : GradedLieRing d)
    (P0 : L.A) (S0 : List (Fin d)) (M : Content d)
    (U : Tree d) (W : List (Fin d))
    (hM : cAdd (wordContent W) U.content = M)
    (hmax : ∀ fs : List (Tree d), fsContent fs = M →
      (∃ t ∈ fs, U.weight < t.weight) →
      actLetters L (actFactors L P0 fs) S0 = L.zero)
    (r0 : Nat) (hr0 : r0 ≤ W.length)
    (hnz0 : actLetters L (actFactors L (actLetters L P0 (W.take r0))
      (U :: (W.drop r0).map Tree.leaf)) S0 ≠ L.zero) :
    ∀ r ≤ W.length,
      actLetters L (actFactors L (actLetters L P0 (W.take r))
        (U :: (W.drop r).map Tree.leaf)) S0 ≠ L.zero := by
  -- First prove single-step invariance: swapping U past one neighbor w preserves
  -- the exact evaluation up to sign (in fact preserves exact value!).
  have hstep : ∀ (a : List (Fin d)) (w : Fin d) (b : List (Fin d)),
      a ++ [w] ++ b = W →
      actLetters L (actFactors L (actLetters L P0 a) (U :: (w :: b).map Tree.leaf)) S0 =
      actLetters L (actFactors L (actLetters L P0 (a ++ [w])) (U :: b.map Tree.leaf)) S0 := by
    intro a w b hW
    -- LHS = actLetters L (L.br (L.br (actLetters L P0 a) (U.eval L)) (L.gen w)) (b ++ S0)
    -- RHS = actLetters L (L.br (L.br (actLetters L P0 a) (L.gen w)) (U.eval L)) (b ++ S0)
    -- Difference by Jacobi is actLetters L (L.br (actLetters L P0 a) (L.br (U.eval L) (L.gen w))) (b ++ S0),
    -- which has factor `node U (leaf w)` of weight U.weight + 1, hence = 0 by hmax!
    let P := actLetters L P0 a
    have hkill : actLetters L (actFactors L P0
        (a.map Tree.leaf ++ [Tree.node U (Tree.leaf w)] ++ b.map Tree.leaf)) S0 = L.zero := by
      apply hmax
      · rw [fsContent_append, fsContent_append, fsContent_leaves, fsContent_leaves]
        simp only [fsContent, Tree.content, cAdd_zero_right]
        rw [← hM, ← hW, wordContent_append, wordContent_append]
        simp only [wordContent, cAdd_zero_right]
        funext i; simp [cAdd]; omega
      · exact ⟨Tree.node U (Tree.leaf w), by simp, by simp [Tree.weight]⟩
    have hkill' : actLetters L (L.br P (L.br (U.eval L) (L.gen w))) (b ++ S0) = L.zero := by
      rw [actFactors_append, actFactors_append, actFactors_leaves, actFactors_leaves] at hkill
      simpa [P, actFactors, actLetters_append, Tree.eval] using hkill
    have hjac : L.br P (L.br (U.eval L) (L.gen w)) =
        L.add (L.br (L.br P (U.eval L)) (L.gen w))
              (L.neg (L.br (L.br P (L.gen w)) (U.eval L))) := L.jacobi _ _ _
    rw [hjac, actLetters_add, actLetters_neg] at hkill'
    -- From x + (-y) = 0 deduce x = y
    have hxy : actLetters L (L.br (L.br P (U.eval L)) (L.gen w)) (b ++ S0) =
        actLetters L (L.br (L.br P (L.gen w)) (U.eval L)) (b ++ S0) := by
      have h1 := congrArg (fun u => L.add u (actLetters L (L.br (L.br P (L.gen w)) (U.eval L)) (b ++ S0))) hkill'
      rw [L.add_assoc, L.neg_add, L.add_zero, L.zero_add] at h1
      exact h1
    rw [actFactors_cons, List.map_cons, actFactors_cons, actFactors_leaves,
        actLetters_append, actFactors_cons, actFactors_leaves]
    simpa [P, Tree.eval, actLetters, actLetters_append] using hxy
  -- Now walk from r0 to any r ≤ W.length by induction on r!
  have hval_eq : ∀ r ≤ W.length,
      actLetters L (actFactors L (actLetters L P0 (W.take r))
        (U :: (W.drop r).map Tree.leaf)) S0 =
      actLetters L (actFactors L (actLetters L P0 (W.take 0))
        (U :: (W.drop 0).map Tree.leaf)) S0 := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r' ih =>
      have hr' : r' < W.length := by omega
      let w := W[r']
      have hsplit : W.take r' ++ [w] ++ W.drop (r' + 1) = W := by
        have h1 : W.take r' ++ [w] = W.take (r' + 1) := by
          rw [List.take_succ_eq_append_getElem hr']
        rw [h1, List.take_append_drop]
      have hdrop : W.drop r' = w :: W.drop (r' + 1) := List.drop_eq_getElem_cons hr'
      have htake : W.take (r' + 1) = W.take r' ++ [w] := List.take_succ_eq_append_getElem hr'
      rw [htake, ← hstep (W.take r') w (W.drop (r' + 1)) hsplit, ← hdrop]
      exact ih (by omega)
  intro r hr
  rw [hval_eq r hr, ← hval_eq r0 hr0]
  exact hnz0

/-- Sliding step: a comb factor U and external letters W that together have the content of
    wInt, with nonzero evaluation at every placement r <= W.length. The proof takes U of
    maximal weight; the conclusion does not record that. -/
theorem exists_sliding_comb {d : Nat} (L : GradedLieRing d)
    (P0 : L.A) (wInt S0 : List (Fin d)) (hne : wInt ≠ [])
    (hnz : actLetters L (actLetters L P0 wInt) S0 ≠ L.zero) :
    ∃ (b0 : Fin d) (bs W : List (Fin d)),
      let U := Tree.combFrom (Tree.leaf b0) bs
      cAdd (wordContent W) U.content = wordContent wInt ∧
      (∀ r ≤ W.length,
        actLetters L (actFactors L (actLetters L P0 (W.take r))
          (U :: (W.drop r).map Tree.leaf)) S0 ≠ L.zero) := by
  let M := wordContent wInt
  let ell := wInt.length
  have hw_le : ∀ (fs : List (Tree d)), fsContent fs = M →
      ∀ t ∈ fs, t.weight ≤ ell := by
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
      actLetters L (actFactors L P0 fs) S0 ≠ L.zero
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
  -- Initial eligible witness: wInt.map Tree.leaf has a tree of weight 1
  have h1 : ∃ k ≤ ell, hasW k := by
    cases hw : wInt with
    | nil => exact absurd hw hne
    | cons a as =>
      refine ⟨1, by simp [ell, hw], wInt.map Tree.leaf, fsContent_leaves wInt, ?_, ?_⟩
      · exact ⟨Tree.leaf a, by rw [hw]; simp, rfl⟩
      · rw [actFactors_leaves]; exact hnz
  obtain ⟨kmax, _, ⟨fs0, hfsM, ⟨U0, hU0mem, hU0w⟩, hfs0nz⟩, hnoBigger⟩ := hex_max ell h1
  -- Split fs0 = pre ++ [U0] ++ post
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hU0mem
  rw [hsplit] at hfsM hfs0nz
  -- Expand pre and post to single letters w1 and w2!
  have hpre_nz : actLetters L (actFactors L (actFactors L P0 pre) (U0 :: post)) S0 ≠ L.zero := by
    simpa [actFactors_append] using hfs0nz
  obtain ⟨w1, hw1, hnz1⟩ := expand_factors_to_letters L pre P0 (U0 :: post) S0 hpre_nz
  have hpost_nz : actLetters L (actFactors L (actFactors L (L.br (actLetters L P0 w1) (U0.eval L)) post) []) S0 ≠ L.zero := by
    simpa [actFactors] using hnz1
  obtain ⟨w2, hw2, hnz2⟩ := expand_factors_to_letters L post (L.br (actLetters L P0 w1) (U0.eval L)) [] S0 hpost_nz
  -- Express U0 as a left-normed comb U = combFrom (leaf b0) bs inside the additive context!
  let ctx : L.A → L.A := fun x => actLetters L (actLetters L (L.br (actLetters L P0 w1) x) w2) S0
  have hctx_add : ∀ x y, ctx (L.add x y) = L.add (ctx x) (ctx y) := by
    intro x y; simp only [ctx, L.br_add_right, actLetters_add]
  have hctx_neg : ∀ x, ctx (L.neg x) = L.neg (ctx x) := by
    intro x; simp only [ctx, L.br_neg_right, actLetters_neg]
  have hctx_nz : ctx (U0.eval L) ≠ L.zero := by simpa [ctx, actFactors] using hnz2
  obtain ⟨b0, bs, hUct, hUw, hUnz⟩ := expand_tree_to_comb L U0 ctx hctx_add hctx_neg hctx_nz
  let U := Tree.combFrom (Tree.leaf b0) bs
  let W := w1 ++ w2
  have hUw_eq : U.weight = kmax := by
    have : U.weight = 1 + bs.length := by simp [U, Tree.combFrom_weight, Tree.weight]
    omega
  have hWM : cAdd (wordContent W) U.content = M := by
    rw [wordContent_append, hw1, hw2, hUct, ← hfsM, fsContent_append]
    simp only [fsContent]
    funext i; simp [cAdd]; omega
  -- Prove maximality of U.weight over all fs of content M
  have hmax_all : ∀ fs : List (Tree d), fsContent fs = M →
      (∃ t ∈ fs, U.weight < t.weight) →
      actLetters L (actFactors L P0 fs) S0 = L.zero := by
    intro fs hfs ⟨t, htmem, htw⟩
    by_cases h0 : actLetters L (actFactors L P0 fs) S0 = L.zero
    · exact h0
    · exfalso
      have htle : t.weight ≤ ell := hw_le fs hfs t htmem
      exact hnoBigger t.weight (by omega) htle ⟨fs, hfs, ⟨t, htmem, rfl⟩, h0⟩
  -- Apply slide_max_factor from r0 = w1.length!
  have hr0 : w1.length ≤ W.length := by simp [W, List.length_append]
  have htake0 : W.take w1.length = w1 := by simp [W]
  have hdrop0 : W.drop w1.length = w2 := by simp [W]
  have hnz0 : actLetters L (actFactors L (actLetters L P0 (W.take w1.length))
      (U :: (W.drop w1.length).map Tree.leaf)) S0 ≠ L.zero := by
    rw [htake0, hdrop0, actFactors_cons, actFactors_leaves]
    simpa [ctx, U] using hUnz
  refine ⟨b0, bs, W, hWM, ?_⟩
  exact slide_max_factor L P0 S0 M U W hWM hmax_all w1.length hr0 hnz0

/-! ## 5. N-step Jacobi peeling and active output contents -/

/-- State after h peeling steps on U = combFrom (leaf b0) bs (remaining tail = bs.take (bs.length - h)).
    Every peeled letter belongs to B_h = bs.drop (bs.length - h). -/
def peeledSet {d : Nat} (bs : List (Fin d)) (h : Nat) (x : Fin d) : Bool :=
  decide (x ∈ bs.drop (bs.length - h))

/-- A content vector α is supported on a predicate inB iff α i = 0 whenever inB i = false. -/
def SupportedOn {d : Nat} (inB : Fin d → Bool) (α : Content d) : Prop :=
  ∀ i, inB i = false → α i = 0

theorem cProj_add_supported {d : Nat} (inB : Fin d → Bool) (α β : Content d)
    (hβ : SupportedOn inB β) :
    cProj inB (cAdd α β) = cProj inB α := by
  funext i
  cases hi : inB i
  · simp [cProj, cAdd, hi, hβ i hi]
  · simp [cProj, hi]

theorem cProj_sub_supported {d : Nat} (inB : Fin d → Bool) (α β : Content d)
    (hβ : SupportedOn inB β) :
    cProj inB (cSub α β) = cProj inB α := by
  funext i
  cases hi : inB i
  · simp [cProj, cSub, hi, hβ i hi]
  · simp [cProj, hi]

theorem supportedOn_mono {d : Nat} {p q : Fin d → Bool} {α : Content d}
    (himp : ∀ i, p i = true → q i = true) (hα : SupportedOn p α) :
    SupportedOn q α := by
  intro i hq
  apply hα i
  cases hp : p i
  · rfl
  · have := himp i hp; rw [hq] at this; contradiction

/-- Inductive peeling theorem: after h <= bs.length peelings of U = combFrom (leaf b0) bs
    acting on homogeneous P (content cP) with suffix S, there exist:
      - peeled contents cL, cR supported on B_h = bs.drop (bs.length - h) with
        cAdd cL cR = wordContent (bs.drop (bs.length - h)),
      - intermediate element P' of content cAdd cP cL,
      - suffix S' such that actLetters L (L.br P' (U_rem.eval L)) S' ≠ 0,
        where U_rem = combFrom (leaf b0) (bs.take (bs.length - h)).
    The separate lemma `peel_step_activeOutput` peels one further letter to obtain an
    active output. -/
theorem peel_induction {d : Nat} (L : GradedLieRing d)
    (b0 : Fin d) (bs : List (Fin d)) :
    ∀ (h : Nat), h ≤ bs.length →
    ∀ (cP : Content d) (P : L.A) (S : List (Fin d)),
      L.hasContent cP P →
      actLetters L (L.br P ((Tree.combFrom (Tree.leaf b0) bs).eval L)) S ≠ L.zero →
      ∃ (cL cR : Content d) (P' : L.A) (S' : List (Fin d)),
        SupportedOn (peeledSet bs h) cL ∧
        SupportedOn (peeledSet bs h) cR ∧
        cAdd cL cR = wordContent (bs.drop (bs.length - h)) ∧
        L.hasContent (cAdd cP cL) P' ∧
        actLetters L (L.br P' ((Tree.combFrom (Tree.leaf b0) (bs.take (bs.length - h))).eval L)) S' ≠ L.zero := by
  intro h
  induction h with
  | zero =>
    intro _ cP P S hP hnz
    refine ⟨cZero d, cZero d, P, S, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; rfl
    · intro i _; rfl
    · simp [cAdd_zero_left, List.drop_length, wordContent]
    · simpa [cAdd_zero_right] using hP
    · simpa [List.take_length] using hnz
  | succ h ih =>
    intro hle cP P S hP hnz
    obtain ⟨cL, cR, P', S', hLs, hRs, hLR, hP', hnz'⟩ := ih (by omega) cP P S hP hnz
    let idx := bs.length - (h + 1)
    have hidx : idx < bs.length := by omega
    let b := bs[idx]
    -- Split bs.take (bs.length - h) = bs.take idx ++ [b]
    have htake_eq : bs.take (bs.length - h) = bs.take idx ++ [b] := by
      have heq : bs.length - h = idx + 1 := by omega
      rw [heq, List.take_succ_eq_append_getElem hidx]
    have hdrop_eq : bs.drop idx = b :: bs.drop (bs.length - h) := by
      have heq : bs.length - h = idx + 1 := by omega
      rw [List.drop_eq_getElem_cons hidx, ← heq]
    -- Monotonicity: peeledSet bs h -> peeledSet bs (h + 1)
    have hmono : ∀ i, peeledSet bs h i = true → peeledSet bs (h + 1) i = true := by
      intro i hi
      simp only [peeledSet, decide_eq_true_eq] at hi ⊢
      change i ∈ bs.drop idx
      rw [hdrop_eq]
      exact List.mem_cons_of_mem b hi
    have hb_in : peeledSet bs (h + 1) b = true := by
      simp only [peeledSet, decide_eq_true_eq]
      change b ∈ bs.drop idx
      rw [hdrop_eq]
      simp
    have hUsplit : Tree.combFrom (Tree.leaf b0) (bs.take (bs.length - h)) =
        Tree.node (Tree.combFrom (Tree.leaf b0) (bs.take idx)) (Tree.leaf b) := by
      rw [htake_eq, Tree.combFrom_append]; rfl
    rw [hUsplit] at hnz'
    simp only [Tree.eval] at hnz'
    rw [L.jacobi, actLetters_add, actLetters_neg] at hnz'
    rcases L.add_ne_zero_elim hnz' with hR | hL
    · -- Right peel: [[P', V], b] followed by S'  (i.e. [P', V] followed by b :: S')
      refine ⟨cL, cAdd (cUnit b) cR, P', b :: S',
        supportedOn_mono hmono hLs, ?_, ?_, hP', hR⟩
      · intro i hi
        have hne : i ≠ b := fun e => by rw [e, hb_in] at hi; contradiction
        simp [cAdd, cUnit, hne, supportedOn_mono hmono hRs i hi]
      · rw [show bs.length - (h + 1) = idx from rfl, hdrop_eq, wordContent, ← hLR]
        funext i; simp [cAdd]; omega
    · -- Left peel: [[P', b], V] followed by S'
      have hL' := L.neg_ne_zero hL
      refine ⟨cAdd (cUnit b) cL, cR, L.br P' (L.gen b), S',
        ?_, supportedOn_mono hmono hRs, ?_, ?_, hL'⟩
      · intro i hi
        have hne : i ≠ b := fun e => by rw [e, hb_in] at hi; contradiction
        simp [cAdd, cUnit, hne, supportedOn_mono hmono hLs i hi]
      · rw [show bs.length - (h + 1) = idx from rfl, hdrop_eq, wordContent, ← hLR]
        funext i; simp [cAdd]; omega
      · have hbr := L.hasContent_br _ _ _ _ hP' (L.hasContent_gen b)
        have hceq : cAdd (cAdd cP cL) (cUnit b) = cAdd cP (cAdd (cUnit b) cL) := by
          funext i; simp [cAdd]; omega
        rw [hceq] at hbr
        exact hbr

/-- One peeling step at depth h < bs.length directly yields an ActiveOutput of
    b = bs[bs.length - 1 - h] on EITHER Left (cP + cL + e_b) OR Right (cP + U.content - cR). -/
theorem peel_step_activeOutput {d : Nat} (L : GradedLieRing d)
    (b0 : Fin d) (bs : List (Fin d)) (h : Nat) (hlt : h < bs.length)
    (cP : Content d) (P : L.A) (S : List (Fin d))
    (hP : L.hasContent cP P)
    (hnz : actLetters L (L.br P ((Tree.combFrom (Tree.leaf b0) bs).eval L)) S ≠ L.zero) :
    let b := bs[bs.length - 1 - h]'(by omega)
    let cU := (Tree.combFrom (Tree.leaf b0) bs).content
    ∃ (cL cR : Content d),
      SupportedOn (peeledSet bs h) cL ∧
      SupportedOn (peeledSet bs h) cR ∧
      cDeg cL ≤ h ∧ cDeg cR ≤ h ∧ cLe cR cU ∧
      (L.ActiveOutput b (cAdd (cAdd cP cL) (cUnit b)) ∨
       L.ActiveOutput b (cSub (cAdd cP cU) cR)) := by
  intro b cU
  obtain ⟨cL, cR, P', S', hLs, hRs, hLR, hP', hnz'⟩ :=
    peel_induction L b0 bs h (by omega) cP P S hP hnz
  let idx := bs.length - 1 - h
  have hidx : idx < bs.length := by omega
  have htake_eq : bs.take (bs.length - h) = bs.take idx ++ [b] := by
    have heq : bs.length - h = idx + 1 := by omega
    rw [heq, List.take_succ_eq_append_getElem hidx]
  have hdegLR : cDeg cL + cDeg cR = h := by
    rw [← cDeg_add, hLR, cDeg_wordContent, List.length_drop]
    omega
  have hcR_le_U : cLe cR cU := by
    intro i
    have hsplit : bs = bs.take (bs.length - h) ++ bs.drop (bs.length - h) :=
      (List.take_append_drop _ _).symm
    have hUct : cU = cAdd (cUnit b0) (wordContent bs) := by
      simp [cU, Tree.combFrom_content, Tree.content]
    rw [hUct, hsplit, wordContent_append, ← hLR]
    simp [cAdd]; omega
  let V := Tree.combFrom (Tree.leaf b0) (bs.take idx)
  have hUsplit : Tree.combFrom (Tree.leaf b0) (bs.take (bs.length - h)) =
      Tree.node V (Tree.leaf b) := by
    rw [htake_eq, Tree.combFrom_append]; rfl
  rw [hUsplit] at hnz'
  simp only [Tree.eval] at hnz'
  rw [L.jacobi, actLetters_add, actLetters_neg] at hnz'
  refine ⟨cL, cR, hLs, hRs, by omega, by omega, hcR_le_U, ?_⟩
  rcases L.add_ne_zero_elim hnz' with hR | hL
  · -- Right peel: [[P', V], b] ≠ 0!
    right
    have hbr_nz : L.br (L.br P' (V.eval L)) (L.gen b) ≠ L.zero :=
      actLetters_prefix_ne_zero L hR
    have hPV_ct : L.hasContent (cAdd (cAdd cP cL) V.content) (L.br P' (V.eval L)) :=
      L.hasContent_br _ _ _ _ hP' (V.eval_hasContent L)
    have hact := L.activeOutput_of_br hPV_ct hbr_nz
    -- Show cAdd (cAdd (cAdd cP cL) V.content) (cUnit b) = cSub (cAdd cP cU) cR!
    have hEq : cAdd (cAdd (cAdd cP cL) V.content) (cUnit b) = cSub (cAdd cP cU) cR := by
      have hsplit : bs = bs.take idx ++ [b] ++ bs.drop (bs.length - h) := by
        rw [← htake_eq, List.take_append_drop]
      have hVct : V.content = cAdd (cUnit b0) (wordContent (bs.take idx)) := by
        simp [V, Tree.combFrom_content, Tree.content]
      have hUct : cU = cAdd (cUnit b0) (wordContent (bs.take idx ++ [b] ++ bs.drop (bs.length - h))) := by
        simp only [cU, Tree.combFrom_content, Tree.content]
        rw [← hsplit]
      rw [hUct, wordContent_append, wordContent_append, ← hLR, hVct]
      simp only [wordContent, cAdd_zero_right]
      funext i; simp [cAdd, cSub]; omega
    rw [hEq] at hact
    exact hact
  · -- Left peel: [[P', b], V] ≠ 0 => [P', b] ≠ 0!
    left
    have hL' := L.neg_ne_zero hL
    have hbr_nz : L.br P' (L.gen b) ≠ L.zero := by
      intro h0
      apply hL'
      rw [h0, L.br_zero_left, actLetters_zero]
    exact L.activeOutput_of_br hP' hbr_nz

/-! ## 6. Content pivot charge (`m_i + d - 2 <= n`; with `2 * n < word.length`, `3 <= d < n`) -/

theorem filter_len_add_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

/-- Any nonzero left-normed word containing y can be pivoted to start at y
    with identical content and nonzero evaluation. -/
theorem pivot_word_to_front {d : Nat} (L : GradedLieRing d)
    (w : List (Fin d)) (y : Fin d) (hy : y ∈ w) (hnz : evalWord L w ≠ L.zero) :
    ∃ rest : List (Fin d),
      wordContent (y :: rest) = wordContent w ∧
      evalWord L (y :: rest) ≠ L.zero := by
  obtain ⟨a, b, hw⟩ := List.append_of_mem hy
  cases a with
  | nil =>
    rw [hw] at hnz ⊢
    exact ⟨b, rfl, hnz⟩
  | cons a0 as =>
    -- evalWord L ((a0 :: as) ++ y :: b) = actLetters L (L.br (evalWord L (a0 :: as)) (L.gen y)) b
    have hev : evalWord L ((a0 :: as) ++ y :: b) =
        actLetters L (L.br (evalWord L (a0 :: as)) (L.gen y)) b := by
      simp [evalWord, actLetters]
    rw [hw, hev] at hnz
    -- Antisymmetry: [evalWord (a0 :: as), y] = -[y, evalWord (a0 :: as)]
    rw [L.br_antisym, actLetters_neg] at hnz
    have hnz' := L.neg_ne_zero hnz
    let T := Tree.combFrom (Tree.leaf a0) as
    have hTev : T.eval L = evalWord L (a0 :: as) := evalWord_combFrom L a0 as
    rw [← hTev] at hnz'
    have h1 : actLetters L (actFactors L (L.br (L.gen y) (T.eval L)) []) b ≠ L.zero := hnz'
    obtain ⟨wa, hwa, hnz2⟩ := expand_tree_to_letters L T (L.gen y) [] b h1
    refine ⟨wa ++ b, ?_, ?_⟩
    · rw [hw, wordContent, wordContent_append, wordContent_append, hwa]
      have hTct : T.content = wordContent (a0 :: as) := by
        simp [T, Tree.combFrom_content, Tree.content, wordContent]
      rw [hTct]
      funext i; simp only [wordContent, cAdd]; omega
    · simpa [evalWord, actFactors, actLetters_append] using hnz2

/-- Counting helper (using Classical decidability on arbitrary α):
    any Nodup list A with every element in B has A.length <= B.length. -/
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

/-- First index of letter y in a list w containing y. -/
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

theorem map_getElem_finRange {α : Type} (l : List α) :
    (List.finRange l.length).map (fun k => l[k]) = l := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro i hi1 hi2
    simp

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
    · simp [hp]
      exact ⟨fun h => absurd h hxnot, ih hxs⟩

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

/-- In any nonzero word w starting at y != x and containing x, the FIRST occurrence
    of x yields an ActiveOutput of x with x-count = 1, y-count >= 1, and content <= wordContent w. -/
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
      rw [h1]
      simp [evalWord, actLetters]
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
    simp only [α, wordContent, cAdd]
    omega

/-- Content multiplicity bound: for a nonzero left-normed word using all d
    generators, every generator x satisfies wordContent word x + d - 2 <= n. -/
theorem content_multiplicity_bound {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    ∀ x : Fin d, wordContent word x + d ≤ n + 2 := by
  classical
  intro x
  obtain ⟨Hb, hHb_len, hHb_cov⟩ := hRank x
  -- Pivot word to start at x: w = x :: rest
  obtain ⟨rest, hct_w, hnz_w⟩ := pivot_word_to_front L word x (hall x) hnz
  have hct_x : wordContent (x :: rest) x = wordContent word x := by rw [hct_w]
  -- 1. Build m_x - 1 distinct ActiveOutputs of x with x-count >= 2 (from occurrences of x in rest)
  let xPos : List (Fin rest.length) := (List.finRange rest.length).filter (fun k => decide (rest[k] = x))
  have hxPos_len : xPos.length = wordContent rest x := by
    rw [wordContent_count]
    have hmap : (List.finRange rest.length).map (fun k => rest[k]) = rest := map_getElem_finRange rest
    have hfilt : ((List.finRange rest.length).filter (fun k => decide (rest[k] = x))).map (fun k => rest[k]) =
        rest.filter (fun z => decide (z = x)) := by
      have h1 := List.filter_map (f := fun k : Fin rest.length => rest[k])
        (p := fun z => decide (z = x)) (l := List.finRange rest.length)
      rw [hmap] at h1
      exact h1.symm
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
      rw [h1]
      simp [evalWord, actLetters]
    rw [hev] at hnz_w
    have hbr_nz : L.br (actLetters L (L.gen x) pref) (L.gen x) ≠ L.zero :=
      actLetters_prefix_ne_zero L hnz_w
    have hP_ct : L.hasContent (cAdd (cUnit x) (wordContent pref)) (actLetters L (L.gen x) pref) :=
      actLetters_hasContent L (L.hasContent_gen x) pref
    have hEq : cAdd (cAdd (cUnit x) (wordContent pref)) (cUnit x) = wordContent (x :: rest.take (k.val + 1)) := by
      have h1 : rest.take (k.val + 1) = pref ++ [x] := by
        rw [← hkx]; exact List.take_succ_eq_append_getElem k.isLt
      rw [h1, wordContent, wordContent_append]
      simp only [wordContent, cAdd_zero_right]
      funext i; simp [cAdd]; omega
    constructor
    · rw [← hEq]; exact L.activeOutput_of_br hP_ct hbr_nz
    · rw [← hEq]; simp [cAdd, cUnit]
  -- highOuts is Nodup because distinct k in xPos have strictly different degrees k.val + 2!
  have hhigh_nd : highOuts.Nodup := by
    have hnd_pos : xPos.Nodup := nodup_filter _ (List.nodup_finRange _)
    have hinj : ∀ k1 ∈ xPos, ∀ k2 ∈ xPos,
        wordContent (x :: rest.take (k1.val + 1)) = wordContent (x :: rest.take (k2.val + 1)) → k1 = k2 := by
      intro k1 _ k2 _ heq
      have hd1 := congrArg cDeg heq
      rw [cDeg_wordContent, cDeg_wordContent] at hd1
      simp only [List.length_cons, List.length_take] at hd1
      have h1 : k1.val + 1 ≤ rest.length := k1.isLt
      have h2 : k2.val + 1 ≤ rest.length := k2.isLt
      exact Fin.ext (by omega)
    exact nodup_map_on hinj hnd_pos

  -- 2. Build d - 1 distinct ActiveOutputs of x with x-count = 1 (from first appearance of each y != x)
  let others : List (Fin d) := (List.finRange d).filter (fun y => decide (y ≠ x))
  have hoth_len : others.length + 1 = d := by
    have hsum := filter_len_add_not (List.finRange d) (fun y => decide (y ≠ x))
    have h1 : ((List.finRange d).filter (fun y => !decide (y ≠ x))).length = 1 := by
      have heq : (List.finRange d).filter (fun y => !decide (y ≠ x)) = [x] := by
        have hnd := List.nodup_finRange d
        have hmem : x ∈ (List.finRange d).filter (fun y => !decide (y ≠ x)) :=
          List.mem_filter.mpr ⟨List.mem_finRange x, by simp⟩
        have hall_eq : ∀ z ∈ (List.finRange d).filter (fun y => !decide (y ≠ x)), z = x := by
          intro z hz
          have := (List.mem_filter.mp hz).2
          simp at this; exact this
        have hnd' : ((List.finRange d).filter (fun y => !decide (y ≠ x))).Nodup :=
          nodup_filter _ hnd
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
  -- For each y in others, y ∈ rest (since y ∈ word and y ≠ x), pick its pivoted x-count-1 output!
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
  -- lowOuts is Nodup: if y1 != y2 in others, then firstPos y1 rest != firstPos y2 rest
  -- (since rest[firstPos y] = y), so the earlier one has 0 at the later letter while the later has >= 1!
  have hlow_nd : lowOuts.Nodup := by
    have hnd_oth : others.Nodup := nodup_filter _ (List.nodup_finRange _)
    have hinj : ∀ y1 ∈ others, ∀ y2 ∈ others, lowFn y1 = lowFn y2 → y1 = y2 := by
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
          rw [g1, g2] at this
          exact h12 this
        have hne1 : y1 ≠ x := of_decide_eq_true (List.mem_filter.mp hy1).2
        have hne2 : y2 ≠ x := of_decide_eq_true (List.mem_filter.mp hy2).2
        have ⟨_, _, h1y1, h1le⟩ := hlow_spec y1 hy1
        have ⟨_, _, h2y2, h2le⟩ := hlow_spec y2 hy2
        rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
        · -- firstPos y1 < firstPos y2 => y2 not in rest.take (firstPos y1 + 1) => lowFn y1 y2 = 0
          have hpos : 1 ≤ lowFn y1 y2 := by rw [heq]; exact h2y2
          have hle2 := h1le y2
          have hpos_pref : 1 ≤ wordContent (x :: rest.take (firstPos y1 rest + 1)) y2 := by omega
          have hpos_t : 1 ≤ wordContent (rest.take (firstPos y1 rest + 1)) y2 := by
            simp [wordContent, cAdd, cUnit, hne2] at hpos_pref; exact hpos_pref
          have hm := (mem_iff_wordContent_pos _ y2).mpr hpos_t
          have := mem_take_succ_firstPos_iff y1 y2 rest hm
          omega
        · have hpos : 1 ≤ lowFn y2 y1 := by rw [← heq]; exact h1y1
          have hle1 := h2le y1
          have hpos_pref : 1 ≤ wordContent (x :: rest.take (firstPos y2 rest + 1)) y1 := by omega
          have hpos_t : 1 ≤ wordContent (rest.take (firstPos y2 rest + 1)) y1 := by
            simp [wordContent, cAdd, cUnit, hne1] at hpos_pref; exact hpos_pref
          have hm := (mem_iff_wordContent_pos _ y1).mpr hpos_t
          have := mem_take_succ_firstPos_iff y2 y1 rest hm
          omega
    exact nodup_map_on hinj hnd_oth
  -- Combine lowOuts (x-count = 1) and highOuts (x-count >= 2): disjoint, hence Nodup!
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
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hL
      exact (hlow_spec y hy).1
    · exact (hhigh_act α hH).1
  have hcard := nodup_le_of_subset (lowOuts ++ highOuts) Hb hcomb_nd hcomb_sub
  rw [List.length_append, List.length_map, List.length_map, hxPos_len] at hcard
  have hwx : wordContent word x = 1 + wordContent rest x := by
    rw [← hct_w]; simp [wordContent, cAdd, cUnit]
  omega

/-- Consequence of the content multiplicity bound: if 2*n < word.length (for a nonzero word using all d
    generators), then 3 <= d < n. -/
theorem content_gives_d_lt_n {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hn : 1 ≤ n)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero)
    (hlong : 2 * n < word.length) :
    3 ≤ d ∧ d < n := by
  have hmult := content_multiplicity_bound L n hRank word hall hnz
  -- Sum m_b over all b in finRange d equals word.length!
  have hsum : ((List.finRange d).map (wordContent word)).sum = word.length :=
    cDeg_wordContent word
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
  -- First d >= 1 (word nonempty)
  have hd1 : 1 ≤ d := by
    cases word with
    | nil => simp at hlong
    | cons a _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  -- d >= 2 (if d = 1, word has length >= 3, starts with [0, 0, ...] => br_self gives 0!)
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
  -- d >= 3 (if d = 2, each m_i <= n => word.length <= 2*n, contradicting hlong)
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

/-! ## 7. End-to-End 3/2-Power Class Bound (`c <= 32 n^(3/2)` and `c <= 32 sqrt(d) n`) -/

/-! ### 7.1 Combinatorial, packing, and arithmetic core (self-contained) -/

def projDeg {α : Type} (W : List α) (inB : α → Bool) (r : Nat) : Nat :=
  ((W.take r).filter (fun x => !inB x)).length

theorem projDeg_surj {α : Type} (W : List α) (inB : α → Bool) :
    ∀ v, v ≤ (W.filter (fun x => !inB x)).length →
      ∃ r, r ≤ W.length ∧ projDeg W inB r = v := by
  induction W with
  | nil =>
    intro v hv
    simp at hv
    exact ⟨0, by simp, by simp [projDeg, hv]⟩
  | cons x xs ih =>
    intro v hv
    cases hx : inB x
    · simp [hx] at hv
      cases v with
      | zero => exact ⟨0, Nat.zero_le _, by simp [projDeg]⟩
      | succ v' =>
        obtain ⟨r, hr, hdeg⟩ := ih v' (by omega)
        refine ⟨r + 1, Nat.succ_le_succ hr, ?_⟩
        simp [projDeg, List.take_succ_cons, hx]
        exact hdeg
    · simp [hx] at hv
      obtain ⟨r, hr, hdeg⟩ := ih v hv
      refine ⟨r + 1, Nat.succ_le_succ hr, ?_⟩
      simp [projDeg, List.take_succ_cons, hx]
      exact hdeg

theorem projDeg_attains_N_sub_q {α : Type} (W : List α) (inB : α → Bool) :
    let N := W.length + 1
    let q := (W.filter inB).length
    ∀ v, v < N - q → ∃ r, r < N ∧ projDeg W inB r = v := by
  intro N q v hv
  have hsum := filter_len_add_not W inB
  have hv' : v ≤ (W.filter (fun x => !inB x)).length := by omega
  obtain ⟨r, hr, hdeg⟩ := projDeg_surj W inB v hv'
  exact ⟨r, by omega, hdeg⟩

theorem pigeonhole_side_bound (N q : Nat) (side : Nat → Bool) (hq : 2 * q < N) :
    4 * ((List.range (N - q)).filter side).length ≥ N ∨
    4 * ((List.range (N - q)).filter (fun v => !side v)).length ≥ N := by
  have hsum := filter_len_add_not (List.range (N - q)) side
  rw [List.length_range] at hsum
  omega

theorem sum_mul_ge (ws cs : List Nat) (N : Nat)
    (hlen : ws.length = cs.length)
    (hc : ∀ c ∈ cs, 4 * c ≥ N) :
    4 * (List.zipWith (· * ·) cs ws).sum ≥ N * ws.sum := by
  induction ws generalizing cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp at hlen
      have hc0 : 4 * c ≥ N := hc c (by simp)
      have htail := ih cs hlen (fun c' hc' => hc c' (by simp [hc']))
      simp only [List.zipWith_cons_cons, List.sum_cons, Nat.mul_add]
      have hterm : 4 * (c * w) ≥ N * w := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right w hc0
      omega

theorem case1_triple_bound (ws cs : List Nat) (N : Nat)
    (hlen : ws.length = cs.length)
    (hq : 2 * ws.sum ≥ N)
    (hc : ∀ c ∈ cs, 4 * c ≥ N) :
    8 * (List.zipWith (· * ·) cs ws).sum ≥ N * N := by
  have h1 := sum_mul_ge ws cs N hlen hc
  have h2 : 2 * (N * ws.sum) ≥ N * N := by
    have : 2 * (N * ws.sum) = N * (2 * ws.sum) := by rw [Nat.mul_left_comm]
    rw [this]
    exact Nat.mul_le_mul_left N hq
  omega

theorem case2_triple_bound (N : Nat) (side : Nat → Bool) (cnt : Nat → Nat)
    (hc : ∀ h, h < N → 4 * cnt h ≥ N) :
    8 * (((List.range N).filter (fun h => side h)).map cnt).sum ≥ N * N ∨
    8 * (((List.range N).filter (fun h => !side h)).map cnt).sum ≥ N * N := by
  have hsplit : ∀ (L : List Nat), (∀ h ∈ L, 4 * cnt h ≥ N) →
      4 * ((L.filter (fun h => side h)).map cnt).sum +
      4 * ((L.filter (fun h => !side h)).map cnt).sum ≥ N * L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons x xs ih =>
      have hx := hL x (by simp)
      have hxs := ih (fun y hy => hL y (by simp [hy]))
      cases hs : side x <;>
        simp [hs, List.map_cons, List.sum_cons,
              List.length_cons, Nat.mul_add, Nat.mul_succ] <;> omega
  have htot := hsplit (List.range N) (fun h hh => hc h (List.mem_range.mp hh))
  rw [List.length_range] at htot
  omega

theorem square_density_from_N (N T : Nat) (h : 8 * T ≥ N * N) :
    32 * T ≥ (2 * N) * (2 * N) := by
  have heq : (2 * N) * (2 * N) = 4 * (N * N) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm N 2 N, ← Nat.mul_assoc]
  rw [heq]
  omega

structure Sq where
  ax : Nat
  ay : Nat
  side : Nat
  deriving DecidableEq

def inInterval (dir : Bool) (a D x : Nat) : Bool :=
  if dir then
    decide (x ≤ a ∧ a < x + D)
  else
    decide (a ≤ x ∧ x < a + D)

def inSq (dirX dirY : Bool) (q : Sq) (pt : Nat × Nat) : Bool :=
  inInterval dirX q.ax q.side pt.1 && inInterval dirY q.ay q.side pt.2

def intervalsMeet (dir : Bool) (a1 D1 a2 D2 : Nat) : Bool :=
  if dir then
    decide (a1 < a2 + D1 ∧ a2 < a1 + D2)
  else
    decide (a1 < a2 + D2 ∧ a2 < a1 + D1)

def sqsMeet (dirX dirY : Bool) (q1 q2 : Sq) : Bool :=
  intervalsMeet dirX q1.ax q1.side q2.ax q2.side &&
  intervalsMeet dirY q1.ay q1.side q2.ay q2.side

theorem inSq_both_implies_meet (dirX dirY : Bool) (q1 q2 : Sq) (pt : Nat × Nat)
    (h1 : inSq dirX dirY q1 pt = true) (h2 : inSq dirX dirY q2 pt = true) :
    sqsMeet dirX dirY q1 q2 = true := by
  simp only [inSq, Bool.and_eq_true] at h1 h2
  simp only [sqsMeet, Bool.and_eq_true]
  constructor
  · cases dirX <;> simp [inInterval, intervalsMeet] at h1 h2 ⊢ <;> omega
  · cases dirY <;> simp [inInterval, intervalsMeet] at h1 h2 ⊢ <;> omega

theorem meet_implies_anchor_box (dirX dirY : Bool) (q1 q2 : Sq)
    (hmeet : sqsMeet dirX dirY q1 q2 = true)
    (hle : q2.side ≤ q1.side) :
    (q2.ax + q1.side - 1 ≥ q1.ax ∧ q2.ax < q1.ax + q1.side) ∧
    (q2.ay + q1.side - 1 ≥ q1.ay ∧ q2.ay < q1.ay + q1.side) := by
  simp only [sqsMeet, Bool.and_eq_true] at hmeet
  constructor
  · cases dirX <;> simp [intervalsMeet] at hmeet <;> omega
  · cases dirY <;> simp [intervalsMeet] at hmeet <;> omega

theorem meeting_squares_card (dirX dirY : Bool) (q1 : Sq) (L : List Sq)
    (hnd : (L.map (fun q => (q.ax, q.ay))).Nodup)
    (hmeet : ∀ q ∈ L, sqsMeet dirX dirY q1 q = true)
    (hle : ∀ q ∈ L, q.side ≤ q1.side) :
    L.length ≤ 4 * (q1.side * q1.side) := by
  by_cases hD0 : q1.side = 0
  · cases L with
    | nil => simp
    | cons q qs =>
      have hm := hmeet q (by simp)
      have hl := hle q (by simp)
      simp only [sqsMeet, Bool.and_eq_true] at hm
      cases dirX <;> simp [intervalsMeet, hD0] at hm <;> omega
  · let D := q1.side
    let loX := q1.ax + 1 - D
    let loY := q1.ay + 1 - D
    let xs := (List.range (2 * D)).map (fun k => loX + k)
    let ys := (List.range (2 * D)).map (fun k => loY + k)
    let box := xs.flatMap (fun x => ys.map (fun y => (x, y)))
    have hbox_len : box.length = (2 * D) * (2 * D) := by
      have h1 : ∀ (U V : List Nat),
          (U.flatMap (fun x => V.map (fun y => (x, y)))).length =
          U.length * V.length := by
        intro U V
        induction U with
        | nil => simp
        | cons u us ih =>
          simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
      rw [h1]
      simp [xs, ys]
    have hsub : ∀ p ∈ L.map (fun q => (q.ax, q.ay)), p ∈ box := by
      intro p hp
      obtain ⟨q, hqL, rfl⟩ := List.mem_map.mp hp
      have ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ :=
        meet_implies_anchor_box dirX dirY q1 q (hmeet q hqL) (hle q hqL)
      have hx_mem : q.ax ∈ xs := by
        refine List.mem_map.mpr ⟨q.ax - loX, List.mem_range.mpr ?_, ?_⟩ <;> omega
      have hy_mem : q.ay ∈ ys := by
        refine List.mem_map.mpr ⟨q.ay - loY, List.mem_range.mpr ?_, ?_⟩ <;> omega
      exact List.mem_flatMap.mpr ⟨q.ax, hx_mem, List.mem_map.mpr ⟨q.ay, hy_mem, rfl⟩⟩
    have hcard := nodup_le_of_subset (L.map (fun q => (q.ax, q.ay))) box hnd hsub
    rw [List.length_map, hbox_len] at hcard
    have heq : (2 * D) * (2 * D) = 4 * (D * D) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm D 2 D, ← Nat.mul_assoc]
    dsimp only [D] at hcard heq
    omega

theorem exists_max_side (qs : List Sq) (hne : qs ≠ []) :
    ∃ qm ∈ qs, ∀ q ∈ qs, q.side ≤ qm.side := by
  induction qs with
  | nil => contradiction
  | cons q rest ih =>
    cases rest with
    | nil =>
      exact ⟨q, by simp, fun x hx => by simp at hx; subst hx; exact Nat.le_refl _⟩
    | cons r rs =>
      obtain ⟨qm, hqm, hmax⟩ := ih (by simp)
      by_cases h : q.side ≤ qm.side
      · refine ⟨qm, by simp [hqm], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hmax x hx
      · refine ⟨q, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · have := hmax x hx; omega

theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) (L : List α)
    (hnd : (L.map f).Nodup) : ((L.filter p).map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    cases hp : p x
    · simp [hp]; exact ih hxs
    · simp [hp]
      refine ⟨?_, ih hxs⟩
      intro y hyxs hpy hyfx
      exact hxnot (List.mem_map.mpr ⟨y, hyxs, hyfx⟩)

theorem filter_disjoint_preserves (dirX dirY : Bool) (q1 q2 : Sq)
    (hdisj : sqsMeet dirX dirY q1 q2 = false) (E : List (Nat × Nat)) :
    ((E.filter (fun pt => !inSq dirX dirY q1 pt)).filter (inSq dirX dirY q2)).length =
    (E.filter (inSq dirX dirY q2)).length := by
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro pt _
  cases h2 : inSq dirX dirY q2 pt
  · simp
  · cases h1 : inSq dirX dirY q1 pt
    · simp
    · have hm := inSq_both_implies_meet dirX dirY q1 q2 pt h1 h2
      rw [hdisj] at hm
      contradiction

theorem sqsMeet_self (dirX dirY : Bool) (q : Sq) (hpos : 1 ≤ q.side) :
    sqsMeet dirX dirY q q = true := by
  simp only [sqsMeet, Bool.and_eq_true]
  constructor <;> (cases dirX <;> cases dirY <;> simp [intervalsMeet] <;> omega)

theorem greedy_square_packing_bound (dirX dirY : Bool) :
    ∀ (k : Nat) (qs : List Sq) (E : List (Nat × Nat)),
      qs.length ≤ k →
      (qs.map (fun q => (q.ax, q.ay))).Nodup →
      (∀ q ∈ qs, 1 ≤ q.side) →
      (∀ q ∈ qs, 32 * (E.filter (inSq dirX dirY q)).length ≥ q.side * q.side) →
      qs.length ≤ 128 * E.length := by
  intro k
  induction k with
  | zero =>
    intro qs E hlen _ _ _
    have : qs.length = 0 := by omega
    omega
  | succ k ih =>
    intro qs E hlen hnd hpos hdens
    cases qs with
    | nil => simp
    | cons q0 rest =>
      obtain ⟨qm, hqm, hmax⟩ := exists_max_side (q0 :: rest) (by simp)
      let removed := (q0 :: rest).filter (fun q => sqsMeet dirX dirY qm q)
      let kept := (q0 :: rest).filter (fun q => !sqsMeet dirX dirY qm q)
      have hsplit_qs : removed.length + kept.length = (q0 :: rest).length :=
        filter_len_add_not (q0 :: rest) (fun q => sqsMeet dirX dirY qm q)
      have hqm_pos : 1 ≤ qm.side := hpos qm hqm
      have hqm_in_rem : qm ∈ removed :=
        List.mem_filter.mpr ⟨hqm, sqsMeet_self dirX dirY qm hqm_pos⟩
      have hrem_pos : 1 ≤ removed.length := List.length_pos_of_mem hqm_in_rem
      have hkept_le : kept.length ≤ k := by omega
      have hrem_nd : (removed.map (fun q => (q.ax, q.ay))).Nodup :=
        nodup_map_filter (fun q => (q.ax, q.ay)) (fun q => sqsMeet dirX dirY qm q) (q0 :: rest) hnd
      have hrem_card : removed.length ≤ 4 * (qm.side * qm.side) :=
        meeting_squares_card dirX dirY qm removed hrem_nd
          (fun q hq => (List.mem_filter.mp hq).2)
          (fun q hq => hmax q (List.mem_filter.mp hq).1)
      have hqm_dens := hdens qm hqm
      have hrem_E : removed.length ≤ 128 * (E.filter (inSq dirX dirY qm)).length := by omega
      let E_in := E.filter (inSq dirX dirY qm)
      let E_out := E.filter (fun pt => !inSq dirX dirY qm pt)
      have hsplit_E : E_in.length + E_out.length = E.length :=
        filter_len_add_not E (inSq dirX dirY qm)
      have hkept_nd : (kept.map (fun q => (q.ax, q.ay))).Nodup :=
        nodup_map_filter (fun q => (q.ax, q.ay)) (fun q => !sqsMeet dirX dirY qm q) (q0 :: rest) hnd
      have hkept_pos : ∀ q ∈ kept, 1 ≤ q.side :=
        fun q hq => hpos q (List.mem_filter.mp hq).1
      have hkept_dens : ∀ q ∈ kept,
          32 * (E_out.filter (inSq dirX dirY q)).length ≥ q.side * q.side := by
        intro q hq
        have ⟨hq_qs, hq_not⟩ := List.mem_filter.mp hq
        have hdisj : sqsMeet dirX dirY qm q = false := by
          cases hm : sqsMeet dirX dirY qm q <;> simp [hm] at hq_not ⊢
        rw [filter_disjoint_preserves dirX dirY qm q hdisj E]
        exact hdens q hq_qs
      have hkept_bound := ih kept E_out hkept_le hkept_nd hkept_pos hkept_dens
      dsimp only [E_in] at hsplit_E
      omega

theorem greedy_square_packing (dirX dirY : Bool) (qs : List Sq) (E : List (Nat × Nat))
    (hnd : (qs.map (fun q => (q.ax, q.ay))).Nodup)
    (hpos : ∀ q ∈ qs, 1 ≤ q.side)
    (hdens : ∀ q ∈ qs, 32 * (E.filter (inSq dirX dirY q)).length ≥ q.side * q.side) :
    qs.length ≤ 128 * E.length :=
  greedy_square_packing_bound dirX dirY qs.length qs E (Nat.le_refl _) hnd hpos hdens

theorem quadratic_from_intervals (n d c : Nat) (hn : 1 ≤ n)
    (h : c * (c - 1) / 2 ≤ 4 * n * c + 384 * d * n * n) :
    c * c ≤ 9 * n * c + 768 * d * n * n := by
  cases c with
  | zero => simp
  | succ c' =>
    have heq : (c' + 1) * (c' + 1) = (c' + 1) * c' + (c' + 1) := by rw [Nat.mul_succ]
    have hsub : (c' + 1) - 1 = c' := by omega
    rw [hsub] at h
    have heven : c' * (c' + 1) % 2 = 0 := by
      have : c' % 2 = 0 ∨ c' % 2 = 1 := by omega
      rcases this with h0 | h1
      · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
        have : c' * (c' + 1) = 2 * (m * (c' + 1)) := by rw [hm, Nat.mul_assoc]
        omega
      · have h2e : (c' + 1) % 2 = 0 := by omega
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h2e
        have : c' * (c' + 1) = 2 * (c' * m) := by rw [hm, Nat.mul_left_comm]
        omega
    have hexact : (c' + 1) * c' = 2 * ((c' + 1) * c' / 2) := by
      rw [Nat.mul_comm (c' + 1) c']; omega
    have h8 : 2 * (4 * n * (c' + 1)) = 8 * n * (c' + 1) := by simp only [← Nat.mul_assoc]
    have h768 : 2 * (384 * d * n * n) = 768 * d * n * n := by simp only [← Nat.mul_assoc]
    have h2' : (c' + 1) * c' ≤ 8 * n * (c' + 1) + 768 * d * n * n := by omega
    have hnc : c' + 1 ≤ n * (c' + 1) := by
      calc c' + 1 = 1 * (c' + 1) := (Nat.one_mul _).symm
        _ ≤ n * (c' + 1) := Nat.mul_le_mul_right _ hn
    have h9 : 8 * n * (c' + 1) + (c' + 1) ≤ 9 * n * (c' + 1) := by
      have : 9 * n * (c' + 1) = 8 * n * (c' + 1) + n * (c' + 1) := by
        rw [show 9 * n = 8 * n + n by omega, Nat.add_mul]
      omega
    omega

theorem three_halves_large (n d c : Nat)
    (hquad : c * c ≤ 9 * n * c + 768 * d * n * n)
    (hlarge : 36 * n ≤ c) :
    c * c ≤ 1024 * d * n * n := by
  have habs : 36 * n * c ≤ c * c := Nat.mul_le_mul_right c hlarge
  have h4 : 4 * (9 * n * c) = 36 * n * c := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have h3 : 3 * (c * c) ≤ 4 * (768 * d * n * n) := by omega
  have h1024 : 4 * (768 * d * n * n) = 3 * (1024 * d * n * n) := by simp only [← Nat.mul_assoc]
  omega

theorem three_halves_bound (n d c : Nat) (hn : 1 ≤ n)
    (hlong : 2 * n < c → 1 ≤ d ∧ d < n ∧ c * (c - 1) / 2 ≤ 4 * n * c + 384 * d * n * n) :
    c * c ≤ 1024 * n * n * n := by
  by_cases hshort : c ≤ 2 * n
  · have hc2 : c * c ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hshort hshort
    have h4 : (2 * n) * (2 * n) = 4 * n * n := by
      rw [Nat.mul_assoc, Nat.mul_left_comm n 2 n, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hnn : 4 * n * n ≤ 4 * n * n * n := by
      calc 4 * n * n = (4 * n * n) * 1 := (Nat.mul_one _).symm
        _ ≤ (4 * n * n) * n := Nat.mul_le_mul_left _ hn
    have hle : 4 * n * n * n ≤ 1024 * n * n * n := by
      have : 4 ≤ 1024 := by omega
      exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n this))
    omega
  · obtain ⟨hd1, hdn, hint⟩ := hlong (by omega)
    have hn2 : 2 ≤ n := by omega
    have hquad := quadratic_from_intervals n d c hn hint
    by_cases h36 : 36 * n ≤ c
    · have hdn2 := three_halves_large n d c hquad h36
      have hdn3 : 1024 * d * n * n ≤ 1024 * n * n * n := by
        have h1 : 1024 * d ≤ 1024 * n := Nat.mul_le_mul_left 1024 (Nat.le_of_lt hdn)
        exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right n h1)
      omega
    · have hc36 : c ≤ 36 * n := by omega
      have hc2 : c * c ≤ (36 * n) * (36 * n) := Nat.mul_le_mul hc36 hc36
      have h1296 : (36 * n) * (36 * n) = 1296 * n * n := by
        rw [Nat.mul_assoc, Nat.mul_left_comm n 36 n, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have hcmp : 1296 * n * n ≤ 1024 * n * n * n := by
        have h1 : 1296 ≤ 1024 * n := by omega
        have h2 : 1296 * n ≤ (1024 * n) * n := Nat.mul_le_mul_right n h1
        have h3 : 1296 * n * n ≤ (1024 * n * n) * n := Nat.mul_le_mul_right n h2
        exact h3
      omega

/-! ### 7.2 Projection degree, sliding bound `N <= 2*n`, and the `B_h`-projection Claim -/

theorem cProj_add {d : Nat} (inB : Fin d → Bool) (α β : Content d) :
    cProj inB (cAdd α β) = cAdd (cProj inB α) (cProj inB β) := by
  funext i
  cases hi : inB i <;> simp [cProj, cAdd, hi]

theorem cDeg_sub {d : Nat} (α β : Content d) (hle : cLe β α) :
    cDeg (cSub α β) + cDeg β = cDeg α := by
  have h : cAdd (cSub α β) β = α := by
    funext i; have := hle i; simp [cAdd, cSub]; omega
  rw [← cDeg_add, h]

theorem cDeg_cProj_cUnit {d : Nat} (inB : Fin d → Bool) (x : Fin d) :
    cDeg (cProj inB (cUnit x)) = if inB x then 0 else 1 := by
  cases hx : inB x
  · have heq : cProj inB (cUnit x) = cUnit x := by
      funext i
      by_cases hi : i = x
      · subst hi; simp [cProj, cUnit, hx]
      · cases hbi : inB i <;> simp [cProj, cUnit, hi, hbi]
    rw [heq, cDeg_unit]; rfl
  · have heq : cProj inB (cUnit x) = cZero d := by
      funext i
      by_cases hi : i = x
      · subst hi; simp [cProj, cZero, hx]
      · cases hbi : inB i <;> simp [cProj, cUnit, cZero, hi, hbi]
    rw [heq, cDeg_zero]; rfl

theorem cDeg_cProj_wordContent {d : Nat} (inB : Fin d → Bool) (w : List (Fin d)) :
    cDeg (cProj inB (wordContent w)) = (w.filter (fun x => !inB x)).length := by
  induction w with
  | nil =>
    have h0 : cProj inB (cZero d) = cZero d := by
      funext i; cases hbi : inB i <;> simp [cProj, cZero, hbi]
    simp [wordContent, h0, cDeg_zero]
  | cons x xs ih =>
    rw [wordContent, cProj_add, cDeg_add, cDeg_cProj_cUnit, ih]
    cases hx : inB x <;> simp [hx] <;> omega

theorem cLe_add_right {d : Nat} (α β γ : Content d) (hle : cLe γ β) :
    cLe γ (cAdd α β) := by
  intro i; have := hle i; simp [cAdd]; omega

/-- Core active-content half-interval claim: for k > N and h < N with 2 * q_h < N,
    H_{b_{k-h}} contains >= N/4 distinct active output contents all lying in I
    (side = false) or all lying in J (side = true). -/
theorem peel_claim {d : Nat} (L : GradedLieRing d)
    (i j : Nat) (hi : 2 ≤ i) (hij : i ≤ j)
    (cP0 : Content d) (P0 : L.A) (S0 : List (Fin d))
    (hP0 : L.hasContent cP0 P0) (hcP0 : cDeg cP0 = i - 1)
    (b0 : Fin d) (bs W : List (Fin d))
    (hsum : W.length + (Tree.combFrom (Tree.leaf b0) bs).weight = j - i + 1)
    (hslide : ∀ r ≤ W.length,
      actLetters L (L.br (actLetters L P0 (W.take r)) ((Tree.combFrom (Tree.leaf b0) bs).eval L))
        (W.drop r ++ S0) ≠ L.zero)
    (hkN : W.length + 1 < (Tree.combFrom (Tree.leaf b0) bs).weight)
    (h : Nat) (hh : h < W.length + 1)
    (hq : 2 * (W.filter (peeledSet bs h)).length < W.length + 1) :
    let N := W.length + 1
    let b := bs[bs.length - 1 - h]'(by
      have hw : (Tree.combFrom (Tree.leaf b0) bs).weight = 1 + bs.length := by
        simp [Tree.combFrom_weight, Tree.weight]
      omega)
    ∃ (side : Bool) (C : List (Content d)),
      C.Nodup ∧
      4 * C.length ≥ N ∧
      ∀ α ∈ C, L.ActiveOutput b α ∧
        (if side then inInterval true j (2 * N) (cDeg α) = true
                 else inInterval false i (2 * N) (cDeg α) = true) := by
  classical
  intro N b
  let U := Tree.combFrom (Tree.leaf b0) bs
  have hUw : U.weight = 1 + bs.length := by simp [U, Tree.combFrom_weight, Tree.weight]
  have hlt_bs : h < bs.length := by dsimp only [U] at hUw; omega
  let inB := peeledSet bs h
  let q := (W.filter inB).length
  have hex_v : ∀ v, v < N - q →
      ∃ (isR : Bool) (α : Content d),
        L.ActiveOutput b α ∧
        (if isR then
            inInterval true j (2 * N) (cDeg α) = true ∧
            cDeg (cProj inB α) = cDeg (cProj inB cP0) + v + cDeg (cProj inB U.content)
         else
            inInterval false i (2 * N) (cDeg α) = true ∧
            cDeg (cProj inB α) = cDeg (cProj inB cP0) + v + cDeg (cProj inB (cUnit b))) := by
    intro v hv
    obtain ⟨r, hrN, hproj⟩ := projDeg_attains_N_sub_q W inB v hv
    have hrW : r ≤ W.length := by omega
    let Pr := actLetters L P0 (W.take r)
    let cPr := cAdd cP0 (wordContent (W.take r))
    have hPr : L.hasContent cPr Pr := actLetters_hasContent L hP0 (W.take r)
    have hcPr : cDeg cPr = (i - 1) + r := by
      simp [cPr, cDeg_add, hcP0, cDeg_wordContent, List.length_take, Nat.min_eq_left hrW]
    obtain ⟨cL, cR, hLs, hRs, hdL, hdR, hcR_le, hact⟩ :=
      peel_step_activeOutput L b0 bs h hlt_bs cPr Pr (W.drop r ++ S0) hPr (hslide r hrW)
    rcases hact with hL | hR
    · refine ⟨false, cAdd (cAdd cPr cL) (cUnit b), hL, ?_, ?_⟩
      · have hdeg : cDeg (cAdd (cAdd cPr cL) (cUnit b)) = i + r + cDeg cL := by
          simp [cDeg_add, hcPr, cDeg_unit]; omega
        simp only [inInterval, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        omega
      · rw [cProj_add, cProj_add_supported inB cPr cL hLs, cProj_add, cDeg_add, cDeg_add,
            cDeg_cProj_wordContent]
        change cDeg (cProj inB cP0) + projDeg W inB r + cDeg (cProj inB (cUnit b)) = _
        rw [hproj]
    · refine ⟨true, cSub (cAdd cPr U.content) cR, hR, ?_, ?_⟩
      · have hcR_le' : cLe cR (cAdd cPr U.content) := cLe_add_right cPr U.content cR hcR_le
        have hsub := cDeg_sub (cAdd cPr U.content) cR hcR_le'
        have hdeg : cDeg (cAdd cPr U.content) = (i - 1) + r + U.weight := by
          simp [cDeg_add, hcPr, Tree.cDeg_content]
        simp only [inInterval, ↓reduceIte, decide_eq_true_eq]
        dsimp only [U, N] at hdeg hsub ⊢
        omega
      · rw [cProj_sub_supported inB (cAdd cPr U.content) cR hRs, cProj_add, cProj_add,
            cDeg_add, cDeg_add, cDeg_cProj_wordContent]
        change cDeg (cProj inB cP0) + projDeg W inB r + cDeg (cProj inB U.content) = _
        rw [hproj]
  let sideFn (v : Nat) : Bool :=
    if hv : v < N - q then Classical.choose (hex_v v hv) else false
  let contFn (v : Nat) : Content d :=
    if hv : v < N - q then Classical.choose (Classical.choose_spec (hex_v v hv)) else cZero d
  have hspec : ∀ v (hv : v < N - q),
      L.ActiveOutput b (contFn v) ∧
      (if sideFn v then
          inInterval true j (2 * N) (cDeg (contFn v)) = true ∧
          cDeg (cProj inB (contFn v)) = cDeg (cProj inB cP0) + v + cDeg (cProj inB U.content)
       else
          inInterval false i (2 * N) (cDeg (contFn v)) = true ∧
          cDeg (cProj inB (contFn v)) = cDeg (cProj inB cP0) + v + cDeg (cProj inB (cUnit b))) := by
    intro v hv
    simp only [sideFn, contFn, hv, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hex_v v hv))
  rcases pigeonhole_side_bound N q sideFn hq with hRbig | hLbig
  · let vs := (List.range (N - q)).filter sideFn
    refine ⟨true, vs.map contFn, ?_, by simpa [vs] using hRbig, ?_⟩
    · have hnd_vs : vs.Nodup := nodup_filter _ (List.nodup_range)
      apply nodup_map_on _ hnd_vs
      intro v1 hv1 v2 hv2 heq
      have ⟨hr1, hs1⟩ := List.mem_filter.mp hv1
      have ⟨hr2, hs2⟩ := List.mem_filter.mp hv2
      have ⟨_, hsp1⟩ := hspec v1 (List.mem_range.mp hr1)
      have ⟨_, hsp2⟩ := hspec v2 (List.mem_range.mp hr2)
      simp only [hs1, ↓reduceIte] at hsp1
      simp only [hs2, ↓reduceIte] at hsp2
      have hcd := congrArg (fun α => cDeg (cProj inB α)) heq
      omega
    · intro α hα
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hα
      have ⟨hr, hs⟩ := List.mem_filter.mp hv
      have ⟨hact, hsp⟩ := hspec v (List.mem_range.mp hr)
      simp only [hs, ↓reduceIte] at hsp
      exact ⟨hact, hsp.1⟩
  · let vs := (List.range (N - q)).filter (fun v => !sideFn v)
    refine ⟨false, vs.map contFn, ?_, by simpa [vs] using hLbig, ?_⟩
    · have hnd_vs : vs.Nodup := nodup_filter _ (List.nodup_range)
      apply nodup_map_on _ hnd_vs
      intro v1 hv1 v2 hv2 heq
      have ⟨hr1, hs1⟩ := List.mem_filter.mp hv1
      have ⟨hr2, hs2⟩ := List.mem_filter.mp hv2
      have hs1' : sideFn v1 = false := by cases h : sideFn v1 <;> simp [h] at hs1 ⊢
      have hs2' : sideFn v2 = false := by cases h : sideFn v2 <;> simp [h] at hs2 ⊢
      have ⟨_, hsp1⟩ := hspec v1 (List.mem_range.mp hr1)
      have ⟨_, hsp2⟩ := hspec v2 (List.mem_range.mp hr2)
      simp only [hs1', Bool.false_eq_true, ↓reduceIte] at hsp1
      simp only [hs2', Bool.false_eq_true, ↓reduceIte] at hsp2
      have hcd := congrArg (fun α => cDeg (cProj inB α)) heq
      omega
    · intro α hα
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hα
      have ⟨hr, hs⟩ := List.mem_filter.mp hv
      have hs' : sideFn v = false := by cases h : sideFn v <;> simp [h] at hs ⊢
      have ⟨hact, hsp⟩ := hspec v (List.mem_range.mp hr)
      simp only [hs', Bool.false_eq_true, ↓reduceIte] at hsp
      exact ⟨hact, hsp.1⟩

/-- Every sliding comb placement satisfies N = W.length + 1 <= 2 * n. -/
theorem sliding_N_le_two_n {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (cP0 : Content d) (P0 : L.A) (S0 : List (Fin d))
    (hP0 : L.hasContent cP0 P0)
    (b0 : Fin d) (bs W : List (Fin d))
    (hslide : ∀ r ≤ W.length,
      actLetters L (L.br (actLetters L P0 (W.take r)) ((Tree.combFrom (Tree.leaf b0) bs).eval L))
        (W.drop r ++ S0) ≠ L.zero) :
    W.length + 1 ≤ 2 * n := by
  classical
  let N := W.length + 1
  let U := Tree.combFrom (Tree.leaf b0) bs
  cases hbs : bs with
  | nil =>
    obtain ⟨Hb, hHb_len, hHb_cov⟩ := hRank b0
    let outs := (List.range N).map (fun r => cAdd (cAdd cP0 (wordContent (W.take r))) (cUnit b0))
    have hnd : outs.Nodup := by
      apply nodup_map_on _ List.nodup_range
      intro r1 hr1 r2 hr2 heq
      have h1 : r1 ≤ W.length := by have := List.mem_range.mp hr1; omega
      have h2 : r2 ≤ W.length := by have := List.mem_range.mp hr2; omega
      have hd := congrArg cDeg heq
      simp [cDeg_add, cDeg_wordContent, cDeg_unit, List.length_take,
            Nat.min_eq_left h1, Nat.min_eq_left h2] at hd
      omega
    have hsub : ∀ α ∈ outs, α ∈ Hb := by
      intro α hα
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα
      have hrW : r ≤ W.length := by have := List.mem_range.mp hr; omega
      apply hHb_cov
      have hnz := hslide r hrW
      rw [hbs] at hnz
      simp only [Tree.combFrom, Tree.eval] at hnz
      have hbr := actLetters_prefix_ne_zero L hnz
      exact L.activeOutput_of_br (actLetters_hasContent L hP0 (W.take r)) hbr
    have hcard := nodup_le_of_subset outs Hb hnd hsub
    simp only [outs, List.length_map, List.length_range] at hcard
    omega
  | cons b1 bs1 =>
    have hpos_bs : 0 < bs.length := by rw [hbs]; simp
    let b := bs[bs.length - 1]'(by omega)
    obtain ⟨Hb, hHb_len, hHb_cov⟩ := hRank b
    have hex_r : ∀ r < N,
        L.ActiveOutput b (cAdd (cAdd cP0 (wordContent (W.take r))) (cUnit b)) ∨
        L.ActiveOutput b (cAdd (cAdd cP0 (wordContent (W.take r))) U.content) := by
      intro r hr
      have hrW : r ≤ W.length := by omega
      obtain ⟨cL, cR, _, _, hdL, hdR, _, hact⟩ :=
        peel_step_activeOutput L b0 bs 0 hpos_bs (cAdd cP0 (wordContent (W.take r)))
          (actLetters L P0 (W.take r)) (W.drop r ++ S0)
          (actLetters_hasContent L hP0 (W.take r)) (hslide r hrW)
      have hcL0 : cL = cZero d := by
        funext z
        have hle : cL z ≤ cDeg cL := by
          have : cL z ≤ ((List.finRange d).map cL).sum := by
            have hmem : z ∈ List.finRange d := List.mem_finRange z
            have hgen : ∀ (L' : List (Fin d)), z ∈ L' → cL z ≤ (L'.map cL).sum := by
              intro L'; induction L' with
              | nil => intro h; contradiction
              | cons a as ih =>
                intro h; rcases List.mem_cons.mp h with rfl | has
                · simp
                · have := ih has; simp; omega
            exact hgen (List.finRange d) hmem
          exact this
        simp [cZero]; omega
      have hcR0 : cR = cZero d := by
        funext z
        have hle : cR z ≤ cDeg cR := by
          have hmem : z ∈ List.finRange d := List.mem_finRange z
          have hgen : ∀ (L' : List (Fin d)), z ∈ L' → cR z ≤ (L'.map cR).sum := by
            intro L'; induction L' with
            | nil => intro h; contradiction
            | cons a as ih =>
              intro h; rcases List.mem_cons.mp h with rfl | has
              · simp
              · have := ih has; simp; omega
          exact hgen (List.finRange d) hmem
        simp [cZero]; omega
      rcases hact with hL | hR
      · left; simpa [b, hcL0, cAdd_zero_right] using hL
      · right
        have hsub0 : cSub (cAdd (cAdd cP0 (wordContent (W.take r))) U.content) (cZero d) =
            cAdd (cAdd cP0 (wordContent (W.take r))) U.content := by
          funext z; simp [cSub, cZero]
        simpa [b, U, hcR0, hsub0] using hR
    let isL (r : Nat) : Bool :=
      decide (L.ActiveOutput b (cAdd (cAdd cP0 (wordContent (W.take r))) (cUnit b)))
    let rsL := (List.range N).filter isL
    let rsR := (List.range N).filter (fun r => !isL r)
    have hsplit : rsL.length + rsR.length = N := by
      have := filter_len_add_not (List.range N) isL
      rw [List.length_range] at this; exact this
    have hL_le : rsL.length ≤ n := by
      let outsL := rsL.map (fun r => cAdd (cAdd cP0 (wordContent (W.take r))) (cUnit b))
      have hnd : outsL.Nodup := by
        apply nodup_map_on _ (nodup_filter _ List.nodup_range)
        intro r1 hr1 r2 hr2 heq
        have h1 : r1 ≤ W.length := by have := List.mem_range.mp (List.mem_filter.mp hr1).1; omega
        have h2 : r2 ≤ W.length := by have := List.mem_range.mp (List.mem_filter.mp hr2).1; omega
        have hd := congrArg cDeg heq
        simp [cDeg_add, cDeg_wordContent, cDeg_unit, List.length_take,
              Nat.min_eq_left h1, Nat.min_eq_left h2] at hd
        omega
      have hsub : ∀ α ∈ outsL, α ∈ Hb := by
        intro α hα
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα
        exact hHb_cov _ (of_decide_eq_true (List.mem_filter.mp hr).2)
      have hcard := nodup_le_of_subset outsL Hb hnd hsub
      simp only [outsL, List.length_map] at hcard; omega
    have hR_le : rsR.length ≤ n := by
      let outsR := rsR.map (fun r => cAdd (cAdd cP0 (wordContent (W.take r))) U.content)
      have hnd : outsR.Nodup := by
        apply nodup_map_on _ (nodup_filter _ List.nodup_range)
        intro r1 hr1 r2 hr2 heq
        have h1 : r1 ≤ W.length := by have := List.mem_range.mp (List.mem_filter.mp hr1).1; omega
        have h2 : r2 ≤ W.length := by have := List.mem_range.mp (List.mem_filter.mp hr2).1; omega
        have hd := congrArg cDeg heq
        simp [cDeg_add, cDeg_wordContent, List.length_take,
              Nat.min_eq_left h1, Nat.min_eq_left h2] at hd
        omega
      have hsub : ∀ α ∈ outsR, α ∈ Hb := by
        intro α hα
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα
        have ⟨hmem, hnotL⟩ := List.mem_filter.mp hr
        have hnot : ¬ L.ActiveOutput b (cAdd (cAdd cP0 (wordContent (W.take r))) (cUnit b)) := by
          intro hact
          have : isL r = true := decide_eq_true hact
          simp [this] at hnotL
        rcases hex_r r (List.mem_range.mp hmem) with hL | hR
        · exact absurd hL hnot
        · exact hHb_cov _ hR
      have hcard := nodup_le_of_subset outsR Hb hnd hsub
      simp only [outsR, List.length_map] at hcard; omega
    omega

/-! ### 7.3 Case 1 and Case 2 dense square construction for every long interval -/

theorem exists_least_nat (P : Nat → Prop) :
    ∀ B, (∃ m ≤ B, P m) → ∃ m ≤ B, P m ∧ ∀ m' < m, ¬ P m' := by
  intro B
  induction B with
  | zero =>
    intro ⟨m, hm, hp⟩
    exact ⟨0, Nat.le_refl 0, (by omega : m = 0) ▸ hp, fun _ hlt => by omega⟩
  | succ B ih =>
    intro ⟨m, hm, hp⟩
    by_cases hprev : ∃ m' ≤ B, P m'
    · obtain ⟨m0, hm0, hp0, hmin0⟩ := ih hprev
      exact ⟨m0, by omega, hp0, hmin0⟩
    · refine ⟨B + 1, Nat.le_refl _, ?_, ?_⟩
      · have : m = B + 1 := by
          by_cases hle : m ≤ B
          · exact absurd ⟨m, hle, hp⟩ hprev
          · omega
        exact this ▸ hp
      · intro m' hm' hp'
        exact hprev ⟨m', by omega, hp'⟩

theorem nodup_flatMap_disjoint {α β : Type} (L : List α) (f : α → List β)
    (hnd : L.Nodup)
    (hnd_f : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a1 ∈ L, ∀ a2 ∈ L, a1 ≠ a2 → ∀ x ∈ f a1, x ∉ f a2) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ⟨hanot, has⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd_f a (by simp),
            ih has (fun x hx => hnd_f x (by simp [hx]))
                   (fun a1 h1 a2 h2 hne => hdisj a1 (by simp [h1]) a2 (by simp [h2]) hne),
            ?_⟩
    intro x hx y hy heq
    subst heq
    obtain ⟨a2, ha2, hxa2⟩ := List.mem_flatMap.mp hy
    have hne : a ≠ a2 := fun e => hanot (e ▸ ha2)
    exact hdisj a (by simp) a2 (by simp [ha2]) hne x hx hxa2

theorem length_flatMap_eq_sum {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map (fun a => (f a).length)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]

theorem sum_cUnit_nodup {d : Nat} (x : Fin d) (L : List (Fin d)) (hnd : L.Nodup) :
    (L.map (cUnit x)).sum = if x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ⟨hanot, has⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.sum_cons, ih has]
    by_cases hax : a = x
    · subst hax
      have hnot : a ∉ as := hanot
      simp [cUnit, hnot]
    · have hxa : x ≠ a := fun e => hax e.symm
      by_cases hmem : x ∈ as
      · simp [cUnit, hax, hmem]
      · simp [cUnit, hax, hxa, hmem]

theorem sum_wordContent_filter_finRange {d : Nat} (p : Fin d → Bool) (W : List (Fin d)) :
    (((List.finRange d).filter p).map (wordContent W)).sum = (W.filter p).length := by
  let L := (List.finRange d).filter p
  have hnd : L.Nodup := nodup_filter p (List.nodup_finRange d)
  induction W with
  | nil =>
    have h0 : ∀ K : List (Fin d), (K.map (cZero d)).sum = 0 := by
      intro K; induction K with | nil => rfl | cons _ _ ih => simpa [cZero] using ih
    simpa [wordContent] using h0 L
  | cons x xs ih =>
    have hadd : ∀ K : List (Fin d),
        (K.map (cAdd (cUnit x) (wordContent xs))).sum =
        (K.map (cUnit x)).sum + (K.map (wordContent xs)).sum := by
      intro K; induction K with
      | nil => simp
      | cons a as ihK => simp [cAdd, ihK]; omega
    rw [wordContent, hadd L, sum_cUnit_nodup x L hnd, ih]
    have hmem_iff : x ∈ L ↔ p x = true := by
      simp [L, List.mem_filter, List.mem_finRange]
    cases hpx : p x
    · have hnot : x ∉ L := fun h => by rw [hmem_iff.mp h] at hpx; contradiction
      simp [hpx, hnot]
    · have hmem : x ∈ L := hmem_iff.mpr hpx
      simp [hpx, hmem]; omega

theorem combFrom_eval_eq_actLetters {d : Nat} (L : GradedLieRing d) (t : Tree d) (ws : List (Fin d)) :
    (Tree.combFrom t ws).eval L = actLetters L (t.eval L) ws := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih => exact ih (Tree.node t (Tree.leaf w))

/-- Every prefix V_h = combFrom (leaf b0) (bs.take (bs.length - h)) of a nonzero comb U
    is nonzero and gives an ActiveOutput of b_h = bs[bs.length - 1 - h] of degree k - h. -/
theorem comb_prefix_activeOutput {d : Nat} (L : GradedLieRing d)
    (b0 : Fin d) (bs : List (Fin d))
    (hU : (Tree.combFrom (Tree.leaf b0) bs).eval L ≠ L.zero)
    (h : Nat) (hh : h < bs.length) :
    let idx := bs.length - 1 - h
    let b := bs[idx]'(by omega)
    let V := Tree.combFrom (Tree.leaf b0) (bs.take (bs.length - h))
    L.ActiveOutput b V.content ∧ cDeg V.content = bs.length + 1 - h := by
  intro idx b V
  have hsplit : bs = bs.take (bs.length - h) ++ bs.drop (bs.length - h) :=
    (List.take_append_drop _ _).symm
  have hU_eq : (Tree.combFrom (Tree.leaf b0) bs).eval L =
      actLetters L (V.eval L) (bs.drop (bs.length - h)) := by
    have h1 : Tree.combFrom (Tree.leaf b0) bs =
        Tree.combFrom V (bs.drop (bs.length - h)) := by
      rw [← Tree.combFrom_append, ← hsplit]
    rw [h1, combFrom_eval_eq_actLetters]
  rw [hU_eq] at hU
  have hV_nz : V.eval L ≠ L.zero := actLetters_prefix_ne_zero L hU
  have htake : bs.take (bs.length - h) = bs.take idx ++ [b] := by
    have heq : bs.length - h = idx + 1 := by omega
    rw [heq, List.take_succ_eq_append_getElem (by omega)]
  let Vprev := Tree.combFrom (Tree.leaf b0) (bs.take idx)
  have hV_node : V = Tree.node Vprev (Tree.leaf b) := by
    dsimp only [V, Vprev]
    rw [htake, Tree.combFrom_append]; rfl
  have hbr_nz : L.br (Vprev.eval L) (L.gen b) ≠ L.zero := by
    simpa [hV_node, Tree.eval] using hV_nz
  have hact := L.activeOutput_of_br (Vprev.eval_hasContent L) hbr_nz
  have hct : cAdd Vprev.content (cUnit b) = V.content := by
    rw [hV_node]; rfl
  rw [hct] at hact
  refine ⟨hact, ?_⟩
  rw [Tree.cDeg_content]
  simp [V, Tree.combFrom_weight, Tree.weight, List.length_take]
  omega

def sqDirX (typ : Fin 3) : Bool := if typ.val = 2 then true else false
def sqDirY (_typ : Fin 3) : Bool := true

/-- Given a long interval (i, j) with k > N, construct a Type 0, 1, or 2 square
    of side 2*N containing a Nodup list of >= (2*N)^2 / 32 active triples. -/
theorem interval_classify {d : Nat} (L : GradedLieRing d)
    (i j : Nat) (hi : 2 ≤ i) (hij : i ≤ j)
    (cP0 : Content d) (P0 : L.A) (S0 : List (Fin d))
    (hP0 : L.hasContent cP0 P0) (hcP0 : cDeg cP0 = i - 1)
    (b0 : Fin d) (bs W : List (Fin d))
    (hsum : W.length + (Tree.combFrom (Tree.leaf b0) bs).weight = j - i + 1)
    (hslide : ∀ r ≤ W.length,
      actLetters L (L.br (actLetters L P0 (W.take r)) ((Tree.combFrom (Tree.leaf b0) bs).eval L))
        (W.drop r ++ S0) ≠ L.zero)
    (hkN : W.length + 1 < (Tree.combFrom (Tree.leaf b0) bs).weight) :
    let N := W.length + 1
    let ell := j - i + 1
    ∃ (typ : Fin 3) (q : Sq) (T : List (Fin d × Content d × Content d)),
      q.side = 2 * N ∧
      (typ.val = 0 → q.ax = i ∧ q.ay = j) ∧
      (typ.val = 1 → q.ax = i ∧ q.ay = ell) ∧
      (typ.val = 2 → q.ax = j ∧ q.ay = ell) ∧
      T.Nodup ∧
      32 * T.length ≥ q.side * q.side ∧
      ∀ t ∈ T, L.ActiveOutput t.1 t.2.1 ∧ L.ActiveOutput t.1 t.2.2 ∧
        inSq (sqDirX typ) (sqDirY typ) q (cDeg t.2.1, cDeg t.2.2) = true := by
  classical
  intro N ell
  let U := Tree.combFrom (Tree.leaf b0) bs
  have hUw : U.weight = 1 + bs.length := by simp [U, Tree.combFrom_weight, Tree.weight]
  have hN_le_bs : N ≤ bs.length := by dsimp only [U, N] at hUw ⊢; omega
  by_cases hcase1 : ∃ m ≤ N, 2 * (W.filter (peeledSet bs m)).length ≥ N
  · -- Case 1: take minimal m <= N with 2 * q_m >= N -> Type 0 square (i, j) of side 2*N
    obtain ⟨m, hmN, hqm, hmin⟩ :=
      exists_least_nat (fun m => 2 * (W.filter (peeledSet bs m)).length ≥ N) N hcase1
    let Buniq := (List.finRange d).filter (peeledSet bs m)
    have hB_nd : Buniq.Nodup := nodup_filter _ (List.nodup_finRange d)
    have hsum_w : (Buniq.map (wordContent W)).sum = (W.filter (peeledSet bs m)).length :=
      sum_wordContent_filter_finRange (peeledSet bs m) W
    -- For each b in Buniq, find its first peel h < m, apply peel_claim, pair with w_b from W!
    have hex_b : ∀ b, b ∈ Buniq →
        ∃ (Tb : List (Fin d × Content d × Content d)) (cb : Nat),
          Tb.Nodup ∧
          4 * cb ≥ N ∧
          Tb.length = cb * wordContent W b ∧
          ∀ t ∈ Tb, t.1 = b ∧ L.ActiveOutput b t.2.1 ∧ L.ActiveOutput b t.2.2 ∧
            inSq false true ⟨i, j, 2 * N⟩ (cDeg t.2.1, cDeg t.2.2) = true := by
      intro b hb
      have hb_peel : b ∈ bs.drop (bs.length - m) := of_decide_eq_true (List.mem_filter.mp hb).2
      obtain ⟨p, hp, hgetp⟩ := List.mem_iff_getElem.mp hb_peel
      have hlen_drop : (bs.drop (bs.length - m)).length = m := by
        rw [List.length_drop]; omega
      have hpm : p < m := by omega
      let h_b := m - 1 - p
      have h_b_lt_m : h_b < m := by omega
      have h_b_lt_N : h_b < N := by omega
      have h_b_lt_bs : h_b < bs.length := by omega
      have hget_b : bs[bs.length - 1 - h_b]'(by omega) = b := by
        have hidx : bs.length - m + p = bs.length - 1 - h_b := by omega
        have h1 : (bs.drop (bs.length - m))[p]'hp = bs[bs.length - m + p]'(by omega) :=
          List.getElem_drop
        rw [h1] at hgetp
        simpa [hidx] using hgetp
      have hq_hb : 2 * (W.filter (peeledSet bs h_b)).length < N := by
        have hnot := hmin h_b h_b_lt_m
        omega
      obtain ⟨side, Cb, hCb_nd, hCb_card, hCb_spec⟩ :=
        peel_claim L i j hi hij cP0 P0 S0 hP0 hcP0 b0 bs W hsum hslide hkN h_b h_b_lt_N hq_hb
      rw [hget_b] at hCb_spec
      -- Build the w_b distinct active outputs of b from positions in W where W[p] = b
      let bPos := (List.finRange W.length).filter (fun p => decide (W[p] = b))
      have hbPos_len : bPos.length = wordContent W b := by
        rw [wordContent_count]
        have hmap : (List.finRange W.length).map (fun p => W[p]) = W := map_getElem_finRange W
        have hfilt : ((List.finRange W.length).filter (fun p => decide (W[p] = b))).map (fun p => W[p]) =
            W.filter (fun z => decide (z = b)) := by
          have h1 := List.filter_map (f := fun p : Fin W.length => W[p])
            (p := fun z => decide (z = b)) (l := List.finRange W.length)
          rw [hmap] at h1; exact h1.symm
        rw [← List.length_map (f := fun p : Fin W.length => W[p]), hfilt]
      have hbPos_nd : bPos.Nodup := nodup_filter _ (List.nodup_finRange _)
      cases side with
      | false =>
        -- Cb is in I; place U FIRST (r = 0) to get w_b outputs in J!
        let Db := bPos.map (fun p => cAdd (cAdd (cAdd cP0 U.content) (wordContent (W.take p.val))) (cUnit b))
        have hDb_nd : Db.Nodup := by
          apply nodup_map_on _ hbPos_nd
          intro p1 _ p2 _ heq
          have hd := congrArg cDeg heq
          simp [cDeg_add, cDeg_wordContent, cDeg_unit, List.length_take,
                Nat.min_eq_left (Nat.le_of_lt p1.isLt), Nat.min_eq_left (Nat.le_of_lt p2.isLt)] at hd
          exact Fin.ext (by omega)
        have hDb_spec : ∀ β ∈ Db, L.ActiveOutput b β ∧ inInterval true j (2 * N) (cDeg β) = true := by
          intro β hβ
          obtain ⟨p, hpW, rfl⟩ := List.mem_map.mp hβ
          have hpb : W[p.val]'p.isLt = b := of_decide_eq_true (List.mem_filter.mp hpW).2
          have hnz0 : actLetters L (L.br P0 (U.eval L)) (W ++ S0) ≠ L.zero := by
            have h := hslide 0 (Nat.zero_le _)
            rw [List.take_zero, List.drop_zero] at h
            exact h
          have hsplitW : W = W.take p.val ++ [b] ++ W.drop (p.val + 1) := by
            have h1 : W.take p.val ++ [b] = W.take (p.val + 1) := by
              rw [← hpb]; exact (List.take_succ_eq_append_getElem p.isLt).symm
            rw [h1, List.take_append_drop]
          have hev : actLetters L (L.br P0 (U.eval L)) (W ++ S0) =
              actLetters L (L.br (actLetters L (L.br P0 (U.eval L)) (W.take p.val)) (L.gen b))
                (W.drop (p.val + 1) ++ S0) := by
            have h1 := congrArg (fun l => actLetters L (L.br P0 (U.eval L)) (l ++ S0)) hsplitW
            rw [h1]
            simp [actLetters]
          rw [hev] at hnz0
          have hbr_nz := actLetters_prefix_ne_zero L hnz0
          have hct := actLetters_hasContent L (L.hasContent_br _ _ _ _ hP0 (U.eval_hasContent L)) (W.take p.val)
          refine ⟨L.activeOutput_of_br hct hbr_nz, ?_⟩
          have hdeg : cDeg (cAdd (cAdd (cAdd cP0 U.content) (wordContent (W.take p.val))) (cUnit b)) =
              (i - 1) + U.weight + p.val + 1 := by
            simp [cDeg_add, hcP0, Tree.cDeg_content, cDeg_wordContent, cDeg_unit,
                  List.length_take, Nat.min_eq_left (Nat.le_of_lt p.isLt)]
          simp only [inInterval, ↓reduceIte, decide_eq_true_eq]
          dsimp only [U, N] at hdeg ⊢
          omega
        let Tb := Cb.flatMap (fun α => Db.map (fun β => (b, α, β)))
        refine ⟨Tb, Cb.length, ?_, hCb_card, ?_, ?_⟩
        · apply nodup_flatMap_disjoint _ _ hCb_nd
          · intro α _
            apply nodup_map_on _ hDb_nd
            intro x _ y _ h; cases h; rfl
          · intro α1 _ α2 _ hne t ht1 ht2
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1
            obtain ⟨_, _, h2⟩ := List.mem_map.mp ht2
            cases h2; exact hne rfl
        · rw [length_flatMap_eq_sum]
          have hgen : ∀ (K : List (Content d)) (m : Nat),
              (K.map (fun _ => m)).sum = K.length * m := by
            intro K m; induction K with
            | nil => simp
            | cons _ _ ih =>
              rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
          have hlen_each : ∀ α : Content d, (Db.map (fun β => (b, α, β))).length = wordContent W b := by
            intro _; simp [Db, hbPos_len]
          simp only [hlen_each, hgen]
        · intro t ht
          obtain ⟨α, hα, ht'⟩ := List.mem_flatMap.mp ht
          obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp ht'
          have ⟨hAα, hIα⟩ := hCb_spec α hα
          have ⟨hAβ, hJβ⟩ := hDb_spec β hβ
          simp only [Bool.false_eq_true, ↓reduceIte] at hIα
          exact ⟨rfl, hAα, hAβ, by simp [inSq, N, hIα, hJβ]⟩
      | true =>
        -- Cb is in J; place U LAST (r = W.length) to get w_b outputs in I!
        let Db := bPos.map (fun p => cAdd (cAdd cP0 (wordContent (W.take p.val))) (cUnit b))
        have hDb_nd : Db.Nodup := by
          apply nodup_map_on _ hbPos_nd
          intro p1 _ p2 _ heq
          have hd := congrArg cDeg heq
          simp [cDeg_add, cDeg_wordContent, cDeg_unit, List.length_take,
                Nat.min_eq_left (Nat.le_of_lt p1.isLt), Nat.min_eq_left (Nat.le_of_lt p2.isLt)] at hd
          exact Fin.ext (by omega)
        have hDb_spec : ∀ α ∈ Db, L.ActiveOutput b α ∧ inInterval false i (2 * N) (cDeg α) = true := by
          intro α hα
          obtain ⟨p, hpW, rfl⟩ := List.mem_map.mp hα
          have hpb : W[p.val]'p.isLt = b := of_decide_eq_true (List.mem_filter.mp hpW).2
          have hnzLast := hslide W.length (Nat.le_refl _)
          simp only [List.take_length, List.drop_length, List.nil_append] at hnzLast
          have hbr_U : L.br (actLetters L P0 W) (U.eval L) ≠ L.zero :=
            actLetters_prefix_ne_zero L hnzLast
          have hW_nz : actLetters L P0 W ≠ L.zero := by
            intro h0; apply hbr_U; rw [h0, L.br_zero_left]
          have hsplitW : W = W.take p.val ++ [b] ++ W.drop (p.val + 1) := by
            have h1 : W.take p.val ++ [b] = W.take (p.val + 1) := by
              rw [← hpb]; exact (List.take_succ_eq_append_getElem p.isLt).symm
            rw [h1, List.take_append_drop]
          have hev : actLetters L P0 W =
              actLetters L (L.br (actLetters L P0 (W.take p.val)) (L.gen b)) (W.drop (p.val + 1)) := by
            have h1 := congrArg (fun l => actLetters L P0 l) hsplitW
            rw [h1]
            simp [actLetters]
          rw [hev] at hW_nz
          have hbr_nz := actLetters_prefix_ne_zero L hW_nz
          have hct := actLetters_hasContent L hP0 (W.take p.val)
          refine ⟨L.activeOutput_of_br hct hbr_nz, ?_⟩
          have hdeg : cDeg (cAdd (cAdd cP0 (wordContent (W.take p.val))) (cUnit b)) = i + p.val := by
            simp [cDeg_add, hcP0, cDeg_wordContent, cDeg_unit,
                  List.length_take, Nat.min_eq_left (Nat.le_of_lt p.isLt)]; omega
          simp only [inInterval, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          dsimp only [N]
          omega
        let Tb := Db.flatMap (fun α => Cb.map (fun β => (b, α, β)))
        refine ⟨Tb, Cb.length, ?_, hCb_card, ?_, ?_⟩
        · apply nodup_flatMap_disjoint _ _ hDb_nd
          · intro α _
            apply nodup_map_on _ hCb_nd
            intro x _ y _ h; cases h; rfl
          · intro α1 _ α2 _ hne t ht1 ht2
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1
            obtain ⟨_, _, h2⟩ := List.mem_map.mp ht2
            cases h2; exact hne rfl
        · rw [length_flatMap_eq_sum]
          have hgen : ∀ (K : List (Content d)) (m : Nat),
              (K.map (fun _ => m)).sum = K.length * m := by
            intro K m; induction K with
            | nil => simp
            | cons _ _ ih =>
              rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
          have hlen_each : ∀ α : Content d, (Cb.map (fun β => (b, α, β))).length = Cb.length := by
            intro _; simp
          simp only [hlen_each, hgen, Db, List.length_map, hbPos_len]
          exact Nat.mul_comm _ _
        · intro t ht
          obtain ⟨α, hα, ht'⟩ := List.mem_flatMap.mp ht
          obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp ht'
          have ⟨hAα, hIα⟩ := hDb_spec α hα
          have ⟨hAβ, hJβ⟩ := hCb_spec β hβ
          simp only [↓reduceIte] at hJβ
          exact ⟨rfl, hAα, hAβ, by simp [inSq, N, hIα, hJβ]⟩
    let TbFn (b : Fin d) : List (Fin d × Content d × Content d) :=
      if hb : b ∈ Buniq then Classical.choose (hex_b b hb) else []
    let cbFn (b : Fin d) : Nat :=
      if hb : b ∈ Buniq then Classical.choose (Classical.choose_spec (hex_b b hb)) else 0
    have hTb_spec : ∀ b (hb : b ∈ Buniq),
        (TbFn b).Nodup ∧ 4 * cbFn b ≥ N ∧ (TbFn b).length = cbFn b * wordContent W b ∧
        ∀ t ∈ TbFn b, t.1 = b ∧ L.ActiveOutput b t.2.1 ∧ L.ActiveOutput b t.2.2 ∧
          inSq false true ⟨i, j, 2 * N⟩ (cDeg t.2.1, cDeg t.2.2) = true := by
      intro b hb
      simp only [TbFn, cbFn, hb, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hex_b b hb))
    let T := Buniq.flatMap TbFn
    refine ⟨⟨0, by omega⟩, ⟨i, j, 2 * N⟩, T, rfl, fun _ => ⟨rfl, rfl⟩,
            fun h => by simp at h, fun h => by simp at h, ?_, ?_, ?_⟩
    · apply nodup_flatMap_disjoint _ _ hB_nd
      · intro b hb; exact (hTb_spec b hb).1
      · intro b1 hb1 b2 hb2 hne t ht1 ht2
        have h1 := ((hTb_spec b1 hb1).2.2.2 t ht1).1
        have h2 := ((hTb_spec b2 hb2).2.2.2 t ht2).1
        exact hne (h1.symm.trans h2)
    · apply square_density_from_N N T.length
      have hTlen : T.length = (List.zipWith (· * ·) (Buniq.map cbFn) (Buniq.map (wordContent W))).sum := by
        rw [length_flatMap_eq_sum]
        have hgen : ∀ (K : List (Fin d)), (∀ b ∈ K, (TbFn b).length = cbFn b * wordContent W b) →
            (K.map (fun b => (TbFn b).length)).sum =
            (List.zipWith (· * ·) (K.map cbFn) (K.map (wordContent W))).sum := by
          intro K hK
          induction K with
          | nil => simp
          | cons b bs' ih =>
            simp [List.zipWith_cons_cons, hK b (by simp), ih (fun x hx => hK x (by simp [hx]))]
        exact hgen Buniq (fun b hb => (hTb_spec b hb).2.2.1)
      rw [hTlen]
      apply case1_triple_bound (Buniq.map (wordContent W)) (Buniq.map cbFn) N
      · simp
      · rw [hsum_w]; exact hqm
      · intro c hc
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
        exact (hTb_spec b hb).2.1
    · intro t ht
      obtain ⟨b, hb, htb⟩ := List.mem_flatMap.mp ht
      have ⟨ht1, hA1, hA2, hsq⟩ := (hTb_spec b hb).2.2.2 t htb
      rw [ht1]
      exact ⟨hA1, hA2, hsq⟩
  · -- Case 2: for every h < N, 2 * q_h < N -> Type 1 (i, ell) or Type 2 (j, ell) square!
    have hU_nz : U.eval L ≠ L.zero := by
      have h0 := hslide 0 (Nat.zero_le _)
      have hbr := actLetters_prefix_ne_zero L h0
      intro h0'; apply hbr; rw [h0', L.br_zero_right]
    have hex_h : ∀ h, h < N →
        ∃ (side : Bool) (Ch : List (Content d)),
          Ch.Nodup ∧ 4 * Ch.length ≥ N ∧
          ∀ α ∈ Ch, L.ActiveOutput (bs[bs.length - 1 - h]'(by omega)) α ∧
            (if side then inInterval true j (2 * N) (cDeg α) = true
                     else inInterval false i (2 * N) (cDeg α) = true) := by
      intro h hh
      have hq : 2 * (W.filter (peeledSet bs h)).length < N := by
        by_cases hge : 2 * (W.filter (peeledSet bs h)).length ≥ N
        · exact absurd ⟨h, by omega, hge⟩ hcase1
        · omega
      exact peel_claim L i j hi hij cP0 P0 S0 hP0 hcP0 b0 bs W hsum hslide hkN h hh hq
    let sideH (h : Nat) : Bool :=
      if hh : h < N then Classical.choose (hex_h h hh) else false
    let ChFn (h : Nat) : List (Content d) :=
      if hh : h < N then Classical.choose (Classical.choose_spec (hex_h h hh)) else []
    have hCh_spec : ∀ h (hh : h < N),
        (ChFn h).Nodup ∧ 4 * (ChFn h).length ≥ N ∧
        ∀ α ∈ ChFn h, L.ActiveOutput (bs[bs.length - 1 - h]'(by omega)) α ∧
          (if sideH h then inInterval true j (2 * N) (cDeg α) = true
                      else inInterval false i (2 * N) (cDeg α) = true) := by
      intro h hh
      simp only [sideH, ChFn, hh, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hex_h h hh))
    let Vct (h : Nat) : Content d := (Tree.combFrom (Tree.leaf b0) (bs.take (bs.length - h))).content
    have hV_spec : ∀ h (hh : h < N),
        L.ActiveOutput (bs[bs.length - 1 - h]'(by omega)) (Vct h) ∧
        cDeg (Vct h) = bs.length + 1 - h ∧
        inInterval true ell (2 * N) (cDeg (Vct h)) = true := by
      intro h hh
      have ⟨hact, hdeg⟩ := comb_prefix_activeOutput L b0 bs hU_nz h (by omega)
      refine ⟨hact, hdeg, ?_⟩
      simp only [inInterval, ↓reduceIte, decide_eq_true_eq]
      dsimp only [N, ell, U, Vct] at hUw hdeg ⊢
      omega
    rcases case2_triple_bound N sideH (fun h => (ChFn h).length) (fun h hh => (hCh_spec h hh).2.1) with hJbig | hIbig
    · -- Type 2: J x K, anchor (j, ell), orientation (true, true)
      let hs := (List.range N).filter sideH
      let mkH (h : Nat) : List (Fin d × Content d × Content d) :=
        if hh : h < N then (ChFn h).map (fun α => (bs[bs.length - 1 - h]'(by omega), α, Vct h)) else []
      let T := hs.flatMap mkH
      refine ⟨⟨2, by omega⟩, ⟨j, ell, 2 * N⟩, T, rfl,
              fun h => by simp at h, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · apply nodup_flatMap_disjoint _ _ (nodup_filter _ List.nodup_range)
        · intro h hh
          have hlt := List.mem_range.mp (List.mem_filter.mp hh).1
          simp only [mkH, hlt, ↓reduceDIte]
          apply nodup_map_on _ (hCh_spec h hlt).1
          intro x _ y _ heq; cases heq; rfl
        · intro h1 hh1 h2 hh2 hne t ht1 ht2
          have hlt1 := List.mem_range.mp (List.mem_filter.mp hh1).1
          have hlt2 := List.mem_range.mp (List.mem_filter.mp hh2).1
          simp only [mkH, hlt1, ↓reduceDIte] at ht1
          simp only [mkH, hlt2, ↓reduceDIte] at ht2
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp ht2
          have hVeq : Vct h2 = Vct h1 := congrArg (fun u => u.2.2) heq
          have hd1 := (hV_spec h1 hlt1).2.1
          have hd2 := (hV_spec h2 hlt2).2.1
          have hcd := congrArg cDeg hVeq
          omega
      · apply square_density_from_N N T.length
        rw [length_flatMap_eq_sum]
        have hlen_eq : (hs.map (fun h => (mkH h).length)) = hs.map (fun h => (ChFn h).length) := by
          apply List.map_congr_left
          intro h hh
          have hlt := List.mem_range.mp (List.mem_filter.mp hh).1
          simp [mkH, hlt]
        rw [hlen_eq]; exact hJbig
      · intro t ht
        obtain ⟨h, hh, hth⟩ := List.mem_flatMap.mp ht
        have ⟨hmem, hside⟩ := List.mem_filter.mp hh
        have hlt := List.mem_range.mp hmem
        simp only [mkH, hlt, ↓reduceDIte] at hth
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hth
        have ⟨hAα, hJα⟩ := (hCh_spec h hlt).2.2 α hα
        simp only [hside, ↓reduceIte] at hJα
        have ⟨hAV, _, hKV⟩ := hV_spec h hlt
        exact ⟨hAα, hAV, by simp [sqDirX, sqDirY, inSq, hJα, hKV]⟩
    · -- Type 1: I x K, anchor (i, ell), orientation (false, true)
      let hs := (List.range N).filter (fun h => !sideH h)
      let mkH (h : Nat) : List (Fin d × Content d × Content d) :=
        if hh : h < N then (ChFn h).map (fun α => (bs[bs.length - 1 - h]'(by omega), α, Vct h)) else []
      let T := hs.flatMap mkH
      refine ⟨⟨1, by omega⟩, ⟨i, ell, 2 * N⟩, T, rfl,
              fun h => by simp at h, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h, ?_, ?_, ?_⟩
      · apply nodup_flatMap_disjoint _ _ (nodup_filter _ List.nodup_range)
        · intro h hh
          have hlt := List.mem_range.mp (List.mem_filter.mp hh).1
          simp only [mkH, hlt, ↓reduceDIte]
          apply nodup_map_on _ (hCh_spec h hlt).1
          intro x _ y _ heq; cases heq; rfl
        · intro h1 hh1 h2 hh2 hne t ht1 ht2
          have hlt1 := List.mem_range.mp (List.mem_filter.mp hh1).1
          have hlt2 := List.mem_range.mp (List.mem_filter.mp hh2).1
          simp only [mkH, hlt1, ↓reduceDIte] at ht1
          simp only [mkH, hlt2, ↓reduceDIte] at ht2
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp ht2
          have hVeq : Vct h2 = Vct h1 := congrArg (fun u => u.2.2) heq
          have hd1 := (hV_spec h1 hlt1).2.1
          have hd2 := (hV_spec h2 hlt2).2.1
          have hcd := congrArg cDeg hVeq
          omega
      · apply square_density_from_N N T.length
        rw [length_flatMap_eq_sum]
        have hlen_eq : (hs.map (fun h => (mkH h).length)) = hs.map (fun h => (ChFn h).length) := by
          apply List.map_congr_left
          intro h hh
          have hlt := List.mem_range.mp (List.mem_filter.mp hh).1
          simp [mkH, hlt]
        rw [hlen_eq]; exact hIbig
      · intro t ht
        obtain ⟨h, hh, hth⟩ := List.mem_flatMap.mp ht
        have ⟨hmem, hside⟩ := List.mem_filter.mp hh
        have hside' : sideH h = false := by cases hv : sideH h <;> simp [hv] at hside ⊢
        have hlt := List.mem_range.mp hmem
        simp only [mkH, hlt, ↓reduceDIte] at hth
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hth
        have ⟨hAα, hIα⟩ := (hCh_spec h hlt).2.2 α hα
        simp only [hside', Bool.false_eq_true, ↓reduceIte] at hIα
        have ⟨hAV, _, hKV⟩ := hV_spec h hlt
        exact ⟨hAα, hAV, by simp [sqDirX, sqDirY, inSq, hIα, hKV]⟩

/-! ### 7.4 Interval pair census, packing, and End-to-End Theorems -/

def allPairs (c : Nat) : List (Nat × Nat) :=
  (List.range (c - 1)).flatMap fun a =>
    (List.range (c - 1 - a)).map fun b => (a + 2, a + 2 + b)

theorem allPairs_bounds (c : Nat) : ∀ p ∈ allPairs c, 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c := by
  intro p hp
  obtain ⟨a, ha, hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp'
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  omega

theorem allPairs_nodup (c : Nat) : (allPairs c).Nodup := by
  apply nodup_flatMap_disjoint _ _ List.nodup_range
  · intro a _
    apply nodup_map_on _ List.nodup_range
    intro b1 _ b2 _ heq
    have := congrArg Prod.snd heq; omega
  · intro a1 _ a2 _ hne p hp1 hp2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
    have := congrArg Prod.fst heq; omega

theorem sum_range_sub : ∀ m, ((List.range m).map (fun a => m - a)).sum = m * (m + 1) / 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : (List.range (m + 1)).map (fun a => m + 1 - a) =
        (m + 1) :: (List.range m).map (fun a => m - a) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _; simp
    rw [hshift, List.sum_cons, ih]
    have heven : m * (m + 1) % 2 = 0 := by
      have : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases this with h0 | h1
      · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        have : m * (m + 1) = 2 * (k * (m + 1)) := by rw [hk, Nat.mul_assoc]
        omega
      · have h2 : (m + 1) % 2 = 0 := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
        have : m * (m + 1) = 2 * (m * k) := by rw [hk, Nat.mul_left_comm]
        omega
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
          show 2 * (m + 1) = (m + 1) + (m + 1) by omega]
      omega
    omega

theorem allPairs_length (c : Nat) : (allPairs c).length = c * (c - 1) / 2 := by
  rw [allPairs, length_flatMap_eq_sum]
  have hmap : ((List.range (c - 1)).map (fun a => ((List.range (c - 1 - a)).map (fun b => (a + 2, a + 2 + b))).length)) =
      (List.range (c - 1)).map (fun a => c - 1 - a) := by
    apply List.map_congr_left
    intro a _; simp
  rw [hmap, sum_range_sub (c - 1)]
  cases c with
  | zero => simp
  | succ c' => simp [Nat.mul_comm]

theorem short_pairs_le (c n : Nat) :
    ((allPairs c).filter (fun p => decide (p.2 - p.1 < 4 * n))).length ≤ 4 * n * c := by
  rw [allPairs, List.filter_flatMap, length_flatMap_eq_sum]
  have hgen : ∀ (L : List Nat),
      (L.map (fun a => (((List.range (c - 1 - a)).map (fun b => (a + 2, a + 2 + b))).filter
        (fun p => decide (p.2 - p.1 < 4 * n))).length)).sum ≤ 4 * n * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      have hterm : (((List.range (c - 1 - a)).map (fun b => (a + 2, a + 2 + b))).filter
          (fun p => decide (p.2 - p.1 < 4 * n))).length ≤ 4 * n := by
        rw [List.filter_map, List.length_map]
        have hsub : ∀ b ∈ (List.range (c - 1 - a)).filter (fun b => decide (a + 2 + b - (a + 2) < 4 * n)),
            b ∈ List.range (4 * n) := by
          intro b hb
          have hlt := of_decide_eq_true (List.mem_filter.mp hb).2
          exact List.mem_range.mpr (by omega)
        have hcard := nodup_le_of_subset _ (List.range (4 * n))
          (nodup_filter _ List.nodup_range) hsub
        rw [List.length_range] at hcard; exact hcard
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  have htot := hgen (List.range (c - 1))
  rw [List.length_range] at htot
  have hle : 4 * n * (c - 1) ≤ 4 * n * c := Nat.mul_le_mul_left _ (by omega)
  omega

theorem evalWord_split {d : Nat} (L : GradedLieRing d) (pref wInt S0 : List (Fin d)) (hne : pref ≠ []) :
    evalWord L (pref ++ wInt ++ S0) = actLetters L (actLetters L (evalWord L pref) wInt) S0 := by
  cases pref with
  | nil => exact absurd rfl hne
  | cons a as =>
    simp [evalWord, actLetters_append]

/-- Core interval-count bound for any nonzero left-normed word
    of length c in a content-graded Lie ring with per-generator rank <= n. -/
theorem three_halves_interval_bound {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hnz : evalWord L word ≠ L.zero) :
    word.length * (word.length - 1) / 2 ≤ 4 * n * word.length + 384 * d * n * n := by
  classical
  let c := word.length
  -- Build global active triple list E_triples and its degree-plane projection E
  let Hb (b : Fin d) : List (Content d) := Classical.choose (hRank b)
  have hHb_len : ∀ b : Fin d, (Hb b).length ≤ n := fun b => (Classical.choose_spec (hRank b)).1
  have hHb_cov : ∀ (b : Fin d) (α : Content d), L.ActiveOutput b α → α ∈ Hb b :=
    fun b => (Classical.choose_spec (hRank b)).2
  let E_triples : List (Fin d × Content d × Content d) :=
    (List.finRange d).flatMap fun b =>
      (Hb b).flatMap fun α => (Hb b).map fun β => (b, α, β)
  let E : List (Nat × Nat) := E_triples.map (fun t => (cDeg t.2.1, cDeg t.2.2))
  have hE_len : E.length ≤ d * n * n := by
    rw [List.length_map, length_flatMap_eq_sum]
    have hgen : ∀ (K : List (Fin d)),
        (K.map (fun b => ((Hb b).flatMap fun α => (Hb b).map fun β => (b, α, β)).length)).sum ≤
        K.length * (n * n) := by
      intro K
      induction K with
      | nil => simp
      | cons b bs ih =>
        have hterm : ((Hb b).flatMap fun α => (Hb b).map fun β => (b, α, β)).length ≤ n * n := by
          rw [length_flatMap_eq_sum]
          have hinner : ∀ (M : List (Content d)),
              (M.map (fun α => ((Hb b).map fun β => (b, α, β)).length)).sum = M.length * (Hb b).length := by
            intro M; induction M with
            | nil => simp
            | cons _ _ ihM =>
              rw [List.map_cons, List.sum_cons, List.length_cons, List.length_map, ihM,
                  Nat.succ_mul, Nat.add_comm]
          rw [hinner (Hb b)]
          exact Nat.mul_le_mul (hHb_len b) (hHb_len b)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    have htot := hgen (List.finRange d)
    rw [List.length_finRange, ← Nat.mul_assoc] at htot
    exact htot
  have hE_count : ∀ (dirX dirY : Bool) (q : Sq) (T : List (Fin d × Content d × Content d)),
      T.Nodup →
      (∀ t ∈ T, L.ActiveOutput t.1 t.2.1 ∧ L.ActiveOutput t.1 t.2.2 ∧
        inSq dirX dirY q (cDeg t.2.1, cDeg t.2.2) = true) →
      T.length ≤ (E.filter (inSq dirX dirY q)).length := by
    intro dirX dirY q T hTnd hTspec
    have hsub : ∀ t ∈ T, t ∈ E_triples.filter (fun u => inSq dirX dirY q (cDeg u.2.1, cDeg u.2.2)) := by
      intro t ht
      have ⟨h1, h2, hsq⟩ := hTspec t ht
      refine List.mem_filter.mpr ⟨?_, hsq⟩
      exact List.mem_flatMap.mpr ⟨t.1, List.mem_finRange t.1,
        List.mem_flatMap.mpr ⟨t.2.1, hHb_cov t.1 t.2.1 h1,
          List.mem_map.mpr ⟨t.2.2, hHb_cov t.1 t.2.2 h2, rfl⟩⟩⟩
    have hcard := nodup_le_of_subset T _ hTnd hsub
    have hfilt : E.filter (inSq dirX dirY q) =
        (E_triples.filter (fun u => inSq dirX dirY q (cDeg u.2.1, cDeg u.2.2))).map
          (fun u => (cDeg u.2.1, cDeg u.2.2)) := List.filter_map
    rw [hfilt, List.length_map]
    exact hcard
  -- Partition allPairs c into short (j - i < 4*n) and long (j - i >= 4*n)
  let shortPs := (allPairs c).filter (fun p => decide (p.2 - p.1 < 4 * n))
  let longPs := (allPairs c).filter (fun p => !decide (p.2 - p.1 < 4 * n))
  have hsplit_all : shortPs.length + longPs.length = c * (c - 1) / 2 := by
    have := filter_len_add_not (allPairs c) (fun p => decide (p.2 - p.1 < 4 * n))
    rw [allPairs_length] at this; exact this
  -- Every long pair p = (i, j) produces a dense square of type 0, 1, or 2
  have hex_long : ∀ p, p ∈ longPs →
      ∃ (typ : Fin 3) (q : Sq),
        1 ≤ q.side ∧
        (typ.val = 0 → q.ax = p.1 ∧ q.ay = p.2) ∧
        (typ.val = 1 → q.ax = p.1 ∧ q.ay = p.2 - p.1 + 1) ∧
        (typ.val = 2 → q.ax = p.2 ∧ q.ay = p.2 - p.1 + 1) ∧
        32 * (E.filter (inSq (sqDirX typ) (sqDirY typ) q)).length ≥ q.side * q.side := by
    intro p hp
    have ⟨hp_all, hp_long⟩ := List.mem_filter.mp hp
    have ⟨hi, hij, hjc⟩ := allPairs_bounds c p hp_all
    have hge4n : 4 * n ≤ p.2 - p.1 := by
      by_cases hlt : p.2 - p.1 < 4 * n
      · simp [hlt] at hp_long
      · omega
    let pref := word.take (p.1 - 1)
    let wInt := (word.drop (p.1 - 1)).take (p.2 - p.1 + 1)
    let S0 := word.drop p.2
    have hpref_len : pref.length = p.1 - 1 := by simp [pref, List.length_take]; omega
    have hpref_ne : pref ≠ [] := by intro h0; rw [h0] at hpref_len; simp at hpref_len; omega
    have hwInt_len : wInt.length = p.2 - p.1 + 1 := by
      simp [wInt, List.length_take, List.length_drop]; omega
    have hwInt_ne : wInt ≠ [] := by intro h0; rw [h0] at hwInt_len; simp at hwInt_len
    have hword_eq : pref ++ wInt ++ S0 = word := by
      dsimp only [pref, wInt, S0]
      rw [List.append_assoc]
      have hdrop : (word.drop (p.1 - 1)).drop (p.2 - p.1 + 1) = word.drop p.2 := by
        rw [List.drop_drop]
        congr 1; omega
      rw [← hdrop, List.take_append_drop, List.take_append_drop]
    have hnz_split : actLetters L (actLetters L (evalWord L pref) wInt) S0 ≠ L.zero := by
      rw [← evalWord_split L pref wInt S0 hpref_ne, hword_eq]
      exact hnz
    obtain ⟨b0, bs, W, hWM, hslide0⟩ :=
      exists_sliding_comb L (evalWord L pref) wInt S0 hwInt_ne hnz_split
    have hslide : ∀ r ≤ W.length,
        actLetters L (L.br (actLetters L (evalWord L pref) (W.take r))
          ((Tree.combFrom (Tree.leaf b0) bs).eval L)) (W.drop r ++ S0) ≠ L.zero := by
      intro r hr
      have h := hslide0 r hr
      rw [actFactors_cons, actFactors_leaves, ← actLetters_append] at h
      exact h
    have hP0 : L.hasContent (wordContent pref) (evalWord L pref) := evalWord_hasContent L pref
    have hcP0 : cDeg (wordContent pref) = p.1 - 1 := by rw [cDeg_wordContent, hpref_len]
    have hN2n : W.length + 1 ≤ 2 * n :=
      sliding_N_le_two_n L n hRank (wordContent pref) (evalWord L pref) S0 hP0 b0 bs W hslide
    have hsum : W.length + (Tree.combFrom (Tree.leaf b0) bs).weight = p.2 - p.1 + 1 := by
      have hd := congrArg cDeg hWM
      rw [cDeg_add, cDeg_wordContent, Tree.cDeg_content, cDeg_wordContent, hwInt_len] at hd
      exact hd
    have hkN : W.length + 1 < (Tree.combFrom (Tree.leaf b0) bs).weight := by omega
    obtain ⟨typ, q, T, hqside, h0, h1, h2, hTnd, hTdens, hTspec⟩ :=
      interval_classify L p.1 p.2 hi hij (wordContent pref) (evalWord L pref) S0 hP0 hcP0
        b0 bs W hsum hslide hkN
    have hTE := hE_count (sqDirX typ) (sqDirY typ) q T hTnd hTspec
    refine ⟨typ, q, by omega, h0, h1, h2, by omega⟩
  let typFn (p : Nat × Nat) : Fin 3 :=
    if hp : p ∈ longPs then Classical.choose (hex_long p hp) else ⟨0, by omega⟩
  let sqFn (p : Nat × Nat) : Sq :=
    if hp : p ∈ longPs then Classical.choose (Classical.choose_spec (hex_long p hp)) else ⟨0, 0, 1⟩
  have hsq_spec : ∀ p (hp : p ∈ longPs),
      1 ≤ (sqFn p).side ∧
      ((typFn p).val = 0 → (sqFn p).ax = p.1 ∧ (sqFn p).ay = p.2) ∧
      ((typFn p).val = 1 → (sqFn p).ax = p.1 ∧ (sqFn p).ay = p.2 - p.1 + 1) ∧
      ((typFn p).val = 2 → (sqFn p).ax = p.2 ∧ (sqFn p).ay = p.2 - p.1 + 1) ∧
      32 * (E.filter (inSq (sqDirX (typFn p)) (sqDirY (typFn p)) (sqFn p))).length ≥
        (sqFn p).side * (sqFn p).side := by
    intro p hp
    simp only [typFn, sqFn, hp, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hex_long p hp))
  -- Pack each of the 3 types separately!
  have hpack_typ : ∀ (t : Fin 3),
      (longPs.filter (fun p => decide (typFn p = t))).length ≤ 128 * (d * n * n) := by
    intro t
    let ps := longPs.filter (fun p => decide (typFn p = t))
    let qs := ps.map sqFn
    have hps_nd : ps.Nodup := nodup_filter _ (nodup_filter _ (allPairs_nodup c))
    have hqs_nd : (qs.map (fun q => (q.ax, q.ay))).Nodup := by
      rw [List.map_map]
      apply nodup_map_on _ hps_nd
      intro p1 hp1 p2 hp2 heq
      have ⟨h1L, h1t⟩ := List.mem_filter.mp hp1
      have ⟨h2L, h2t⟩ := List.mem_filter.mp hp2
      have h1teq : typFn p1 = t := of_decide_eq_true h1t
      have h2teq : typFn p2 = t := of_decide_eq_true h2t
      have ⟨_, h10, h11, h12, _⟩ := hsq_spec p1 h1L
      have ⟨_, h20, h21, h22, _⟩ := hsq_spec p2 h2L
      have ⟨_, h1le, _⟩ := allPairs_bounds c p1 (List.mem_filter.mp h1L).1
      have ⟨_, h2le, _⟩ := allPairs_bounds c p2 (List.mem_filter.mp h2L).1
      have hax : (sqFn p1).ax = (sqFn p2).ax := congrArg Prod.fst heq
      have hay : (sqFn p1).ay = (sqFn p2).ay := congrArg Prod.snd heq
      rcases t with ⟨tv, htv⟩
      have hv1 : (typFn p1).val = tv := congrArg Fin.val h1teq
      have hv2 : (typFn p2).val = tv := congrArg Fin.val h2teq
      by_cases ht0 : tv = 0
      · have ⟨a1, b1⟩ := h10 (by omega)
        have ⟨a2, b2⟩ := h20 (by omega)
        exact Prod.ext (by omega) (by omega)
      · by_cases ht1 : tv = 1
        · have ⟨a1, b1⟩ := h11 (by omega)
          have ⟨a2, b2⟩ := h21 (by omega)
          exact Prod.ext (by omega) (by omega)
        · have ⟨a1, b1⟩ := h12 (by omega)
          have ⟨a2, b2⟩ := h22 (by omega)
          exact Prod.ext (by omega) (by omega)
    have hqs_pos : ∀ q ∈ qs, 1 ≤ q.side := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact (hsq_spec p (List.mem_filter.mp hp).1).1
    have hqs_dens : ∀ q ∈ qs,
        32 * (E.filter (inSq (sqDirX t) (sqDirY t) q)).length ≥ q.side * q.side := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have ⟨hL, ht⟩ := List.mem_filter.mp hp
      have hteq : typFn p = t := of_decide_eq_true ht
      have hd := (hsq_spec p hL).2.2.2.2
      rw [hteq] at hd
      exact hd
    have hpack := greedy_square_packing (sqDirX t) (sqDirY t) qs E hqs_nd hqs_pos hqs_dens
    simp only [qs, List.length_map] at hpack
    have h128 : 128 * E.length ≤ 128 * (d * n * n) := Nat.mul_le_mul_left 128 hE_len
    dsimp only [ps] at hpack
    omega
  -- Sum the 3 type counts = longPs.length
  have hlong_sum :
      (longPs.filter (fun p => decide (typFn p = (0 : Fin 3)))).length +
      (longPs.filter (fun p => decide (typFn p = (1 : Fin 3)))).length +
      (longPs.filter (fun p => decide (typFn p = (2 : Fin 3)))).length = longPs.length := by
    have hgen : ∀ (L' : List (Nat × Nat)),
        (L'.filter (fun p => decide (typFn p = (0 : Fin 3)))).length +
        (L'.filter (fun p => decide (typFn p = (1 : Fin 3)))).length +
        (L'.filter (fun p => decide (typFn p = (2 : Fin 3)))).length = L'.length := by
      intro L'; induction L' with
      | nil => simp
      | cons x xs ih =>
        rcases h : typFn x with ⟨v, hv⟩
        have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · have h0 : typFn x = (0 : Fin 3) := Fin.ext (by simp [h])
          have h1 : typFn x ≠ (1 : Fin 3) := fun e => by have := congrArg Fin.val e; simp [h] at this
          have h2 : typFn x ≠ (2 : Fin 3) := fun e => by have := congrArg Fin.val e; simp [h] at this
          rw [List.filter_cons, List.filter_cons, List.filter_cons,
              decide_eq_true h0, decide_eq_false h1, decide_eq_false h2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have h0 : typFn x ≠ (0 : Fin 3) := fun e => by have := congrArg Fin.val e; simp [h] at this
          have h1 : typFn x = (1 : Fin 3) := Fin.ext (by simp [h])
          have h2 : typFn x ≠ (2 : Fin 3) := fun e => by have := congrArg Fin.val e; simp [h] at this
          rw [List.filter_cons, List.filter_cons, List.filter_cons,
              decide_eq_false h0, decide_eq_true h1, decide_eq_false h2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have h0 : typFn x ≠ (0 : Fin 3) := fun e => by have := congrArg Fin.val e; simp [h] at this
          have h1 : typFn x ≠ (1 : Fin 3) := fun e => by have := congrArg Fin.val e; simp [h] at this
          have h2 : typFn x = (2 : Fin 3) := Fin.ext (by simp [h])
          rw [List.filter_cons, List.filter_cons, List.filter_cons,
              decide_eq_false h0, decide_eq_false h1, decide_eq_true h2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
    exact hgen longPs
  have hb0 := hpack_typ (0 : Fin 3)
  have hb1 := hpack_typ (1 : Fin 3)
  have hb2 := hpack_typ (2 : Fin 3)
  have hsh := short_pairs_le c n
  have h384 : 128 * (d * n * n) + 128 * (d * n * n) + 128 * (d * n * n) = 384 * d * n * n := by
    have hmul : 384 * d * n * n = 384 * (d * n * n) := by simp only [Nat.mul_assoc]
    omega
  dsimp only [c, shortPs] at hsplit_all hsh
  omega

/-- End-to-end pure-kernel Lean 4 3/2-power Lie class bound:
    In any content-graded Lie ring L : GradedLieRing d whose active output content sets
    satisfy |H_b| <= n (hRank, n >= 1), any nonzero left-normed word using all d generators
    has length c satisfying
      c^2 <= 1024 * n^3   (i.e. c <= 32 * n^(3/2)). -/
theorem three_halves_lie {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hn : 1 ≤ n)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    word.length * word.length ≤ 1024 * n * n * n := by
  apply three_halves_bound n d word.length hn
  intro hlong
  have ⟨hd3, hdn⟩ := content_gives_d_lt_n L n hn hRank word hall hnz hlong
  have hint := three_halves_interval_bound L n hRank word hnz
  exact ⟨by omega, hdn, hint⟩

/-- Companion large-class theorem (c >= 36*n):
    c^2 <= 1024 * d * n^2   (i.e. c <= 32 * sqrt(d) * n). -/
theorem three_halves_lie_large {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hn : 1 ≤ n)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hnz : evalWord L word ≠ L.zero)
    (hlarge : 36 * n ≤ word.length) :
    word.length * word.length ≤ 1024 * d * n * n := by
  have hint := three_halves_interval_bound L n hRank word hnz
  have hquad := quadratic_from_intervals n d word.length hn hint
  exact three_halves_large n d word.length hquad hlarge


end Kourovka1531AUniformLinearBoundForClass.ThreeHalvesLie
