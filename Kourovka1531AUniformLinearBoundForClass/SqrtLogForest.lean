/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogDefs

/-!
# Hit lemmas and the forest bound

Core-only (no Mathlib).

* `hit_terminal`, `hit_path`, `hit_initial`: Jacobi expansions turning a
  surviving bracket into an active output degree of the generator `c`.
* `forest_bound`: let `D0 ≥ 1`, let every selected letter lie in the stabilizer
  `InC F γ`, and let no selected chain of length `≥ D0` survive in a pair
  `pairAt F γ`. Then a comb `combFrom (leaf b0) bs` of slot content `γ` with
  nonzero value under the slot functional `F` has
  `|bs| ≤ 2 D0 · (#unselected marks of γ)`.

Proof of `forest_bound`: the comb is rewritten as a right-nested product of
letters (`forest_comb_nz`). Letters are processed outermost first, keeping a
list of root trees, each satisfying `forest_Rec` (a selected chain of length
`< D0` with the potential `weight + 2 D0 ≤ 2 D0 lv + 1 + chain`). An unselected
letter becomes a root. A selected letter becomes a pending tree that moves
outward through the roots (`forest_pending`): by Jacobi it either passes a
root or absorbs it (a hit). It stops as a new root once it leaves the
tree-level stabilizer `InC`; it cannot reach `F` while inside `InC`. The
pending potential classes are kept by `forest_Pend`.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## Hit lemmas -/

theorem forest_hit_cv {d : Nat} (L : GradedLieRing d) {α : Content d} {q : L.A}
    (hq : L.hasContent α q) (V : Tree d) (c : Fin d)
    (h : L.br q (L.br (L.gen c) (V.eval L)) ≠ L.zero) :
    L.ActiveDeg c (cDeg α + 1) ∨ L.ActiveDeg c (cDeg α + V.weight + 1) := by
  rw [L.jacobi] at h
  rcases L.add_ne_zero_elim h with h1 | h2
  · left
    have h4 : L.br q (L.gen c) ≠ L.zero := by
      intro h0; apply h1; rw [h0, L.br_zero_left]
    exact L.activeDeg_of_br hq h4
  · right
    have h3 := L.neg_ne_zero h2
    have hc := L.activeDeg_of_br (L.hasContent_br _ _ _ _ hq (Tree.eval_hasContent L V)) h3
    rw [cDeg_add, Tree.cDeg_content] at hc
    exact hc

theorem hit_terminal {d : Nat} (L : GradedLieRing d) {α : Content d} {q : L.A}
    (hq : L.hasContent α q) (Z : Tree d) (c : Fin d)
    (h : L.br q ((Tree.node Z (Tree.leaf c)).eval L) ≠ L.zero) :
    L.ActiveDeg c (cDeg α + 1) ∨ L.ActiveDeg c (cDeg α + Z.weight + 1) := by
  change L.br q (L.br (Z.eval L) (L.gen c)) ≠ L.zero at h
  rw [L.jacobi] at h
  rcases L.add_ne_zero_elim h with h1 | h2
  · right
    have hc := L.activeDeg_of_br (L.hasContent_br _ _ _ _ hq (Tree.eval_hasContent L Z)) h1
    rw [cDeg_add, Tree.cDeg_content] at hc
    exact hc
  · left
    have h3 := L.neg_ne_zero h2
    have h4 : L.br q (L.gen c) ≠ L.zero := by
      intro h0; apply h3; rw [h0, L.br_zero_left]
    exact L.activeDeg_of_br hq h4

theorem hit_path {d : Nat} (L : GradedLieRing d) {α : Content d} {q : L.A}
    (hq : L.hasContent α q) (U V : Tree d) (c : Fin d)
    (h : L.br q ((Tree.node U (Tree.node (Tree.leaf c) V)).eval L) ≠ L.zero) :
    L.ActiveDeg c (cDeg α + 1) ∨ L.ActiveDeg c (cDeg α + V.weight + 1) ∨
      L.ActiveDeg c (cDeg α + U.weight + 1) ∨ L.ActiveDeg c (cDeg α + U.weight + V.weight + 1) := by
  change L.br q (L.br (U.eval L) (L.br (L.gen c) (V.eval L))) ≠ L.zero at h
  rw [L.jacobi] at h
  rcases L.add_ne_zero_elim h with h1 | h2
  · have hqU := L.hasContent_br _ _ _ _ hq (Tree.eval_hasContent L U)
    rcases forest_hit_cv L hqU V c h1 with h5 | h5
    · rw [cDeg_add, Tree.cDeg_content] at h5
      exact Or.inr (Or.inr (Or.inl h5))
    · rw [cDeg_add, Tree.cDeg_content] at h5
      exact Or.inr (Or.inr (Or.inr h5))
  · have h3 := L.neg_ne_zero h2
    have h4 : L.br q (L.br (L.gen c) (V.eval L)) ≠ L.zero := by
      intro h0; apply h3; rw [h0, L.br_zero_left]
    rcases forest_hit_cv L hq V c h4 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (Or.inl h5)

theorem hit_initial {d : Nat} (L : GradedLieRing d) (F : LinearCtx L) (U V : Tree d) (c : Fin d)
    (h : F.fn ((Tree.node U (Tree.node (Tree.leaf c) V)).eval L) ≠ L.zero) :
    L.ActiveDeg c (V.weight + 1) := by
  change F.fn (L.br (U.eval L) (L.br (L.gen c) (V.eval L))) ≠ L.zero at h
  have h1 := F.ne_zero_arg h
  have h2 : L.br (L.gen c) (V.eval L) ≠ L.zero := by
    intro h0; apply h1; rw [h0, L.br_zero_right]
  have h3 : L.br (V.eval L) (L.gen c) ≠ L.zero := by
    intro h0; apply h2; rw [L.br_antisym, h0, L.neg_zero]
  have hc := L.activeDeg_of_br (Tree.eval_hasContent L V) h3
  rw [Tree.cDeg_content] at hc
  exact hc

/-! ## Algebra and list helpers -/

theorem forest_neg_ne {d : Nat} (L : GradedLieRing d) {x : L.A} (h : x ≠ L.zero) :
    L.neg x ≠ L.zero := by
  intro hn; apply h
  have e := L.add_neg x
  rw [hn, L.add_zero] at e
  exact e

/-- `G(r,(t,w)) ≠ 0` gives the hit `G((t,r),w) ≠ 0` or the pass `G(t,(r,w)) ≠ 0`. -/
theorem forest_jac_step {d : Nat} {L : GradedLieRing d} (G : LinearCtx L) (r t w : L.A)
    (h : G.fn (L.br r (L.br t w)) ≠ L.zero) :
    G.fn (L.br (L.br t r) w) ≠ L.zero ∨ G.fn (L.br t (L.br r w)) ≠ L.zero := by
  rw [L.jacobi, G.hadd] at h
  rcases L.add_ne_zero_elim h with h1 | h2
  · left
    rw [L.br_antisym t r, L.br_neg_left, G.hneg]
    exact forest_neg_ne L h1
  · right
    rw [L.br_antisym t (L.br r w)]
    exact h2

theorem forest_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; omega

theorem forest_wsum_reverse {d : Nat} (l : List (Tree d)) :
    (l.reverse.map Tree.weight).sum = (l.map Tree.weight).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.map_append, forest_sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem forest_unsel_add {d : Nat} (sel : Fin d → Bool) (α β : Content d) :
    unselCount sel (cAdd α β) = unselCount sel α + unselCount sel β := by
  have h : (fun i => if sel i = true then 0 else cAdd α β i) =
      cAdd (fun i => if sel i = true then 0 else α i)
        (fun i => if sel i = true then 0 else β i) := by
    funext i
    by_cases hi : sel i = true
    · simp [cAdd, hi]
    · simp [cAdd, hi]
  exact (congrArg cDeg h).trans (cDeg_add _ _)

theorem forest_unsel_unit {d : Nat} (sel : Fin d → Bool) (c : Fin d) (hc : sel c = false) :
    unselCount sel (cUnit c) = 1 := by
  have h : (fun i => if sel i = true then 0 else cUnit c i) = cUnit c := by
    funext i
    by_cases hi : i = c
    · subst hi; simp [hc]
    · simp [cUnit, hi]
  exact (congrArg cDeg h).trans (cDeg_unit c)

/-! ## Right-nested trees -/

theorem forest_tr_append {d : Nat} (as bs : List (Tree d)) (y : Tree d) :
    treeRight (as ++ bs) y = treeRight as (treeRight bs y) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    show Tree.node a (treeRight (as ++ bs) y) = Tree.node a (treeRight as (treeRight bs y))
    rw [ih]

theorem forest_tr_content_congr {d : Nat} (P : List (Tree d)) (y y' : Tree d)
    (h : y.content = y'.content) : (treeRight P y).content = (treeRight P y').content := by
  induction P with
  | nil => exact h
  | cons C Cs ih =>
    show cAdd C.content (treeRight Cs y).content = cAdd C.content (treeRight Cs y').content
    rw [ih]

/-- The functional of the slot under the prefix `Cs`: `y ↦ E([C₁,[C₂,…,[C_m,y]]])`. -/
def forest_rctx {d : Nat} {L : GradedLieRing d} : LinearCtx L → List (Tree d) → LinearCtx L
  | E, [] => E
  | E, C :: Cs => forest_rctx (E.compBrRight (C.eval L)) Cs

theorem forest_rctx_fn {d : Nat} {L : GradedLieRing d} (E : LinearCtx L) (Cs : List (Tree d))
    (y : Tree d) : (forest_rctx E Cs).fn (y.eval L) = E.fn ((treeRight Cs y).eval L) := by
  induction Cs generalizing E with
  | nil => rfl
  | cons C Cs ih =>
    show (forest_rctx (E.compBrRight (C.eval L)) Cs).fn (y.eval L) =
      E.fn (L.br (C.eval L) ((treeRight Cs y).eval L))
    rw [ih]
    rfl

/-- Step 0: a nonzero comb stays nonzero as a right-nested product of its letters. -/
theorem forest_comb_nz {d : Nat} {L : GradedLieRing d} (E : LinearCtx L) (bs : List (Fin d)) :
    ∀ acc : Tree d, E.fn ((Tree.combFrom acc bs).eval L) ≠ L.zero →
      E.fn ((treeRight (bs.reverse.map Tree.leaf) acc).eval L) ≠ L.zero := by
  induction bs with
  | nil => intro acc h; exact h
  | cons b bs ih =>
    intro acc h
    have h1 := ih (Tree.node acc (Tree.leaf b)) h
    have h2 : (forest_rctx E (bs.reverse.map Tree.leaf)).fn
        ((Tree.node acc (Tree.leaf b)).eval L) ≠ L.zero := by
      rw [forest_rctx_fn]; exact h1
    have h3 : (forest_rctx E (bs.reverse.map Tree.leaf)).fn
        ((Tree.node (Tree.leaf b) acc).eval L) ≠ L.zero := by
      show (forest_rctx E (bs.reverse.map Tree.leaf)).fn (L.br (L.gen b) (acc.eval L)) ≠ L.zero
      rw [L.br_antisym, LinearCtx.hneg]
      exact forest_neg_ne L h2
    rw [forest_rctx_fn] at h3
    have e : treeRight ((b :: bs).reverse.map Tree.leaf) acc =
        treeRight (bs.reverse.map Tree.leaf) (Tree.node (Tree.leaf b) acc) := by
      rw [List.reverse_cons, List.map_append]; exact forest_tr_append _ _ _
    rw [e]; exact h3

theorem forest_comb_content {d : Nat} (bs : List (Fin d)) :
    ∀ acc : Tree d,
      (treeRight (bs.reverse.map Tree.leaf) acc).content = (Tree.combFrom acc bs).content := by
  induction bs with
  | nil => intro acc; rfl
  | cons b bs ih =>
    intro acc
    have e : treeRight ((b :: bs).reverse.map Tree.leaf) acc =
        treeRight (bs.reverse.map Tree.leaf) (Tree.node (Tree.leaf b) acc) := by
      rw [List.reverse_cons, List.map_append]; exact forest_tr_append _ _ _
    rw [e]
    show (treeRight (bs.reverse.map Tree.leaf) (Tree.node (Tree.leaf b) acc)).content =
      (Tree.combFrom (Tree.node acc (Tree.leaf b)) bs).content
    rw [← ih (Tree.node acc (Tree.leaf b))]
    apply forest_tr_content_congr
    exact cAdd_comm (Tree.leaf b).content acc.content

/-! ## Root and pending invariants -/

/-- A root: a selected chain `[x₁,[x₂,…,[x_m,y]]]` with `m < D0` and potential
`weight + 2 D0 ≤ 2 D0 lv + 1 + m`. -/
def forest_Rec {d : Nat} (sel : Fin d → Bool) (D0 : Nat) (t : Tree d) : Prop :=
  ∃ (xs : List (Fin d)) (y : Tree d), (∀ c ∈ xs, sel c = true) ∧
    t = treeRight (xs.map Tree.leaf) y ∧
    t.weight + 2 * D0 ≤ 2 * D0 * unselCount sel t.content + 1 + xs.length ∧ xs.length < D0

/-- Pending classes: S (a selected letter), C1 (a selected chain of length `≤ D0`),
C2 (`weight + 2 D0 ≤ 1 + 2 D0 lv`). -/
def forest_Pend {d : Nat} (sel : Fin d → Bool) (D0 : Nat) (t : Tree d) : Prop :=
  (∃ c, sel c = true ∧ t = Tree.leaf c) ∨
  (∃ (xs : List (Fin d)) (y : Tree d), (∀ c ∈ xs, sel c = true) ∧
    t = treeRight (xs.map Tree.leaf) y ∧
    t.weight + 2 * D0 ≤ 2 * D0 * unselCount sel t.content + 1 + xs.length ∧ xs.length ≤ D0) ∨
  t.weight + 2 * D0 ≤ 1 + 2 * D0 * unselCount sel t.content

theorem forest_rec_good {d : Nat} {sel : Fin d → Bool} {D0 : Nat} {t : Tree d}
    (h : forest_Rec sel D0 t) : t.weight + D0 ≤ 2 * D0 * unselCount sel t.content := by
  obtain ⟨_, _, _, _, hw, hl⟩ := h
  omega

theorem forest_rec_leaf {d : Nat} (sel : Fin d → Bool) (D0 : Nat) (hD0 : 1 ≤ D0) (c : Fin d)
    (hc : sel c = false) : forest_Rec sel D0 (Tree.leaf c) := by
  refine ⟨[], Tree.leaf c, ?_, rfl, ?_, ?_⟩
  · intro _ h; simp at h
  · have hu : unselCount sel (Tree.leaf c).content = 1 := forest_unsel_unit sel c hc
    rw [hu]; simp only [Tree.weight, List.length_nil]; omega
  · simp only [List.length_nil]; omega

theorem forest_pend_leaf {d : Nat} (sel : Fin d → Bool) (D0 : Nat) (c : Fin d)
    (hc : sel c = true) : forest_Pend sel D0 (Tree.leaf c) := by
  left; exact ⟨c, hc, rfl⟩

/-- A hit absorbs a root into the pending tree: S → C1, C1 → C2, C2 → C2. -/
theorem forest_pend_hit {d : Nat} {sel : Fin d → Bool} {D0 : Nat} {t R : Tree d}
    (hP : forest_Pend sel D0 t) (hR : forest_Rec sel D0 R) :
    forest_Pend sel D0 (Tree.node t R) := by
  have hg := forest_rec_good hR
  have hu : unselCount sel (Tree.node t R).content =
      unselCount sel t.content + unselCount sel R.content :=
    forest_unsel_add sel t.content R.content
  have hwt : (Tree.node t R).weight = t.weight + R.weight := rfl
  rcases hP with ⟨c, hc, ht⟩ | ⟨xs, y, hxs, ht, hw, hl⟩ | hw
  · obtain ⟨xsR, yR, hxsR, hRt, hRw, hRl⟩ := hR
    have h1 : t.weight = 1 := by simp [ht, Tree.weight]
    right; left
    refine ⟨c :: xsR, yR, ?_, ?_, ?_, ?_⟩
    · intro c' h'
      rcases List.mem_cons.mp h' with h'' | h''
      · rw [h'']; exact hc
      · exact hxsR c' h''
    · subst ht; subst hRt; rfl
    · rw [hu, hwt, Nat.mul_add, List.length_cons]
      omega
    · rw [List.length_cons]; omega
  · right; right
    rw [hu, hwt, Nat.mul_add]; omega
  · right; right
    rw [hu, hwt, Nat.mul_add]; omega

/-- A pending tree that leaves the stabilizer is a root. -/
theorem forest_stop {d : Nat} {L : GradedLieRing d} (F : LinearCtx L) (γ : Content d)
    (sel : Fin d → Bool)
    (hsel : ∀ c, sel c = true → InC F γ (Tree.leaf c))
    (D0 : Nat) (hD0 : 1 ≤ D0)
    (hno : ∀ (x y : Tree d) (xs : List (Fin d)), (∀ c ∈ xs, sel c = true) → D0 ≤ xs.length →
      ¬ pairAt F γ x (treeRight (xs.map Tree.leaf) y))
    {t : Tree d} (hP : forest_Pend sel D0 t) (hC : ¬ InC F γ t) : forest_Rec sel D0 t := by
  rcases hP with ⟨c, hc, ht⟩ | ⟨xs, y, hxs, ht, hw, hl⟩ | hw
  · subst ht; exact absurd (hsel c hc) hC
  · by_cases hlen : D0 ≤ xs.length
    · exfalso; apply hC
      intro X hX
      apply Classical.byContradiction
      intro hne
      rw [ht] at hX hne
      exact hno X y xs hxs hlen (And.intro hX hne)
    · exact ⟨xs, y, hxs, ht, hw, by omega⟩
  · refine ⟨[], t, ?_, rfl, ?_, ?_⟩
    · intro _ h; simp at h
    · simp only [List.length_nil]; omega
    · simp only [List.length_nil]; omega

/-! ## The pending loop and the letter loop -/

/-- The pending tree `t` sits after the roots `Pr.reverse` and before the roots
`Suf`; it moves outward until it leaves the stabilizer. -/
theorem forest_pending {d : Nat} (L : GradedLieRing d) (F : LinearCtx L) (γ : Content d)
    (sel : Fin d → Bool)
    (hsel : ∀ c, sel c = true → InC F γ (Tree.leaf c))
    (D0 : Nat) (hD0 : 1 ≤ D0)
    (hno : ∀ (x y : Tree d) (xs : List (Fin d)), (∀ c ∈ xs, sel c = true) → D0 ≤ xs.length →
      ¬ pairAt F γ x (treeRight (xs.map Tree.leaf) y))
    (Wt : Tree d) (Pr : List (Tree d)) :
    ∀ (t : Tree d) (Suf : List (Tree d)), (∀ R ∈ Pr, forest_Rec sel D0 R) →
      (∀ R ∈ Suf, forest_Rec sel D0 R) → forest_Pend sel D0 t →
      (treeRight (Pr.reverse ++ t :: Suf) Wt).content = γ →
      F.fn ((treeRight (Pr.reverse ++ t :: Suf) Wt).eval L) ≠ L.zero →
      ∃ Rs : List (Tree d), (∀ R ∈ Rs, forest_Rec sel D0 R) ∧
        (Rs.map Tree.weight).sum =
          (Pr.map Tree.weight).sum + t.weight + (Suf.map Tree.weight).sum ∧
        (treeRight Rs Wt).content = γ ∧ F.fn ((treeRight Rs Wt).eval L) ≠ L.zero := by
  induction Pr with
  | nil =>
    intro t Suf _ hSuf hP hct hnz
    rcases Classical.em (InC F γ t) with hC | hC
    · exfalso
      have hct' : cAdd t.content (treeRight Suf Wt).content = γ := hct
      have hnz' : F.fn (L.br (t.eval L) ((treeRight Suf Wt).eval L)) ≠ L.zero := hnz
      apply hnz'
      have h0 := hC (treeRight Suf Wt) ((cAdd_comm _ _).trans hct')
      rw [L.br_antisym, F.hneg, h0, L.neg_zero]
    · refine ⟨t :: Suf, ?_, ?_, hct, hnz⟩
      · intro R hR
        rcases List.mem_cons.mp hR with h | h
        · rw [h]; exact forest_stop F γ sel hsel D0 hD0 hno hP hC
        · exact hSuf R h
      · simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]; omega
  | cons R Pr' ih =>
    intro t Suf hPr hSuf hP hct hnz
    rcases Classical.em (InC F γ t) with hC | hC
    · have hR : forest_Rec sel D0 R := hPr R (by simp)
      have hPr' : ∀ R' ∈ Pr', forest_Rec sel D0 R' := fun R' h' => hPr R' (by simp [h'])
      have hsplit : ∀ (u : Tree d) (S : List (Tree d)),
          treeRight ((R :: Pr').reverse ++ u :: S) Wt =
            treeRight Pr'.reverse (Tree.node R (treeRight (u :: S) Wt)) := by
        intro u S
        have e : (R :: Pr').reverse ++ u :: S = Pr'.reverse ++ (R :: u :: S) := by simp
        exact (congrArg (fun l => treeRight l Wt) e).trans
          (forest_tr_append Pr'.reverse (R :: u :: S) Wt)
      have hnz1 : (forest_rctx F Pr'.reverse).fn
          (L.br (R.eval L) (L.br (t.eval L) ((treeRight Suf Wt).eval L))) ≠ L.zero := by
        have e := hnz
        rw [hsplit t Suf, ← forest_rctx_fn F Pr'.reverse] at e
        exact e
      rcases forest_jac_step (forest_rctx F Pr'.reverse) _ _ _ hnz1 with h1 | h2
      · -- hit: the pending tree absorbs `R`
        have hc1 : (treeRight (Pr'.reverse ++ Tree.node t R :: Suf) Wt).content = γ := by
          rw [← hct, hsplit t Suf, forest_tr_append]
          apply forest_tr_content_congr
          show cAdd (cAdd t.content R.content) (treeRight Suf Wt).content =
            cAdd R.content (cAdd t.content (treeRight Suf Wt).content)
          funext i; simp only [cAdd]; omega
        have hn1 : F.fn ((treeRight (Pr'.reverse ++ Tree.node t R :: Suf) Wt).eval L) ≠
            L.zero := by
          rw [forest_tr_append, ← forest_rctx_fn F Pr'.reverse]
          exact h1
        obtain ⟨Rs, hRs1, hRs2, hRs3, hRs4⟩ :=
          ih (Tree.node t R) Suf hPr' hSuf (forest_pend_hit hP hR) hc1 hn1
        refine ⟨Rs, hRs1, ?_, hRs3, hRs4⟩
        simp only [hRs2, List.map_cons, List.sum_cons, Tree.weight]
        omega
      · -- pass: the pending tree moves past `R`
        have hSuf' : ∀ R' ∈ R :: Suf, forest_Rec sel D0 R' := by
          intro R' h
          rcases List.mem_cons.mp h with h | h
          · rw [h]; exact hR
          · exact hSuf R' h
        have hc2 : (treeRight (Pr'.reverse ++ t :: R :: Suf) Wt).content = γ := by
          rw [← hct, hsplit t Suf, forest_tr_append]
          apply forest_tr_content_congr
          show cAdd t.content (cAdd R.content (treeRight Suf Wt).content) =
            cAdd R.content (cAdd t.content (treeRight Suf Wt).content)
          funext i; simp only [cAdd]; omega
        have hn2 : F.fn ((treeRight (Pr'.reverse ++ t :: R :: Suf) Wt).eval L) ≠ L.zero := by
          rw [forest_tr_append, ← forest_rctx_fn F Pr'.reverse]
          exact h2
        obtain ⟨Rs, hRs1, hRs2, hRs3, hRs4⟩ := ih t (R :: Suf) hPr' hSuf' hP hc2 hn2
        refine ⟨Rs, hRs1, ?_, hRs3, hRs4⟩
        simp only [hRs2, List.map_cons, List.sum_cons]
        omega
    · refine ⟨(R :: Pr').reverse ++ t :: Suf, ?_, ?_, hct, hnz⟩
      · intro R' h
        rcases List.mem_append.mp h with h | h
        · exact hPr R' (List.mem_reverse.mp h)
        · rcases List.mem_cons.mp h with h | h
          · rw [h]; exact forest_stop F γ sel hsel D0 hD0 hno hP hC
          · exact hSuf R' h
      · rw [List.map_append, forest_sum_append, forest_wsum_reverse]
        simp only [List.map_cons, List.sum_cons]
        omega

theorem forest_final {d : Nat} (sel : Fin d → Bool) (D0 : Nat) (y : Tree d) :
    ∀ Roots : List (Tree d), (∀ R ∈ Roots, forest_Rec sel D0 R) →
      (Roots.map Tree.weight).sum ≤ 2 * D0 * unselCount sel (treeRight Roots y).content := by
  intro Roots
  induction Roots with
  | nil => intro _; simp
  | cons R Rs ih =>
    intro h
    have hR := forest_rec_good (h R (by simp))
    have hih := ih (fun R' h' => h R' (by simp [h']))
    have hu : unselCount sel (treeRight (R :: Rs) y).content =
        unselCount sel R.content + unselCount sel (treeRight Rs y).content :=
      forest_unsel_add sel R.content (treeRight Rs y).content
    rw [hu, Nat.mul_add]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The letter loop: roots `Roots` (outermost first), then the unprocessed letters `ls`. -/
theorem forest_process {d : Nat} (L : GradedLieRing d) (F : LinearCtx L) (γ : Content d)
    (sel : Fin d → Bool)
    (hsel : ∀ c, sel c = true → InC F γ (Tree.leaf c))
    (D0 : Nat) (hD0 : 1 ≤ D0)
    (hno : ∀ (x y : Tree d) (xs : List (Fin d)), (∀ c ∈ xs, sel c = true) → D0 ≤ xs.length →
      ¬ pairAt F γ x (treeRight (xs.map Tree.leaf) y))
    (b0 : Fin d) (ls : List (Fin d)) :
    ∀ Roots : List (Tree d), (∀ R ∈ Roots, forest_Rec sel D0 R) →
      (treeRight Roots (treeRight (ls.map Tree.leaf) (Tree.leaf b0))).content = γ →
      F.fn ((treeRight Roots (treeRight (ls.map Tree.leaf) (Tree.leaf b0))).eval L) ≠ L.zero →
      (Roots.map Tree.weight).sum + ls.length ≤ 2 * D0 * unselCount sel γ := by
  induction ls with
  | nil =>
    intro Roots hR hct _
    have h1 := forest_final sel D0 (Tree.leaf b0) Roots hR
    have hct' : (treeRight Roots (Tree.leaf b0)).content = γ := hct
    rw [hct'] at h1
    simp only [List.length_nil]
    omega
  | cons c rest ih =>
    intro Roots hR hct hnz
    cases hc : sel c with
    | false =>
      have hRoots : ∀ R ∈ Roots ++ [Tree.leaf c], forest_Rec sel D0 R := by
        intro R h
        rcases List.mem_append.mp h with h | h
        · exact hR R h
        · rw [List.mem_singleton.mp h]; exact forest_rec_leaf sel D0 hD0 c hc
      have htr : treeRight (Roots ++ [Tree.leaf c]) (treeRight (rest.map Tree.leaf) (Tree.leaf b0)) =
          treeRight Roots (treeRight ((c :: rest).map Tree.leaf) (Tree.leaf b0)) :=
        forest_tr_append Roots [Tree.leaf c] _
      have h := ih (Roots ++ [Tree.leaf c]) hRoots (by rw [htr]; exact hct)
        (by rw [htr]; exact hnz)
      rw [List.map_append, forest_sum_append] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tree.weight,
        List.length_cons] at h ⊢
      omega
    | true =>
      have htr : treeRight (Roots.reverse.reverse ++ [Tree.leaf c])
            (treeRight (rest.map Tree.leaf) (Tree.leaf b0)) =
          treeRight Roots (treeRight ((c :: rest).map Tree.leaf) (Tree.leaf b0)) := by
        rw [List.reverse_reverse]; exact forest_tr_append Roots [Tree.leaf c] _
      obtain ⟨Rs, hRs, hsum, hct2, hnz2⟩ :=
        forest_pending L F γ sel hsel D0 hD0 hno (treeRight (rest.map Tree.leaf) (Tree.leaf b0))
          Roots.reverse (Tree.leaf c) [] (fun R h => hR R (List.mem_reverse.mp h))
          (fun _ h => by simp at h) (forest_pend_leaf sel D0 c hc)
          (by rw [htr]; exact hct) (by rw [htr]; exact hnz)
      have h := ih Rs hRs hct2 hnz2
      rw [hsum, forest_wsum_reverse] at h
      simp only [List.map_nil, List.sum_nil, Tree.weight, List.length_cons] at h ⊢
      omega

/-! ## The forest bound -/

theorem forest_bound {d : Nat} (L : GradedLieRing d) (F : LinearCtx L) (γ : Content d)
    (sel : Fin d → Bool)
    (hsel : ∀ c, sel c = true → InC F γ (Tree.leaf c))
    (D0 : Nat) (hD0 : 1 ≤ D0)
    (hno : ∀ (x y : Tree d) (xs : List (Fin d)), (∀ c ∈ xs, sel c = true) → D0 ≤ xs.length →
      ¬ pairAt F γ x (treeRight (xs.map Tree.leaf) y))
    (b0 : Fin d) (bs : List (Fin d))
    (hct : (Tree.combFrom (Tree.leaf b0) bs).content = γ)
    (hnz : F.fn ((Tree.combFrom (Tree.leaf b0) bs).eval L) ≠ L.zero) :
    bs.length ≤ 2 * D0 * unselCount sel γ := by
  have hnz0 := forest_comb_nz F bs (Tree.leaf b0) hnz
  have hct0 : (treeRight (bs.reverse.map Tree.leaf) (Tree.leaf b0)).content = γ := by
    rw [forest_comb_content]; exact hct
  have h := forest_process L F γ sel hsel D0 hD0 hno b0 bs.reverse [] (fun _ h => by simp at h)
    hct0 hnz0
  simp only [List.map_nil, List.sum_nil, List.length_reverse] at h
  omega

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
