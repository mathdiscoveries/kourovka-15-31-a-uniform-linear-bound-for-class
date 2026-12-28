/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.Spec
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-!
Finite p-group to Z_{>=0}^d-graded alternating Lie ring bridge (class-bound and content grading):

  Given any prime p, integer n >= 1, finite p-group G with SmallGenerators p n S
  (Subgroup.closure S = ⊤ and ∀ x ∈ S, (Subgroup.centralizer {x}).index ≤ p ^ n),
  and nilpotency class c = Group.nilpotencyClass G ≥ 1:

    Step 1 (Lower central series mod p -> N-graded alternating Lie algebra W over ZMod p):
      γ k = (⊤ : Subgroup G).lowerCentralSeries k
      Q k = γ (k + 1) ⊔ closure { x ^ p | x ∈ γ k }
      W k = Additive (γ k ⧸ (Q k).subgroupOf (γ k))
      * Three Subgroups Lemma + Hall-Witt => [γ i, γ j] ≤ γ (i + j + 1) and
        Wtot = (m : Fin c) → W m.1 is a finite-dimensional alternating Lie algebra
        over ZMod p (valid in every characteristic including p = 2).
      * Cauchy's theorem + finiteness of γ (c - 1) => W (c - 1) ≠ 0.
      * Layer chain layer x i = C_G(x) ⊔ γ i + Dedekind modular law +
        Second Isomorphism Theorem => ∑_{i < c} finrank (range (adW x i)) ≤ n,
        hence finrank (ZMod p) (range (adTot x)) ≤ n for every x ∈ S.

    Step 2 (Minimal bracket-witness subset + lexicographic content filtration -> GradedLieRing d):
      Choose a minimal-length list gs from S supporting a nonzero degree-c bracket tree
      in W (c - 1) ≠ 0 (length d; gs need not generate G).
      Order Content d lexicographically within each ordinary degree and form the
      associated graded Lie ring L with pieces F_le α ⧸ F_lt α.
      * Taking the lex-least α* of degree c with F_le α* ≠ ⊥ yields a nonzero
        left-normed word of length c using all d generators.
      * Active outputs α ∈ H_b lift to vectors in range (adTot b) with distinct
        (degree, lex) leading terms, hence LinearIndependent over ZMod p, so
        |H_b| ≤ finrank (range (adTot b)) ≤ n.

  Combined with ThreeHalvesLie.lean, NearLinearLie.lean, or RecordsLie.lean, this
  upgrades the GradedLieRing d bounds directly to finite p-groups with SmallGenerators p n S.

0 sorry, 0 native_decide, 0 _private, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.PGroupBridge

open scoped commutatorElement

/-! ## 1. GradedLieRing definitions (using `SmallGenerators` from `Spec.lean`, matching `RecordsLie.lean`) -/

abbrev Content (d : ℕ) := Fin d → ℕ

def cZero (d : ℕ) : Content d := fun _ => 0

def cUnit {d : ℕ} (b : Fin d) : Content d :=
  fun i => if i = b then 1 else 0

def cAdd {d : ℕ} (α β : Content d) : Content d :=
  fun i => α i + β i

def cSub {d : ℕ} (α β : Content d) : Content d :=
  fun i => α i - β i

def cDeg {d : ℕ} (α : Content d) : ℕ :=
  ((List.finRange d).map α).sum

def wordContent {d : ℕ} : List (Fin d) → Content d
  | [] => cZero d
  | b :: bs => cAdd (cUnit b) (wordContent bs)

theorem cAdd_assoc {d : ℕ} (α β γ : Content d) :
    cAdd (cAdd α β) γ = cAdd α (cAdd β γ) := by
  funext i; simp [cAdd]; omega

theorem cAdd_comm {d : ℕ} (α β : Content d) :
    cAdd α β = cAdd β α := by
  funext i; simp [cAdd]; omega

theorem cAdd_zero_left {d : ℕ} (α : Content d) :
    cAdd (cZero d) α = α := by
  funext i; simp [cAdd, cZero]

theorem cAdd_zero_right {d : ℕ} (α : Content d) :
    cAdd α (cZero d) = α := by
  funext i; simp [cAdd, cZero]

theorem cDeg_zero (d : ℕ) : cDeg (cZero d) = 0 := by
  unfold cDeg cZero
  have h : ∀ (L : List (Fin d)), (L.map (fun _ => (0 : ℕ))).sum = 0 := by
    intro L; induction L with | nil => simp | cons _ _ ih => simp
  exact h (List.finRange d)

theorem cDeg_add {d : ℕ} (α β : Content d) :
    cDeg (cAdd α β) = cDeg α + cDeg β := by
  unfold cDeg cAdd
  have h : ∀ (L : List (Fin d)),
      (L.map (fun i => α i + β i)).sum = (L.map α).sum + (L.map β).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  exact h (List.finRange d)

theorem cDeg_unit {d : ℕ} (b : Fin d) : cDeg (cUnit b) = 1 := by
  unfold cDeg cUnit
  have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
  have hmem : b ∈ List.finRange d := List.mem_finRange b
  have hgen : ∀ (L : List (Fin d)), L.Nodup →
      (L.map (fun i => if i = b then (1 : ℕ) else 0)).sum =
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

theorem cDeg_wordContent {d : ℕ} (w : List (Fin d)) :
    cDeg (wordContent w) = w.length := by
  induction w with
  | nil => simp [wordContent, cDeg_zero]
  | cons b bs ih => simp [wordContent, cDeg_add, cDeg_unit, ih]; omega

theorem wordContent_append {d : ℕ} (w1 w2 : List (Fin d)) :
    wordContent (w1 ++ w2) = cAdd (wordContent w1) (wordContent w2) := by
  induction w1 with
  | nil => simp [wordContent, cAdd_zero_left]
  | cons b bs ih => simp [wordContent, ih, cAdd_assoc]

theorem wordContent_count {d : ℕ} (w : List (Fin d)) (b : Fin d) :
    wordContent w b = (w.filter (fun x => decide (x = b))).length := by
  induction w with
  | nil => simp [wordContent, cZero]
  | cons x xs ih =>
    by_cases h : x = b
    · subst h; simp [wordContent, cAdd, cUnit, ih]; omega
    · have hne : b ≠ x := fun e => h e.symm
      simp [wordContent, cAdd, cUnit, h, hne, ih]

theorem mem_iff_wordContent_pos {d : ℕ} (w : List (Fin d)) (b : Fin d) :
    b ∈ w ↔ 1 ≤ wordContent w b := by
  rw [wordContent_count]
  constructor
  · intro hb
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hb, by simp⟩)
  · intro hpos
    cases hf : w.filter (fun x => decide (x = b)) with
    | nil => rw [hf] at hpos; simp at hpos
    | cons y ys =>
      have hy : y ∈ w.filter (fun x => decide (x = b)) := by rw [hf]; simp
      have ⟨hyw, hyb⟩ := List.mem_filter.mp hy
      exact (of_decide_eq_true hyb) ▸ hyw

theorem coord_le_cDeg {d : ℕ} (α : Content d) (i : Fin d) : α i ≤ cDeg α := by
  unfold cDeg
  have hmem : α i ∈ (List.finRange d).map α := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  exact List.le_sum_of_mem hmem

/-- Alternating Lie ring with `d` distinguished elements `gen b` and, for each content
    `α`, an additive subgroup `hasContent α`. The bracket adds contents. The distinguished
    elements need not generate the ring, and no direct sum decomposition is required.
    The fields are the same as in ThreeHalvesLie.lean, NearLinearLie.lean, and RecordsLie.lean. -/
structure GradedLieRing (d : ℕ) where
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

def GradedLieRing.ActiveOutput {d : ℕ} (L : GradedLieRing d) (b : Fin d) (α : Content d) : Prop :=
  ∃ x : L.A, L.hasContent (cSub α (cUnit b)) x ∧ 1 ≤ α b ∧ L.br x (L.gen b) ≠ L.zero

def actLetters {d : ℕ} (L : GradedLieRing d) (P : L.A) (S : List (Fin d)) : L.A :=
  S.foldl (fun acc b => L.br acc (L.gen b)) P

def evalWord {d : ℕ} (L : GradedLieRing d) : List (Fin d) → L.A
  | [] => L.zero
  | a :: rest => actLetters L (L.gen a) rest

inductive Tree (d : ℕ) where
  | leaf : Fin d → Tree d
  | node : Tree d → Tree d → Tree d

def Tree.content {d : ℕ} : Tree d → Content d
  | leaf b => cUnit b
  | node t1 t2 => cAdd t1.content t2.content

def Tree.eval {d : ℕ} (L : GradedLieRing d) : Tree d → L.A
  | leaf b => L.gen b
  | node t1 t2 => L.br (t1.eval L) (t2.eval L)

theorem Tree.cDeg_content_pos {d : ℕ} (t : Tree d) : 1 ≤ cDeg t.content := by
  induction t with
  | leaf b => simp [Tree.content, cDeg_unit]
  | node t1 t2 ih1 ih2 => simp [Tree.content, cDeg_add]; omega

/-! ## 2. Left-norming a nonzero bracket tree in any GradedLieRing d -/

structure LinearCtx {d : ℕ} (L : GradedLieRing d) where
  fn : L.A → L.A
  hadd : ∀ x y, fn (L.add x y) = L.add (fn x) (fn y)
  hneg : ∀ x, fn (L.neg x) = L.neg (fn x)

theorem LinearCtx.map_zero {d : ℕ} {L : GradedLieRing d} (E : LinearCtx L) :
    E.fn L.zero = L.zero := by
  have h1 : E.fn (L.add L.zero L.zero) = L.add (E.fn L.zero) (E.fn L.zero) := E.hadd L.zero L.zero
  rw [L.zero_add] at h1
  have h2 := congrArg (fun u => L.add u (L.neg (E.fn L.zero))) h1
  rw [L.add_assoc, L.add_neg, L.add_comm _ L.zero, L.zero_add] at h2
  exact h2.symm

def LinearCtx.id {d : ℕ} (L : GradedLieRing d) : LinearCtx L where
  fn := fun x => x
  hadd := fun _ _ => rfl
  hneg := fun _ => rfl

theorem actLetters_append {d : ℕ} (L : GradedLieRing d) (P : L.A) (s1 s2 : List (Fin d)) :
    actLetters L P (s1 ++ s2) = actLetters L (actLetters L P s1) s2 := by
  simp [actLetters, List.foldl_append]

theorem actLetters_add {d : ℕ} (L : GradedLieRing d) (x y : L.A) (s : List (Fin d)) :
    actLetters L (L.add x y) s = L.add (actLetters L x s) (actLetters L y s) := by
  induction s generalizing x y with
  | nil => rfl
  | cons b bs ih => simp [actLetters, L.br_add_left]; exact ih _ _

theorem actLetters_neg {d : ℕ} (L : GradedLieRing d) (x : L.A) (s : List (Fin d)) :
    actLetters L (L.neg x) s = L.neg (actLetters L x s) := by
  induction s generalizing x with
  | nil => rfl
  | cons b bs ih => simp [actLetters, L.br_neg_left]; exact ih _

def LinearCtx.compActLetters {d : ℕ} {L : GradedLieRing d} (E : LinearCtx L)
    (s : List (Fin d)) : LinearCtx L where
  fn := fun x => E.fn (actLetters L x s)
  hadd := fun x y => by rw [actLetters_add, E.hadd]
  hneg := fun x => by rw [actLetters_neg, E.hneg]

theorem add_ne_zero_elim {d : ℕ} (L : GradedLieRing d) {x y : L.A}
    (h : L.add x y ≠ L.zero) : x ≠ L.zero ∨ y ≠ L.zero := by
  by_cases hx : x = L.zero
  · right; intro hy; apply h; rw [hx, hy, L.zero_add]
  · left; exact hx

theorem neg_ne_zero {d : ℕ} (L : GradedLieRing d) {x : L.A}
    (h : L.neg x ≠ L.zero) : x ≠ L.zero := by
  intro hx; apply h
  have h0 : L.neg L.zero = L.zero := by
    have := L.zero_add (L.neg L.zero); rw [L.add_neg] at this; exact this.symm
  rw [hx, h0]

theorem exists_letters_of_br_tree_ctx {d : ℕ} (L : GradedLieRing d) :
    ∀ (t : Tree d) (E : LinearCtx L) (P : L.A),
      E.fn (L.br P (t.eval L)) ≠ L.zero →
      ∃ w : List (Fin d), wordContent w = t.content ∧ E.fn (actLetters L P w) ≠ L.zero
  | Tree.leaf b, _, _, hnz =>
    ⟨[b], by simp [wordContent, Tree.content, cAdd_zero_right], hnz⟩
  | Tree.node t1 t2, E, P, hnz => by
    simp only [Tree.eval] at hnz
    rw [L.jacobi, E.hadd, E.hneg] at hnz
    rcases add_ne_zero_elim L hnz with h1 | h2
    · obtain ⟨w2, hw2, hnz2⟩ := exists_letters_of_br_tree_ctx L t2 E (L.br P (t1.eval L)) h1
      obtain ⟨w1, hw1, hnz1⟩ := exists_letters_of_br_tree_ctx L t1 (E.compActLetters w2) P hnz2
      refine ⟨w1 ++ w2, ?_, ?_⟩
      · rw [wordContent_append, hw1, hw2]; rfl
      · simpa [LinearCtx.compActLetters, actLetters_append] using hnz1
    · have h2' := neg_ne_zero L h2
      obtain ⟨w1, hw1, hnz1⟩ := exists_letters_of_br_tree_ctx L t1 E (L.br P (t2.eval L)) h2'
      obtain ⟨w2, hw2, hnz2⟩ := exists_letters_of_br_tree_ctx L t2 (E.compActLetters w1) P hnz1
      refine ⟨w2 ++ w1, ?_, ?_⟩
      · rw [wordContent_append, hw2, hw1, cAdd_comm]; rfl
      · simpa [LinearCtx.compActLetters, actLetters_append] using hnz2

theorem exists_word_of_tree_ctx {d : ℕ} (L : GradedLieRing d) :
    ∀ (t : Tree d) (E : LinearCtx L),
      E.fn (t.eval L) ≠ L.zero →
      ∃ w : List (Fin d), wordContent w = t.content ∧ E.fn (evalWord L w) ≠ L.zero
  | Tree.leaf b, _, hnz =>
    ⟨[b], by simp [wordContent, Tree.content, cAdd_zero_right], hnz⟩
  | Tree.node t1 t2, E, hnz => by
    simp only [Tree.eval] at hnz
    obtain ⟨w2, hw2, hnz2⟩ := exists_letters_of_br_tree_ctx L t2 E (t1.eval L) hnz
    obtain ⟨w1, hw1, hnz1⟩ := exists_word_of_tree_ctx L t1 (E.compActLetters w2) hnz2
    cases hw1' : w1 with
    | nil =>
      have h0 : cDeg t1.content = 0 := by rw [← hw1, hw1', wordContent, cDeg_zero]
      have hpos := t1.cDeg_content_pos
      omega
    | cons a rest =>
      refine ⟨(a :: rest) ++ w2, ?_, ?_⟩
      · rw [wordContent_append, ← hw1', hw1, hw2]; rfl
      · simp only [LinearCtx.compActLetters, hw1', evalWord] at hnz1
        simpa [evalWord, actLetters_append] using hnz1

/-! ## 3. Half A: Finite p-group -> N-graded alternating Lie algebra W over ZMod p -/

section PGroupToW

variable {G : Type} [Group G]

/-- Lower central series γ k = (⊤ : Subgroup G).lowerCentralSeries k (γ 0 = ⊤). -/
abbrev lcs (G : Type) [Group G] (k : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries k

theorem lcs_succ (k : ℕ) : lcs G (k + 1) = ⁅lcs G k, ⊤⁆ := rfl

instance lcs_normal (k : ℕ) : (lcs G k).Normal :=
  Subgroup.lowerCentralSeries_normal ⊤ k

theorem lcs_anti : Antitone (lcs G) :=
  (⊤ : Subgroup G).lowerCentralSeries_antitone

/-- Exact Hall-Witt identity in any group G. -/
theorem hall_witt_id (x y z : G) :
    (x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹) * (z * ⁅⁅z⁻¹, x⁆, y⁆ * z⁻¹) * (y * ⁅⁅y⁻¹, z⁆, x⁆ * y⁻¹) = 1 := by
  simp only [commutatorElement_def]
  group

/-- Subgroup of elements whose commutator with L lies in normal subgroup N. -/
def centralizerMod (L N : Subgroup G) [N.Normal] : Subgroup G where
  carrier := { u : G | ∀ z ∈ L, ⁅u, z⁆ ∈ N }
  mul_mem' {u v} hu hv z hz := by
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (hv z hz) u) (hu z hz)
  one_mem' z _ := by simp
  inv_mem' {u} hu z hz := by
    have hinv : ⁅u⁻¹, z⁆ = u⁻¹ * ⁅u, z⁆⁻¹ * u := by
      simp only [commutatorElement_def]; group
    rw [hinv]
    have hconj := Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem (hu z hz)) u⁻¹
    simpa [inv_inv] using hconj

/-- Three Subgroups Lemma for normal subgroups H, K, L, N. -/
theorem three_subgroups_lemma (H K L N : Subgroup G) [H.Normal] [K.Normal] [L.Normal] [N.Normal]
    (h1 : ⁅⁅K, L⁆, H⁆ ≤ N) (h2 : ⁅⁅L, H⁆, K⁆ ≤ N) : ⁅⁅H, K⁆, L⁆ ≤ N := by
  rw [Subgroup.commutator_le]
  have hHK : ⁅H, K⁆ ≤ centralizerMod L N := by
    rw [Subgroup.commutator_le]
    intro x hx y hy z hz
    have hhw := hall_witt_id x⁻¹ y z
    rw [inv_inv] at hhw
    have hA : z * ⁅⁅z⁻¹, x⁻¹⁆, y⁆ * z⁻¹ ∈ N := by
      have hzx : ⁅z⁻¹, x⁻¹⁆ ∈ ⁅L, H⁆ :=
        Subgroup.commutator_mem_commutator (L.inv_mem hz) (H.inv_mem hx)
      have hzxy : ⁅⁅z⁻¹, x⁻¹⁆, y⁆ ∈ N := h2 (Subgroup.commutator_mem_commutator hzx hy)
      exact Subgroup.Normal.conj_mem inferInstance _ hzxy z
    have hB : y * ⁅⁅y⁻¹, z⁆, x⁻¹⁆ * y⁻¹ ∈ N := by
      have hyz : ⁅y⁻¹, z⁆ ∈ ⁅K, L⁆ :=
        Subgroup.commutator_mem_commutator (K.inv_mem hy) hz
      have hyzx : ⁅⁅y⁻¹, z⁆, x⁻¹⁆ ∈ N := h1 (Subgroup.commutator_mem_commutator hyz (H.inv_mem hx))
      exact Subgroup.Normal.conj_mem inferInstance _ hyzx y
    have hAB : (z * ⁅⁅z⁻¹, x⁻¹⁆, y⁆ * z⁻¹) * (y * ⁅⁅y⁻¹, z⁆, x⁻¹⁆ * y⁻¹) ∈ N :=
      N.mul_mem hA hB
    have h1st : x⁻¹ * ⁅⁅x, y⁆, z⁆ * x =
        ((z * ⁅⁅z⁻¹, x⁻¹⁆, y⁆ * z⁻¹) * (y * ⁅⁅y⁻¹, z⁆, x⁻¹⁆ * y⁻¹))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← mul_assoc]
      simpa [inv_inv] using hhw
    have h1mem : x⁻¹ * ⁅⁅x, y⁆, z⁆ * x ∈ N := h1st ▸ N.inv_mem hAB
    have hconj := Subgroup.Normal.conj_mem inferInstance _ h1mem x
    have hsimp : x * (x⁻¹ * ⁅⁅x, y⁆, z⁆ * x) * x⁻¹ = ⁅⁅x, y⁆, z⁆ := by group
    exact hsimp ▸ hconj
  intro u hu z hz
  exact hHK hu z hz

/-- Standard lower central series commutator inclusion: [γ i, γ j] ≤ γ (i + j + 1). -/
theorem lcs_commutator_le (i j : ℕ) : ⁅lcs G i, lcs G j⁆ ≤ lcs G (i + j + 1) := by
  induction j generalizing i with
  | zero =>
    change ⁅lcs G i, ⊤⁆ ≤ lcs G (i + 1)
    rw [lcs_succ]
  | succ j ih =>
    rw [Subgroup.commutator_comm, lcs_succ]
    apply three_subgroups_lemma (lcs G j) ⊤ (lcs G i) (lcs G (i + j + 2))
    · have htop : ⁅(⊤ : Subgroup G), lcs G i⁆ = lcs G (i + 1) := by
        rw [Subgroup.commutator_comm, lcs_succ]
      rw [htop]
      have hstep := ih (i + 1)
      have heq : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
      exact heq ▸ hstep
    · have hle : ⁅lcs G i, lcs G j⁆ ≤ lcs G (i + j + 1) := ih i
      calc ⁅⁅lcs G i, lcs G j⁆, (⊤ : Subgroup G)⁆
          ≤ ⁅lcs G (i + j + 1), (⊤ : Subgroup G)⁆ := Subgroup.commutator_mono hle le_rfl
        _ = lcs G (i + (j + 1) + 1) := by
          rw [← lcs_succ]
          congr 1

/-- Subgroup generated by the p-th powers of elements in γ k. -/
def powSub (p : ℕ) (G : Type) [Group G] (k : ℕ) : Subgroup G :=
  Subgroup.closure { g : G | ∃ x ∈ lcs G k, x ^ p = g }

instance powSub_normal (p k : ℕ) : (powSub p G k).Normal := by
  refine ⟨fun n hn g => ?_⟩
  refine Subgroup.closure_induction (p := fun n _ => g * n * g⁻¹ ∈ powSub p G k) ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.subset_closure ⟨g * x * g⁻¹, Subgroup.Normal.conj_mem inferInstance x hx g, ?_⟩
    rw [conj_pow]
  · simp
  · intro a b _ _ ha hb
    have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [this]; exact (powSub p G k).mul_mem ha hb
  · intro a _ ha
    have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [this]; exact (powSub p G k).inv_mem ha

/-- Quotient denominator Q k = γ (k + 1) ⊔ ⟨x^p | x ∈ γ k⟩. -/
def QSubG (p : ℕ) (G : Type) [Group G] (k : ℕ) : Subgroup G :=
  lcs G (k + 1) ⊔ powSub p G k

theorem QSubG_le_lcs (p k : ℕ) : QSubG p G k ≤ lcs G k := by
  refine sup_le (lcs_anti (Nat.le_succ k)) ?_
  rw [powSub, Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact (lcs G k).pow_mem hx p

instance QSubG_normal (p k : ℕ) : (QSubG p G k).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hn
  have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
  rw [this]
  exact (QSubG p G k).mul_mem
    (Subgroup.mem_sup_left (Subgroup.Normal.conj_mem inferInstance a ha g))
    (Subgroup.mem_sup_right (Subgroup.Normal.conj_mem inferInstance b hb g))

/-- Subgroup of γ k to mod out by. -/
def QIn (p : ℕ) (G : Type) [Group G] (k : ℕ) : Subgroup (lcs G k) :=
  (QSubG p G k).subgroupOf (lcs G k)

instance QIn_normal (p k : ℕ) : (QIn p G k).Normal :=
  ⟨fun n hn g => Subgroup.Normal.conj_mem (QSubG_normal p k) n.1 hn g.1⟩

/-- Multiplicative quotient group γ k ⧸ Q k. -/
abbrev WMult (p : ℕ) (G : Type) [Group G] (k : ℕ) :=
  lcs G k ⧸ QIn p G k

theorem WMult_mul_comm (p k : ℕ) (a b : WMult p G k) : a * b = b * a := by
  refine QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => ?_
  change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
  rw [QuotientGroup.eq]
  change ((x * y)⁻¹ * (y * x) : G) ∈ QSubG p G k
  have hcomm : ((x * y)⁻¹ * (y * x) : G) = ⁅(y : G)⁻¹, (x : G)⁻¹⁆ := by
    simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [hcomm]
  have hmem : ⁅(y : G)⁻¹, (x : G)⁻¹⁆ ∈ lcs G (k + 1) := by
    rw [lcs_succ]
    exact Subgroup.commutator_mem_commutator ((lcs G k).inv_mem y.2) (Subgroup.mem_top _)
  exact Subgroup.mem_sup_left hmem

instance WMult_commGroup (p k : ℕ) : CommGroup (WMult p G k) :=
  { (inferInstance : Group (WMult p G k)) with
    mul_comm := WMult_mul_comm p k }

theorem WMult_pow_p (p k : ℕ) (a : WMult p G k) : a ^ p = 1 := by
  refine QuotientGroup.induction_on a (fun x => ?_)
  change QuotientGroup.mk (x ^ p) = 1
  rw [QuotientGroup.eq_one_iff]
  change (x : G) ^ p ∈ QSubG p G k
  exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x.1, x.2, rfl⟩)

/-- Additive elementary abelian p-group W k = Additive (γ k ⧸ Q k). -/
abbrev W (p : ℕ) (G : Type) [Group G] (k : ℕ) :=
  Additive (WMult p G k)

theorem W_p_nsmul (p k : ℕ) (v : W p G k) : p • v = 0 := by
  exact WMult_pow_p p k (Additive.toMul v)

theorem W_mod_nsmul (p k : ℕ) (a : ℕ) (v : W p G k) : (a % p) • v = a • v := by
  conv_rhs => rw [← Nat.div_add_mod a p]
  rw [add_nsmul, mul_nsmul', W_p_nsmul, zero_add]

/-- Canonical ZMod p vector space structure on W k. -/
noncomputable instance W_module (p k : ℕ) [NeZero p] : Module (ZMod p) (W p G k) where
  smul r v := r.val • v
  one_smul v := by
    change (1 : ZMod p).val • v = v
    rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp, ZMod.val_natCast, W_mod_nsmul, one_nsmul]
  mul_smul r s v := by
    change (r * s).val • v = r.val • (s.val • v)
    rw [ZMod.val_mul, W_mod_nsmul, mul_comm, mul_nsmul]
  smul_zero r := nsmul_zero r.val
  smul_add r u v := nsmul_add u v r.val
  add_smul r s v := by
    change (r + s).val • v = r.val • v + s.val • v
    rw [ZMod.val_add, W_mod_nsmul, add_nsmul]
  zero_smul v := by
    change (0 : ZMod p).val • v = 0
    simp

/-- Canonical projection π_k : γ k → W k. -/
def piW (p : ℕ) (G : Type) [Group G] (k : ℕ) (x : lcs G k) : W p G k :=
  Additive.ofMul (QuotientGroup.mk x)

theorem piW_mul (p k : ℕ) (x y : lcs G k) :
    piW p G k (x * y) = piW p G k x + piW p G k y := rfl

theorem piW_one (p k : ℕ) : piW p G k 1 = 0 := rfl

theorem piW_inv (p k : ℕ) (x : lcs G k) : piW p G k x⁻¹ = -(piW p G k x) := rfl

theorem piW_eq_zero_iff (p k : ℕ) (x : lcs G k) :
    piW p G k x = 0 ↔ (x : G) ∈ QSubG p G k := by
  change QuotientGroup.mk x = (1 : WMult p G k) ↔ _
  rw [QuotientGroup.eq_one_iff]
  rfl

theorem exists_piW (p k : ℕ) (v : W p G k) : ∃ x : lcs G k, piW p G k x = v := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
  exact ⟨x, congrArg Additive.ofMul hx⟩

/-- Upgrade any AddMonoidHom out of W k to a ZMod p-linear map. -/
noncomputable def toZModLinear {p k : ℕ} [NeZero p] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (f : W p G k →+ M) : W p G k →ₗ[ZMod p] M where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := by
    change f (r.val • v) = r • f v
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- Helper cast linear map between equal degrees of W. -/
noncomputable def Wcast {p a b : ℕ} [NeZero p] (h : a = b) : W p G a →ₗ[ZMod p] W p G b := by
  subst h; exact LinearMap.id

theorem Wcast_rfl {p a : ℕ} [NeZero p] (v : W p G a) : Wcast (G := G) (p := p) rfl v = v := rfl

theorem Wcast_piW {p a b : ℕ} [NeZero p] (h : a = b) (x : G) (hx : x ∈ lcs G a) :
    Wcast (G := G) (p := p) h (piW p G a ⟨x, hx⟩) = piW p G b ⟨x, h ▸ hx⟩ := by
  subst h; rfl

theorem Wcast_trans {p a b c : ℕ} [NeZero p] (h1 : a = b) (h2 : b = c) (v : W p G a) :
    Wcast (G := G) (p := p) h2 (Wcast h1 v) = Wcast (h1.trans h2) v := by
  subst h1; subst h2; rfl

/-- Raw group commutator landing in W (i + j + 1). -/
def rawBr (p i j : ℕ) (x : lcs G i) (y : lcs G j) : W p G (i + j + 1) :=
  piW p G (i + j + 1) ⟨⁅(x : G), (y : G)⁆, lcs_commutator_le i j (Subgroup.commutator_mem_commutator x.2 y.2)⟩

theorem conj_eq_in_W (p k : ℕ) (a : G) (x : lcs G k) :
    piW p G k ⟨a * (x : G) * a⁻¹, Subgroup.Normal.conj_mem (lcs_normal k) x.1 x.2 a⟩ = piW p G k x := by
  have hsub : piW p G k ⟨a * (x : G) * a⁻¹, Subgroup.Normal.conj_mem (lcs_normal k) x.1 x.2 a⟩ +
      -(piW p G k x) = 0 := by
    rw [← piW_inv, ← piW_mul, piW_eq_zero_iff]
    change a * (x : G) * a⁻¹ * (x : G)⁻¹ ∈ QSubG p G k
    have hcomm : a * (x : G) * a⁻¹ * (x : G)⁻¹ = ⁅a, (x : G)⁆ := rfl
    rw [hcomm]
    have hmem : ⁅a, (x : G)⁆ ∈ lcs G (k + 1) := by
      rw [lcs_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) x.2
    exact Subgroup.mem_sup_left hmem
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsub)

theorem rawBr_mul_left (p i j : ℕ) (x1 x2 : lcs G i) (y : lcs G j) :
    rawBr p i j (x1 * x2) y = rawBr p i j x1 y + rawBr p i j x2 y := by
  unfold rawBr
  have h1 : ⁅((x1 * x2 : lcs G i) : G), (y : G)⁆ =
      ((x1 : G) * ⁅(x2 : G), (y : G)⁆ * (x1 : G)⁻¹) * ⁅(x1 : G), (y : G)⁆ :=
    commutatorElement_mul_left_eq_conj_mul x1.1 x2.1 y.1
  have h2mem : ⁅(x2 : G), (y : G)⁆ ∈ lcs G (i + j + 1) :=
    lcs_commutator_le i j (Subgroup.commutator_mem_commutator x2.2 y.2)
  have h1mem : ⁅(x1 : G), (y : G)⁆ ∈ lcs G (i + j + 1) :=
    lcs_commutator_le i j (Subgroup.commutator_mem_commutator x1.2 y.2)
  have hcmem : (x1 : G) * ⁅(x2 : G), (y : G)⁆ * (x1 : G)⁻¹ ∈ lcs G (i + j + 1) :=
    Subgroup.Normal.conj_mem (lcs_normal (i + j + 1)) _ h2mem x1.1
  have hsub : (⟨⁅((x1 * x2 : lcs G i) : G), (y : G)⁆,
      lcs_commutator_le i j (Subgroup.commutator_mem_commutator (x1 * x2).2 y.2)⟩ : lcs G (i + j + 1)) =
      ⟨(x1 : G) * ⁅(x2 : G), (y : G)⁆ * (x1 : G)⁻¹, hcmem⟩ * ⟨⁅(x1 : G), (y : G)⁆, h1mem⟩ := by
    ext; exact h1
  rw [hsub, piW_mul, conj_eq_in_W p (i + j + 1) x1.1 ⟨⁅(x2 : G), (y : G)⁆, h2mem⟩]
  exact add_comm _ _

theorem rawBr_mul_right (p i j : ℕ) (x : lcs G i) (y1 y2 : lcs G j) :
    rawBr p i j x (y1 * y2) = rawBr p i j x y1 + rawBr p i j x y2 := by
  unfold rawBr
  have h1 : ⁅(x : G), ((y1 * y2 : lcs G j) : G)⁆ =
      ⁅(x : G), (y1 : G)⁆ * ((y1 : G) * ⁅(x : G), (y2 : G)⁆ * (y1 : G)⁻¹) := by
    rw [Subgroup.coe_mul, commutatorElement_mul_right_eq_mul_conj]; group
  have h1mem : ⁅(x : G), (y1 : G)⁆ ∈ lcs G (i + j + 1) :=
    lcs_commutator_le i j (Subgroup.commutator_mem_commutator x.2 y1.2)
  have h2mem : ⁅(x : G), (y2 : G)⁆ ∈ lcs G (i + j + 1) :=
    lcs_commutator_le i j (Subgroup.commutator_mem_commutator x.2 y2.2)
  have hcmem : (y1 : G) * ⁅(x : G), (y2 : G)⁆ * (y1 : G)⁻¹ ∈ lcs G (i + j + 1) :=
    Subgroup.Normal.conj_mem (lcs_normal (i + j + 1)) _ h2mem y1.1
  have hsub : (⟨⁅(x : G), ((y1 * y2 : lcs G j) : G)⁆,
      lcs_commutator_le i j (Subgroup.commutator_mem_commutator x.2 (y1 * y2).2)⟩ : lcs G (i + j + 1)) =
      ⟨⁅(x : G), (y1 : G)⁆, h1mem⟩ * ⟨(y1 : G) * ⁅(x : G), (y2 : G)⁆ * (y1 : G)⁻¹, hcmem⟩ := by
    ext; exact h1
  rw [hsub, piW_mul, conj_eq_in_W p (i + j + 1) y1.1 ⟨⁅(x : G), (y2 : G)⁆, h2mem⟩]

/-- Multiplicative homomorphism γ i →* WMult (i + j + 1) for fixed y ∈ γ j. -/
def rawBrLeftHom (p i j : ℕ) (y : lcs G j) : lcs G i →* WMult p G (i + j + 1) where
  toFun x := Additive.toMul (rawBr p i j x y)
  map_one' := by
    change QuotientGroup.mk (⟨⁅(1 : G), (y : G)⁆, _⟩ : lcs G (i + j + 1)) = 1
    rw [QuotientGroup.eq_one_iff]
    change ⁅(1 : G), (y : G)⁆ ∈ QSubG p G (i + j + 1)
    simp
  map_mul' x1 x2 := rawBr_mul_left p i j x1 x2 y

theorem rawBrLeftHom_ker (p i j : ℕ) (y : lcs G j) :
    QIn p G i ≤ (rawBrLeftHom p i j y).ker := by
  intro x hx
  change rawBr p i j x y = 0
  have hxQ : (x : G) ∈ QSubG p G i := hx
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_right.mp hxQ
  have ha_mem : a ∈ lcs G i := lcs_anti (Nat.le_succ i) ha
  have hb_mem : b ∈ lcs G i := (QSubG_le_lcs p i) (Subgroup.mem_sup_right hb)
  have hx_eq : x = ⟨a, ha_mem⟩ * ⟨b, hb_mem⟩ := by ext; exact hab.symm
  rw [hx_eq, rawBr_mul_left]
  have h1 : rawBr p i j ⟨a, ha_mem⟩ y = 0 := by
    rw [rawBr, piW_eq_zero_iff]
    change ⁅a, (y : G)⁆ ∈ QSubG p G (i + j + 1)
    have hle : ⁅a, (y : G)⁆ ∈ lcs G (i + j + 2) := by
      have h' := lcs_commutator_le (i + 1) j (Subgroup.commutator_mem_commutator ha y.2)
      have heq : i + 1 + j + 1 = i + j + 2 := by omega
      exact heq ▸ h'
    exact Subgroup.mem_sup_left hle
  have h2 : rawBr p i j ⟨b, hb_mem⟩ y = 0 := by
    have hgen : ∀ g (hg : g ∈ powSub p G i),
        rawBr p i j ⟨g, (QSubG_le_lcs p i) (Subgroup.mem_sup_right hg)⟩ y = 0 := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g hg => rawBr p i j ⟨g, (QSubG_le_lcs p i) (Subgroup.mem_sup_right hg)⟩ y = 0)
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨u, hu, rfl⟩
        have hpow : (⟨u ^ p, (QSubG_le_lcs p i) (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨u, hu, rfl⟩))⟩ : lcs G i) =
            (⟨u, hu⟩ : lcs G i) ^ p := by ext; simp
        rw [hpow]
        change Additive.ofMul ((rawBrLeftHom p i j y) ((⟨u, hu⟩ : lcs G i) ^ p)) = 0
        rw [map_pow]
        exact WMult_pow_p p (i + j + 1) _
      · exact (rawBrLeftHom p i j y).map_one
      · intro u v hu hv hru hrv
        have hmul : (⟨u * v, (QSubG_le_lcs p i) (Subgroup.mem_sup_right ((powSub p G i).mul_mem hu hv))⟩ : lcs G i) =
            ⟨u, (QSubG_le_lcs p i) (Subgroup.mem_sup_right hu)⟩ * ⟨v, (QSubG_le_lcs p i) (Subgroup.mem_sup_right hv)⟩ := by ext; rfl
        rw [hmul, rawBr_mul_left, hru, hrv, add_zero]
      · intro u hu hru
        have hinv : (⟨u⁻¹, (QSubG_le_lcs p i) (Subgroup.mem_sup_right ((powSub p G i).inv_mem hu))⟩ : lcs G i) =
            (⟨u, (QSubG_le_lcs p i) (Subgroup.mem_sup_right hu)⟩ : lcs G i)⁻¹ := by ext; rfl
        rw [hinv]
        have h0 : rawBr p i j (⟨u, (QSubG_le_lcs p i) (Subgroup.mem_sup_right hu)⟩ *
            (⟨u, (QSubG_le_lcs p i) (Subgroup.mem_sup_right hu)⟩ : lcs G i)⁻¹) y = 0 := by
          rw [mul_inv_cancel]; exact (rawBrLeftHom p i j y).map_one
        rw [rawBr_mul_left, hru, zero_add] at h0
        exact h0
    exact hgen b hb
  rw [h1, h2, add_zero]

/-- Multiplicative homomorphism γ j →* WMult (i + j + 1) for fixed x ∈ γ i. -/
def rawBrRightHom (p i j : ℕ) (x : lcs G i) : lcs G j →* WMult p G (i + j + 1) where
  toFun y := Additive.toMul (rawBr p i j x y)
  map_one' := by
    change QuotientGroup.mk (⟨⁅(x : G), (1 : G)⁆, _⟩ : lcs G (i + j + 1)) = 1
    rw [QuotientGroup.eq_one_iff]
    change ⁅(x : G), (1 : G)⁆ ∈ QSubG p G (i + j + 1)
    simp
  map_mul' y1 y2 := rawBr_mul_right p i j x y1 y2

theorem rawBrRightHom_ker (p i j : ℕ) (x : lcs G i) :
    QIn p G j ≤ (rawBrRightHom p i j x).ker := by
  intro y hy
  change rawBr p i j x y = 0
  have hyQ : (y : G) ∈ QSubG p G j := hy
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_right.mp hyQ
  have ha_mem : a ∈ lcs G j := lcs_anti (Nat.le_succ j) ha
  have hb_mem : b ∈ lcs G j := (QSubG_le_lcs p j) (Subgroup.mem_sup_right hb)
  have hy_eq : y = ⟨a, ha_mem⟩ * ⟨b, hb_mem⟩ := by ext; exact hab.symm
  rw [hy_eq, rawBr_mul_right]
  have h1 : rawBr p i j x ⟨a, ha_mem⟩ = 0 := by
    rw [rawBr, piW_eq_zero_iff]
    change ⁅(x : G), a⁆ ∈ QSubG p G (i + j + 1)
    have hle : ⁅(x : G), a⁆ ∈ lcs G (i + j + 2) := by
      have h' := lcs_commutator_le i (j + 1) (Subgroup.commutator_mem_commutator x.2 ha)
      have heq : i + (j + 1) + 1 = i + j + 2 := by omega
      exact heq ▸ h'
    exact Subgroup.mem_sup_left hle
  have h2 : rawBr p i j x ⟨b, hb_mem⟩ = 0 := by
    have hgen : ∀ g (hg : g ∈ powSub p G j),
        rawBr p i j x ⟨g, (QSubG_le_lcs p j) (Subgroup.mem_sup_right hg)⟩ = 0 := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g hg => rawBr p i j x ⟨g, (QSubG_le_lcs p j) (Subgroup.mem_sup_right hg)⟩ = 0)
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨u, hu, rfl⟩
        have hpow : (⟨u ^ p, (QSubG_le_lcs p j) (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨u, hu, rfl⟩))⟩ : lcs G j) =
            (⟨u, hu⟩ : lcs G j) ^ p := by ext; simp
        rw [hpow]
        change Additive.ofMul ((rawBrRightHom p i j x) ((⟨u, hu⟩ : lcs G j) ^ p)) = 0
        rw [map_pow]
        exact WMult_pow_p p (i + j + 1) _
      · exact (rawBrRightHom p i j x).map_one
      · intro u v hu hv hru hrv
        have hmul : (⟨u * v, (QSubG_le_lcs p j) (Subgroup.mem_sup_right ((powSub p G j).mul_mem hu hv))⟩ : lcs G j) =
            ⟨u, (QSubG_le_lcs p j) (Subgroup.mem_sup_right hu)⟩ * ⟨v, (QSubG_le_lcs p j) (Subgroup.mem_sup_right hv)⟩ := by ext; rfl
        rw [hmul, rawBr_mul_right, hru, hrv, add_zero]
      · intro u hu hru
        have hinv : (⟨u⁻¹, (QSubG_le_lcs p j) (Subgroup.mem_sup_right ((powSub p G j).inv_mem hu))⟩ : lcs G j) =
            (⟨u, (QSubG_le_lcs p j) (Subgroup.mem_sup_right hu)⟩ : lcs G j)⁻¹ := by ext; rfl
        rw [hinv]
        have h0 : rawBr p i j x (⟨u, (QSubG_le_lcs p j) (Subgroup.mem_sup_right hu)⟩ *
            (⟨u, (QSubG_le_lcs p j) (Subgroup.mem_sup_right hu)⟩ : lcs G j)⁻¹) = 0 := by
          rw [mul_inv_cancel]; exact (rawBrRightHom p i j x).map_one
        rw [rawBr_mul_right, hru, zero_add] at h0
        exact h0
    exact hgen b hb
  rw [h1, h2, add_zero]

/-- Bilinear graded bracket brW : W i →ₗ W j →ₗ W (i + j + 1). -/
noncomputable def brW (p i j : ℕ) [NeZero p] :
    W p G i →ₗ[ZMod p] W p G j →ₗ[ZMod p] W p G (i + j + 1) := by
  let leftFn (x : lcs G i) : W p G j →ₗ[ZMod p] W p G (i + j + 1) :=
    toZModLinear (MonoidHom.toAdditive (QuotientGroup.lift (QIn p G j) (rawBrRightHom p i j x) (rawBrRightHom_ker p i j x)))
  have hmul : ∀ x1 x2 : lcs G i, leftFn (x1 * x2) = leftFn x1 + leftFn x2 := by
    intro x1 x2
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := exists_piW p j v
    exact rawBr_mul_left p i j x1 x2 y
  have hker : ∀ x ∈ QIn p G i, leftFn x = 0 := by
    intro x hx
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := exists_piW p j v
    exact rawBrLeftHom_ker p i j y hx
  let hom : lcs G i →* Multiplicative (W p G j →ₗ[ZMod p] W p G (i + j + 1)) :=
    { toFun := fun x => Multiplicative.ofAdd (leftFn x)
      map_one' := by
        change Multiplicative.ofAdd (leftFn 1) = Multiplicative.ofAdd 0
        congr 1
        refine LinearMap.ext fun v => ?_
        obtain ⟨y, rfl⟩ := exists_piW p j v
        exact (rawBrLeftHom p i j y).map_one
      map_mul' := fun x1 x2 => by
        change Multiplicative.ofAdd (leftFn (x1 * x2)) = Multiplicative.ofAdd (leftFn x1 + leftFn x2)
        rw [hmul] }
  have hker' : QIn p G i ≤ hom.ker := by
    intro x hx
    change Multiplicative.ofAdd (leftFn x) = Multiplicative.ofAdd 0
    rw [hker x hx]
  exact toZModLinear (MonoidHom.toAdditive (QuotientGroup.lift (QIn p G i) hom hker'))

theorem brW_piW (p i j : ℕ) [NeZero p] (x : lcs G i) (y : lcs G j) :
    brW p i j (piW p G i x) (piW p G j y) = rawBr p i j x y := rfl

theorem brW_Wcast_left {p a a' b m : ℕ} [NeZero p] (h1 : a = a') (h2 : a' + b + 1 = m)
    (z : W p G a) (d : W p G b) :
    Wcast h2 (brW p a' b (Wcast h1 z) d) = Wcast (by omega) (brW p a b z d) := by
  subst h1; rfl

theorem brW_self (p i : ℕ) [NeZero p] (v : W p G i) :
    brW p i i v v = 0 := by
  obtain ⟨x, rfl⟩ := exists_piW p i v
  rw [brW_piW, rawBr, piW_eq_zero_iff]
  change ⁅(x : G), (x : G)⁆ ∈ QSubG p G (i + i + 1)
  simp

theorem brW_antisym (p i j : ℕ) [NeZero p] (u : W p G i) (v : W p G j) :
    brW p j i v u = Wcast (by omega) (-(brW p i j u v)) := by
  obtain ⟨x, rfl⟩ := exists_piW p i u
  obtain ⟨y, rfl⟩ := exists_piW p j v
  rw [brW_piW, brW_piW]
  unfold rawBr
  rw [← piW_inv, Wcast_piW]
  have hcomm : ⁅(y : G), (x : G)⁆ = ⁅(x : G), (y : G)⁆⁻¹ := by
    simp only [commutatorElement_def]; group
  congr 1
  ext; exact hcomm

theorem brW_jacobi (p i j k : ℕ) [NeZero p] (u : W p G i) (v : W p G j) (w : W p G k) :
    Wcast (show i + j + 1 + k + 1 = i + j + k + 2 by omega) (brW p (i + j + 1) k (brW p i j u v) w) +
    Wcast (show j + k + 1 + i + 1 = i + j + k + 2 by omega) (brW p (j + k + 1) i (brW p j k v w) u) +
    Wcast (show k + i + 1 + j + 1 = i + j + k + 2 by omega) (brW p (k + i + 1) j (brW p k i w u) v) = 0 := by
  obtain ⟨x, rfl⟩ := exists_piW p i u
  obtain ⟨y, rfl⟩ := exists_piW p j v
  obtain ⟨z, rfl⟩ := exists_piW p k w
  have hneg_term : ∀ {a b d : ℕ} (ha : a + b + 1 + d + 1 = i + j + k + 2)
      (x' : lcs G a) (y' : lcs G b) (z' : lcs G d),
      -(Wcast ha (brW p (a + b + 1) d (brW p a b (piW p G a x') (piW p G b y')) (piW p G d z'))) =
      piW p G (i + j + k + 2) ⟨(x' : G) * ⁅⁅(x' : G)⁻¹, (y' : G)⁆, (z' : G)⁆ * (x' : G)⁻¹,
        Subgroup.Normal.conj_mem (lcs_normal _) _
          (by
            have h1 := lcs_commutator_le (a + b + 1) d
              (Subgroup.commutator_mem_commutator
                (lcs_commutator_le a b (Subgroup.commutator_mem_commutator ((lcs G a).inv_mem x'.2) y'.2))
                z'.2)
            exact ha ▸ h1) x'.1⟩ := by
    intro a b d ha x' y' z'
    have hstep : -(Wcast ha (brW p (a + b + 1) d (brW p a b (piW p G a x') (piW p G b y')) (piW p G d z'))) =
        Wcast ha (brW p (a + b + 1) d (brW p a b (-(piW p G a x')) (piW p G b y')) (piW p G d z')) := by
      simp only [map_neg, LinearMap.neg_apply]
    rw [hstep, ← piW_inv, brW_piW, rawBr, brW_piW, rawBr, Wcast_piW]
    exact (conj_eq_in_W p (i + j + k + 2) x'.1 _).symm
  have hneg_sum : -(Wcast (show i + j + 1 + k + 1 = i + j + k + 2 by omega)
        (brW p (i + j + 1) k (brW p i j (piW p G i x) (piW p G j y)) (piW p G k z)) +
      Wcast (show j + k + 1 + i + 1 = i + j + k + 2 by omega)
        (brW p (j + k + 1) i (brW p j k (piW p G j y) (piW p G k z)) (piW p G i x)) +
      Wcast (show k + i + 1 + j + 1 = i + j + k + 2 by omega)
        (brW p (k + i + 1) j (brW p k i (piW p G k z) (piW p G i x)) (piW p G j y))) = 0 := by
    let hmem : ∀ {a b d : ℕ} (_ha : a + b + 1 + d + 1 = i + j + k + 2)
        (x' : lcs G a) (y' : lcs G b) (z' : lcs G d),
        (x' : G) * ⁅⁅(x' : G)⁻¹, (y' : G)⁆, (z' : G)⁆ * (x' : G)⁻¹ ∈ lcs G (i + j + k + 2) :=
      fun {a b d} ha x' y' z' =>
        Subgroup.Normal.conj_mem (lcs_normal _) _
          (by
            have h1 := lcs_commutator_le (a + b + 1) d
              (Subgroup.commutator_mem_commutator
                (lcs_commutator_le a b (Subgroup.commutator_mem_commutator ((lcs G a).inv_mem x'.2) y'.2))
                z'.2)
            exact ha ▸ h1) x'.1
    rw [neg_add, neg_add, hneg_term _ x y z, hneg_term _ y z x, hneg_term _ z x y]
    rw [add_right_comm (G := W p G (i + j + k + 2))]
    rw [← piW_mul, ← piW_mul]
    let tx : lcs G (i + j + k + 2) := ⟨(x : G) * ⁅⁅(x : G)⁻¹, (y : G)⁆, (z : G)⁆ * (x : G)⁻¹, hmem (by omega) x y z⟩
    let tz : lcs G (i + j + k + 2) := ⟨(z : G) * ⁅⁅(z : G)⁻¹, (x : G)⁆, (y : G)⁆ * (z : G)⁻¹, hmem (by omega) z x y⟩
    let ty : lcs G (i + j + k + 2) := ⟨(y : G) * ⁅⁅(y : G)⁻¹, (z : G)⁆, (x : G)⁆ * (y : G)⁻¹, hmem (by omega) y z x⟩
    change piW p G (i + j + k + 2) (tx * tz * ty) = 0
    have h1 : ((tx * tz * ty : lcs G (i + j + k + 2)) : G) = 1 :=
      hall_witt_id x.1 y.1 z.1
    rw [piW_eq_zero_iff]
    exact h1 ▸ (QSubG p G (i + j + k + 2)).one_mem
  exact neg_eq_zero.mp hneg_sum

/-- Non-vanishing of the top layer W (c - 1) for a finite p-group of nilpotency class c >= 1. -/
theorem top_W_nontrivial [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hc : 1 ≤ Group.nilpotencyClass G) :
    ∃ w : W p G (Group.nilpotencyClass G - 1), w ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype G := Fintype.ofFinite G
  have : Group.IsNilpotent G := hG.isNilpotent
  let c := Group.nilpotencyClass G
  let A := lcs G (c - 1)
  have hAc : lcs G c = ⊥ := Subgroup.lowerCentralSeries_nilpotencyClass
  have hAne : A ≠ ⊥ := by
    intro hbot
    have hle : c ≤ c - 1 := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
    omega
  have hAcomm : ∀ a b : A, a * b = b * a := by
    intro a b
    have hmem : ⁅(a : G), (b : G)⁆ ∈ lcs G c := by
      have hc1 : (c - 1) + 1 = c := by omega
      rw [← hc1, lcs_succ]
      exact Subgroup.commutator_mem_commutator a.2 (Subgroup.mem_top _)
    rw [hAc, Subgroup.mem_bot] at hmem
    ext; exact commutatorElement_eq_one_iff_mul_comm.mp hmem
  have hQeq : QSubG p G (c - 1) = powSub p G (c - 1) := by
    unfold QSubG
    have hc1 : (c - 1) + 1 = c := by omega
    rw [hc1, hAc, bot_sup_eq]
  -- Define endomorphism powP : A →* A, a ↦ a ^ p
  let powP : A →* A :=
    { toFun := fun a => a ^ p
      map_one' := one_pow p
      map_mul' := fun a b => Commute.mul_pow (hAcomm a b) p }
  have hpowSub_le : QIn p G (c - 1) ≤ powP.range := by
    intro a ha
    have ha' : (a : G) ∈ powSub p G (c - 1) := hQeq ▸ ha
    have hgen : ∀ g (hg : g ∈ powSub p G (c - 1)),
        (⟨g, (QSubG_le_lcs p (c - 1)) (Subgroup.mem_sup_right hg)⟩ : A) ∈ powP.range := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g hg => (⟨g, (QSubG_le_lcs p (c - 1)) (Subgroup.mem_sup_right hg)⟩ : A) ∈ powP.range)
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, by ext; simp [powP]⟩
      · exact powP.range.one_mem
      · intro u v hu hv hru hrv
        exact powP.range.mul_mem hru hrv
      · intro u hu hru
        exact powP.range.inv_mem hru
    exact hgen a.1 ha'
  by_contra htriv
  push Not at htriv
  have hsurj : Function.Surjective powP := by
    intro a
    have h0 : piW p G (c - 1) a = 0 := htriv (piW p G (c - 1) a)
    have haQ : a ∈ QIn p G (c - 1) := (piW_eq_zero_iff p (c - 1) a).mp h0
    exact hpowSub_le haQ
  have hinj : Function.Injective powP := Finite.injective_iff_surjective.mpr hsurj
  -- A is a nontrivial finite p-group, so p | Fintype.card A, giving an element of order p
  have : Fintype A := Fintype.ofFinite A
  have hAp : IsPGroup p A := hG.to_subgroup A
  have hcard_gt1 : 1 < Fintype.card A := by
    by_contra hle
    have h1 : Fintype.card A ≤ 1 := by omega
    have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp h1
    apply hAne
    rw [eq_bot_iff]
    intro g hg
    have : (⟨g, hg⟩ : A) = 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  obtain ⟨m, hm⟩ := isPGroup_iff_card_dvd_pow.mp hAp
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hm
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hk
    have : Fintype.card A = 1 := by simpa [Nat.card_eq_fintype_card] using hk
    omega
  have hdvd : p ∣ Fintype.card A := by
    rw [← Nat.card_eq_fintype_card, hk]
    exact dvd_pow_self p (by omega)
  obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  have ha_ne1 : a ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at ha_ord; exact hp.ne_one ha_ord.symm
  have hpow_eq : powP a = powP 1 := by
    change a ^ p = (1 : A) ^ p
    rw [← ha_ord, pow_orderOf_eq_one, one_pow]
  exact ha_ne1 (hinj hpow_eq)

/-- Right adjoint adW x i : W i →ₗ W (i + 1) for x ∈ G. -/
noncomputable def adW (p : ℕ) [NeZero p] (x : G) (i : ℕ) :
    W p G i →ₗ[ZMod p] W p G (i + 1) :=
  let f : W p G i →ₗ[ZMod p] W p G (i + 0 + 1) :=
    { toFun := fun v => brW p i 0 v (piW p G 0 ⟨x, Subgroup.mem_top x⟩)
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun r v => by simp [map_smul] }
  Wcast (by omega) ∘ₗ f

theorem adW_piW (p : ℕ) [NeZero p] (x : G) (i : ℕ) (g : lcs G i) :
    adW p x i (piW p G i g) =
    piW p G (i + 1) ⟨⁅(g : G), x⁆, Subgroup.commutator_mem_commutator g.2 (Subgroup.mem_top x)⟩ := by
  change Wcast (show i + 0 + 1 = i + 1 by omega)
    (brW p i 0 (piW p G i g) (piW p G 0 ⟨x, Subgroup.mem_top x⟩)) = _
  rw [brW_piW, rawBr, Wcast_piW]

theorem adW_eq_brW (p : ℕ) [NeZero p] (x : G) (i : ℕ) (v : W p G i) :
    adW p x i v = Wcast (show i + 0 + 1 = i + 1 by omega)
      (brW p i 0 v (piW p G 0 ⟨x, Subgroup.mem_top x⟩)) := rfl

theorem adW_Wcast (p : ℕ) [NeZero p] (x : G) {m k : ℕ} (h : m = k) (v : W p G m) :
    adW p x k (Wcast h v) = Wcast (congrArg (· + 1) h) (adW p x m v) := by
  subst h; rfl

/-- Layer subgroup layer x i = C_G(x) ⊔ γ i (matching Activity.lean). -/
def layer (x : G) (i : ℕ) : Subgroup G :=
  Subgroup.centralizer {x} ⊔ lcs G i

/-- Dedekind modular law for layer x (i + 1) ⊓ γ i. -/
theorem layer_inf_lcs (x : G) (i : ℕ) :
    layer x (i + 1) ⊓ lcs G i = (Subgroup.centralizer {x} ⊓ lcs G i) ⊔ lcs G (i + 1) := by
  have hle : lcs G (i + 1) ≤ lcs G i := lcs_anti (Nat.le_succ i)
  ext g
  constructor
  · rintro ⟨hL, hgi⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hL
    have hai : a ∈ lcs G i := by
      have := (lcs G i).mul_mem hgi ((lcs G i).inv_mem (hle hb))
      simpa [mul_assoc] using this
    exact (Subgroup.mem_sup_of_normal_right).mpr ⟨a, ⟨ha, hai⟩, b, hb, rfl⟩
  · intro hR
    obtain ⟨a, ⟨ha, hai⟩, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hR
    exact ⟨Subgroup.mem_sup_of_normal_right.mpr ⟨a, ha, b, hb, rfl⟩,
      (lcs G i).mul_mem hai (hle hb)⟩

/-- Cardinality product formula for H ⊔ N when N is normal in finite G. -/
theorem card_sup_mul_card_inf [Finite G] (H N : Subgroup G) [N.Normal] :
    Nat.card (H ⊔ N : Subgroup G) * Nat.card (H ⊓ N : Subgroup G) = Nat.card H * Nat.card N := by
  have hrel : N.relIndex (H ⊔ N) = N.relIndex H := Subgroup.relIndex_sup_right H N
  have h1 : N.relIndex (H ⊔ N) * Nat.card (N ⊓ (H ⊔ N) : Subgroup G) = Nat.card (H ⊔ N : Subgroup G) :=
    Subgroup.relIndex_mul_card N (H ⊔ N)
  have h2 : N.relIndex H * Nat.card (N ⊓ H : Subgroup G) = Nat.card H :=
    Subgroup.relIndex_mul_card N H
  have hinf1 : N ⊓ (H ⊔ N) = N := inf_eq_left.mpr le_sup_right
  have hinf2 : N ⊓ H = H ⊓ N := inf_comm N H
  rw [hinf1] at h1
  rw [hinf2] at h2
  calc Nat.card (H ⊔ N : Subgroup G) * Nat.card (H ⊓ N : Subgroup G)
      = (N.relIndex (H ⊔ N) * Nat.card N) * Nat.card (H ⊓ N : Subgroup G) := by rw [h1]
    _ = (N.relIndex H * Nat.card (H ⊓ N : Subgroup G)) * Nat.card N := by rw [hrel]; ring
    _ = Nat.card H * Nat.card N := by rw [h2]

/-- Single-layer cardinality inequality: |range (adW x i)| * |layer x (i + 1)| ≤ |layer x i|. -/
theorem range_adW_card_mul_layer [Finite G] {p : ℕ} [NeZero p] (x : G) (i : ℕ) :
    Nat.card (LinearMap.range (adW p x i)) * Nat.card (layer x (i + 1)) ≤ Nat.card (layer x i) := by
  -- Lift adW x i to a group hom φ : lcs G i →* WMult (i + 1)
  let φ : lcs G i →* WMult p G (i + 1) :=
    { toFun := fun g => Additive.toMul (adW p x i (piW p G i g))
      map_one' := by
        change Additive.toMul (adW p x i 0) = 1
        simp [map_zero]
      map_mul' := fun g1 g2 => by
        change Additive.toMul (adW p x i (piW p G i g1 + piW p G i g2)) = _
        rw [map_add]; rfl }
  have hrange_eq : Nat.card (LinearMap.range (adW p x i)) = Nat.card φ.range := by
    refine Nat.card_congr
      { toFun := fun v => ⟨Additive.toMul v.1, by
          obtain ⟨u, hu⟩ := v.2
          obtain ⟨g, rfl⟩ := exists_piW p i u
          exact ⟨g, congrArg Additive.toMul hu⟩⟩
        invFun := fun v => ⟨Additive.ofMul v.1, by
          obtain ⟨g, hg⟩ := v.2
          exact ⟨piW p G i g, congrArg Additive.ofMul hg⟩⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
  -- First Isomorphism Theorem: |φ.range| * |φ.ker| = |lcs G i|
  have hiso : Nat.card φ.range * Nat.card φ.ker = Nat.card (lcs G i) := by
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    have hind := Subgroup.index_mul_card φ.ker
    simpa [Subgroup.index, hq] using hind
  -- (layer x (i + 1) ⊓ lcs G i).subgroupOf (lcs G i) ≤ φ.ker
  let K : Subgroup (lcs G i) := (layer x (i + 1) ⊓ lcs G i).subgroupOf (lcs G i)
  have hK_le : K ≤ φ.ker := by
    intro g hg
    change adW p x i (piW p G i g) = 0
    have hg' : (g : G) ∈ (Subgroup.centralizer {x} ⊓ lcs G i) ⊔ lcs G (i + 1) := by
      rw [← layer_inf_lcs]; exact hg
    obtain ⟨a, ⟨haC, hai⟩, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_right.mp hg'
    have hgi : g = ⟨a, hai⟩ * ⟨b, lcs_anti (Nat.le_succ i) hb⟩ := by ext; exact hab.symm
    rw [hgi, piW_mul, map_add, adW_piW, adW_piW]
    have h1 : piW p G (i + 1) ⟨⁅a, x⁆, Subgroup.commutator_mem_commutator hai (Subgroup.mem_top x)⟩ = 0 := by
      rw [piW_eq_zero_iff]
      have : ⁅a, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_centralizer_singleton_iff.mp haC)
      change ⁅a, x⁆ ∈ QSubG p G (i + 1)
      rw [this]; exact (QSubG p G (i + 1)).one_mem
    have h2 : piW p G (i + 1) ⟨⁅b, x⁆, Subgroup.commutator_mem_commutator (lcs_anti (Nat.le_succ i) hb) (Subgroup.mem_top x)⟩ = 0 := by
      rw [piW_eq_zero_iff]
      change ⁅b, x⁆ ∈ QSubG p G (i + 1)
      exact Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator hb (Subgroup.mem_top x))
    rw [h1, h2, add_zero]
  have hK_card : Nat.card (layer x (i + 1) ⊓ lcs G i : Subgroup G) = Nat.card K := by
    refine Nat.card_congr
      { toFun := fun u => ⟨⟨u.1, u.2.2⟩, u.2⟩
        invFun := fun u => ⟨u.1.1, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hK_le_ker : Nat.card K ≤ Nat.card φ.ker := by
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Fintype φ.ker := Fintype.ofFinite φ.ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun u : K => (⟨u.1, hK_le u.2⟩ : φ.ker))
      (fun _ _ h => Subtype.ext (congrArg (fun z : φ.ker => z.1) h))
  have hstep1 : Nat.card φ.range * Nat.card (layer x (i + 1) ⊓ lcs G i : Subgroup G) ≤ Nat.card (lcs G i) := by
    rw [hK_card]
    exact (Nat.mul_le_mul_left _ hK_le_ker).trans_eq hiso
  have hsup : layer x (i + 1) ⊔ lcs G i = layer x i := by
    unfold layer
    rw [sup_assoc, sup_eq_right.mpr (lcs_anti (Nat.le_succ i))]
  have hprod := card_sup_mul_card_inf (layer x (i + 1)) (lcs G i)
  rw [hsup] at hprod
  have hpos : 0 < Nat.card (layer x (i + 1) ⊓ lcs G i : Subgroup G) := Nat.card_pos
  have hmul : (Nat.card (LinearMap.range (adW p x i)) * Nat.card (layer x (i + 1))) *
      Nat.card (layer x (i + 1) ⊓ lcs G i : Subgroup G) ≤
      Nat.card (layer x i) * Nat.card (layer x (i + 1) ⊓ lcs G i : Subgroup G) := by
    rw [hrange_eq, hprod]
    calc (Nat.card φ.range * Nat.card (layer x (i + 1))) * Nat.card (layer x (i + 1) ⊓ lcs G i : Subgroup G)
        = (Nat.card φ.range * Nat.card (layer x (i + 1) ⊓ lcs G i : Subgroup G)) * Nat.card (layer x (i + 1)) := by ring
      _ ≤ Nat.card (lcs G i) * Nat.card (layer x (i + 1)) := Nat.mul_le_mul_right _ hstep1
      _ = Nat.card (layer x (i + 1)) * Nat.card (lcs G i) := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Total adjoint rank across all layers of W is bounded by n for every generator x ∈ S. -/
theorem sum_finrank_adW_le [Finite G] {p n : ℕ} (hp : p.Prime)
    {S : Set G} (hS : SmallGenerators p n S) {x : G} (hx : x ∈ S) (m : ℕ) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∑ i ∈ Finset.range m, Module.finrank (ZMod p) (LinearMap.range (adW p x i)) ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype G := Fintype.ofFinite G
  have hcard_eq : ∀ i, Nat.card (LinearMap.range (adW p x i)) =
      p ^ Module.finrank (ZMod p) (LinearMap.range (adW p x i)) := by
    intro i
    have : Fintype (LinearMap.range (adW p x i)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hind : ∀ k,
      (∏ i ∈ Finset.range k, p ^ Module.finrank (ZMod p) (LinearMap.range (adW p x i))) *
        Nat.card (layer x k) ≤ Nat.card G := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, layer, Subgroup.lowerCentralSeries_zero,
        sup_top_eq]
      exact le_of_eq (Nat.card_congr Subgroup.topEquiv.toEquiv)
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      calc (∏ i ∈ Finset.range k, p ^ Module.finrank (ZMod p) (LinearMap.range (adW p x i))) *
            (p ^ Module.finrank (ZMod p) (LinearMap.range (adW p x k)) * Nat.card (layer x (k + 1)))
          ≤ (∏ i ∈ Finset.range k, p ^ Module.finrank (ZMod p) (LinearMap.range (adW p x i))) *
            Nat.card (layer x k) := by
              rw [← hcard_eq k]
              exact Nat.mul_le_mul_left _ (range_adW_card_mul_layer x k)
        _ ≤ Nat.card G := ih
  have hm := hind m
  rw [Finset.prod_pow_eq_pow_sum] at hm
  have hC_le : Nat.card (Subgroup.centralizer {x}) ≤ Nat.card (layer x m) := by
    let _ : Fintype (Subgroup.centralizer {x}) := Fintype.ofFinite _
    let _ : Fintype (layer x m) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun u : Subgroup.centralizer {x} => (⟨u.1, Subgroup.mem_sup_left u.2⟩ : layer x m))
      (fun _ _ h => Subtype.ext (congrArg (fun z : layer x m => z.1) h))
  have hG_le : Nat.card G ≤ p ^ n * Nat.card (Subgroup.centralizer {x}) := by
    rw [← Subgroup.index_mul_card (Subgroup.centralizer {x})]
    exact Nat.mul_le_mul_right _ (hS.2 x hx)
  have hpow_le : p ^ (∑ i ∈ Finset.range m, Module.finrank (ZMod p) (LinearMap.range (adW p x i))) *
      Nat.card (Subgroup.centralizer {x}) ≤ p ^ n * Nat.card (Subgroup.centralizer {x}) :=
    ((Nat.mul_le_mul_left _ hC_le).trans hm).trans hG_le
  have hpos : 0 < Nat.card (Subgroup.centralizer {x}) := Nat.card_pos
  have hpow := Nat.le_of_mul_le_mul_right hpow_le hpos
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow

/-- Left-normed bracket evaluation of a list of group elements in W (w.length - 1). -/
noncomputable def evalListW (p : ℕ) [NeZero p] : (w : List G) → W p G (w.length - 1)
  | [] => 0
  | [x] => piW p G 0 ⟨x, Subgroup.mem_top x⟩
  | x :: y :: rest =>
    let rec go : (k : ℕ) → W p G k → (rs : List G) → W p G (k + rs.length)
      | _, acc, [] => acc
      | k, acc, z :: zs =>
        Wcast (by simp; omega) (go (k + 1) (adW p z k acc) zs)
    Wcast (by simp) (go 0 (piW p G 0 ⟨x, Subgroup.mem_top x⟩) (y :: rest))

/-- W k is spanned over ZMod p by length-(k+1) left-normed brackets of elements of S. -/
theorem span_leftNormed_W_eq_top {p : ℕ} (hp : p.Prime) {S : Set G} (hgen : Subgroup.closure S = ⊤) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∀ k : ℕ, Submodule.span (ZMod p)
      { v : W p G k | ∃ (w : List G) (hw : w.length = k + 1), (∀ x ∈ w, x ∈ S) ∧
        Wcast (show w.length - 1 = k by omega) (evalListW p w) = v } = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k with
  | zero =>
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := exists_piW p 0 v
    have hg : (g : G) ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top g.1
    refine Subgroup.closure_induction
      (p := fun a _ => piW p G 0 ⟨a, Subgroup.mem_top a⟩ ∈ Submodule.span (ZMod p) _)
      ?_ ?_ ?_ ?_ hg
    · intro x hx
      refine Submodule.subset_span ⟨[x], rfl, fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, ?_⟩
      rfl
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have hmul : (⟨a * b, Subgroup.mem_top _⟩ : lcs G 0) = ⟨a, Subgroup.mem_top a⟩ * ⟨b, Subgroup.mem_top b⟩ := rfl
      rw [hmul, piW_mul]
      exact Submodule.add_mem _ ha hb
    · intro a _ ha
      have hinv : (⟨a⁻¹, Subgroup.mem_top _⟩ : lcs G 0) = (⟨a, Subgroup.mem_top a⟩ : lcs G 0)⁻¹ := rfl
      rw [hinv, piW_inv]
      exact Submodule.neg_mem _ ha
  | succ k ih =>
    let T := Submodule.span (ZMod p)
      { v : W p G (k + 1) | ∃ (w : List G) (hw : w.length = k + 2), (∀ x ∈ w, x ∈ S) ∧
        Wcast (show w.length - 1 = k + 1 by omega) (evalListW p w) = v }
    have had_mem : ∀ x ∈ S, ∀ u : W p G k, adW p x k u ∈ T := by
      intro x hx u
      have hu : u ∈ Submodule.span (ZMod p) _ := ih ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨w, hwlen, hwS, rfl⟩
        have hstep : adW p x k (Wcast (show w.length - 1 = k by omega) (evalListW p w)) =
            Wcast (show (w ++ [x]).length - 1 = k + 1 by simp [hwlen]) (evalListW p (w ++ [x])) := by
          cases w with
          | nil => simp at hwlen
          | cons a rest =>
            have hgo : ∀ (m : ℕ) (acc : W p G m) (rs : List G),
                Wcast (show m + (rs ++ [x]).length = m + rs.length + 1 by simp; omega)
                  (evalListW.go p m acc (rs ++ [x])) =
                adW p x (m + rs.length) (evalListW.go p m acc rs) := by
              intro m acc rs
              induction rs generalizing m acc with
              | nil =>
                simp only [List.nil_append, evalListW.go, List.length_nil, Nat.add_zero]
                rw [Wcast_trans, Wcast_rfl]
              | cons r rs ihgo =>
                simp only [List.cons_append, evalListW.go]
                rw [Wcast_trans]
                have h1 := ihgo (m + 1) (adW p r m acc)
                have h2 : Wcast (show m + 1 + (rs ++ [x]).length = m + (r :: rs).length + 1 by simp; omega)
                    (evalListW.go p (m + 1) (adW p r m acc) (rs ++ [x])) =
                    Wcast (show m + 1 + rs.length + 1 = m + (r :: rs).length + 1 by simp; omega)
                    (Wcast (show m + 1 + (rs ++ [x]).length = m + 1 + rs.length + 1 by simp; omega)
                      (evalListW.go p (m + 1) (adW p r m acc) (rs ++ [x]))) := by
                  rw [Wcast_trans]
                rw [h2, h1]
                exact (adW_Wcast p x (show m + 1 + rs.length = m + (r :: rs).length by simp; omega)
                  (evalListW.go p (m + 1) (adW p r m acc) rs)).symm
            cases rest with
            | nil =>
              have hk0 : k = 0 := by simp at hwlen; omega
              subst hk0
              simp only [List.cons_append, List.nil_append, evalListW, evalListW.go, Wcast_rfl]
            | cons b rs =>
              simp only [List.cons_append, evalListW]
              let a0 : lcs G 0 := ⟨a, Subgroup.mem_top a⟩
              have heq : 0 + (b :: rs).length = k := by simp at hwlen ⊢; omega
              rw [Wcast_trans, adW_Wcast p x heq, ← hgo 0 (piW p G 0 a0) (b :: rs), Wcast_trans, Wcast_trans]
              rfl
        rw [hstep]
        exact Submodule.subset_span ⟨w ++ [x], by simp [hwlen],
          fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact hwS y h1
            · simp at h2; exact h2 ▸ hx,
          rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
    have had_all : ∀ y : G, ∀ u : W p G k, adW p y k u ∈ T := by
      intro y
      have hy : y ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top y
      refine Subgroup.closure_induction (p := fun y _ => ∀ u : W p G k, adW p y k u ∈ T)
        ?_ ?_ ?_ ?_ hy
      · intro x hx u; exact had_mem x hx u
      · intro u
        have h0 : adW p (1 : G) k u = 0 := by
          obtain ⟨g, rfl⟩ := exists_piW p k u
          rw [adW_piW, piW_eq_zero_iff]
          change ⁅(g : G), (1 : G)⁆ ∈ QSubG p G (k + 1)
          simp
        rw [h0]; exact Submodule.zero_mem _
      · intro y1 y2 _ _ h1 h2 u
        have hmul : adW p (y1 * y2) k u = adW p y1 k u + adW p y2 k u := by
          rw [adW_eq_brW, adW_eq_brW, adW_eq_brW]
          have hpi : piW p G 0 ⟨y1 * y2, Subgroup.mem_top _⟩ =
              piW p G 0 ⟨y1, Subgroup.mem_top _⟩ + piW p G 0 ⟨y2, Subgroup.mem_top _⟩ := by
            exact piW_mul p 0 ⟨y1, Subgroup.mem_top _⟩ ⟨y2, Subgroup.mem_top _⟩
          rw [hpi, map_add, map_add]
        rw [hmul]; exact Submodule.add_mem _ (h1 u) (h2 u)
      · intro y1 _ h1 u
        have hinv : adW p y1⁻¹ k u = -(adW p y1 k u) := by
          rw [adW_eq_brW, adW_eq_brW]
          have hpi : piW p G 0 ⟨y1⁻¹, Subgroup.mem_top _⟩ = -(piW p G 0 ⟨y1, Subgroup.mem_top _⟩) := by
            exact piW_inv p 0 ⟨y1, Subgroup.mem_top _⟩
          rw [hpi, map_neg, map_neg]
        rw [hinv]; exact Submodule.neg_mem _ (h1 u)
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := exists_piW p (k + 1) v
    have hg : (g : G) ∈ Subgroup.closure { x | ∃ a ∈ lcs G k, ∃ b ∈ (⊤ : Subgroup G), ⁅a, b⁆ = x } := g.2
    refine Subgroup.closure_induction
      (p := fun a ha => piW p G (k + 1) ⟨a, ha⟩ ∈ T) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a, ha, b, _, rfl⟩
      have hstep := had_all b (piW p G k ⟨a, ha⟩)
      rwa [adW_piW] at hstep
    · exact Submodule.zero_mem _
    · intro a b ha hb hta htb
      have hmul : (⟨a * b, (lcs G (k + 1)).mul_mem ha hb⟩ : lcs G (k + 1)) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [hmul, piW_mul]; exact Submodule.add_mem _ hta htb
    · intro a ha hta
      have hinv : (⟨a⁻¹, (lcs G (k + 1)).inv_mem ha⟩ : lcs G (k + 1)) = (⟨a, ha⟩ : lcs G (k + 1))⁻¹ := rfl
      rw [hinv, piW_inv]; exact Submodule.neg_mem _ hta

/-! ## 4. Total finite-dimensional alternating Lie algebra Wtot over ZMod p -/

/-- Direct product of W 0, ..., W (c - 1) as a finite-dimensional ZMod p-vector space. -/
abbrev Wtot (p : ℕ) (G : Type) [Group G] (c : ℕ) :=
  (m : Fin c) → W p G m.1

/-- Homogeneous inclusion of W k into Wtot c as slot k when k < c, and the zero map when k ≥ c. -/
noncomputable def injW (p c : ℕ) [NeZero p] (k : ℕ) : W p G k →ₗ[ZMod p] Wtot p G c where
  toFun v m := if h : k = m.1 then Wcast h v else 0
  map_add' u v := by
    funext m; by_cases h : k = m.1 <;> simp [h, map_add]
  map_smul' r v := by
    funext m; by_cases h : k = m.1 <;> simp [h, map_smul]

/-- Single-slot bracket for Wtot. -/
noncomputable def brSlot (p c : ℕ) [NeZero p] (m : Fin c) :
    Wtot p G c →ₗ[ZMod p] Wtot p G c →ₗ[ZMod p] W p G m.1 where
  toFun u :=
    { toFun := fun v =>
        ∑ i : Fin c, ∑ j : Fin c,
          if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (u i) (v j)) else 0
      map_add' := fun v1 v2 => by
        simp only [Pi.add_apply, map_add]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i.1 + j.1 + 1 = m.1 <;> simp [h]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i.1 + j.1 + 1 = m.1 <;> simp [h] }
  map_add' u1 u2 := by
    refine LinearMap.ext fun v => ?_
    change (∑ i : Fin c, ∑ j : Fin c,
        if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (u1 i + u2 i) (v j)) else 0) =
      (∑ i : Fin c, ∑ j : Fin c,
        if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (u1 i) (v j)) else 0) +
      (∑ i : Fin c, ∑ j : Fin c,
        if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (u2 i) (v j)) else 0)
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i.1 + j.1 + 1 = m.1
    · simp only [h, ↓reduceDIte, map_add, LinearMap.add_apply]
    · simp [h]
  map_smul' r u := by
    refine LinearMap.ext fun v => ?_
    change (∑ i : Fin c, ∑ j : Fin c,
        if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (r • u i) (v j)) else 0) =
      r • (∑ i : Fin c, ∑ j : Fin c,
        if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (u i) (v j)) else 0)
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i.1 + j.1 + 1 = m.1
    · simp only [h, ↓reduceDIte, map_smul, LinearMap.smul_apply]
    · simp [h]

/-- Graded alternating Lie bracket on Wtot c. -/
noncomputable def brTot (p c : ℕ) [NeZero p] :
    Wtot p G c →ₗ[ZMod p] Wtot p G c →ₗ[ZMod p] Wtot p G c where
  toFun u :=
    { toFun := fun v m => brSlot p c m u v
      map_add' := fun v1 v2 => by funext m; exact map_add (brSlot p c m u) v1 v2
      map_smul' := fun r v => by funext m; exact map_smul (brSlot p c m u) r v }
  map_add' u1 u2 := by
    refine LinearMap.ext fun v => funext fun m => ?_
    exact congrArg (fun f => f v) (map_add (brSlot p c m) u1 u2)
  map_smul' r u := by
    refine LinearMap.ext fun v => funext fun m => ?_
    exact congrArg (fun f => f v) (map_smul (brSlot p c m) r u)

/-- Helper: characteristic-free sum cancellation for skew-symmetric F with zero diagonal. -/
theorem sum_skew_zero {α : Type*} [LinearOrder α] [Fintype α] {M : Type*} [AddCommGroup M]
    (F : α → α → M) (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F j i = -(F i j)) :
    ∑ i : α, ∑ j : α, F i j = 0 := by
  rw [← Fintype.sum_prod_type']
  let Slt := Finset.univ.filter (fun p : α × α => p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : α × α => p.2 < p.1)
  let Seq := Finset.univ.filter (fun p : α × α => p.1 = p.2)
  have hpart : (Finset.univ : Finset (α × α)) = Slt ∪ (Sgt ∪ Seq) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Slt, Sgt, Seq]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint Slt (Sgt ∪ Seq) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt, Seq] at h1 h2
    rcases h2 with h2 | h2
    · exact lt_asymm h1 h2
    · exact ne_of_lt h1 h2
  have hd2 : Disjoint Sgt Seq := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sgt, Seq] at h1 h2
    exact ne_of_gt h1 h2
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hSeq : ∑ p ∈ Seq, F p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Seq] at hp
    rw [hp, hdiag]
  have hSgt : ∑ p ∈ Sgt, F p.1 p.2 = -(∑ p ∈ Slt, F p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sgt, Slt] at hp ⊢
      exact hp
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ hp
      refine ⟨(j, i), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sgt, Slt] at hp ⊢
      exact hp
    · intro ⟨i, j⟩ _; exact hskew j i
  rw [hSeq, hSgt, add_zero, add_neg_cancel]

/-- Wtot is alternating in EVERY characteristic (including char 2). -/
theorem brTot_self (p c : ℕ) [NeZero p] (u : Wtot p G c) : brTot p c u u = 0 := by
  funext m
  change ∑ i : Fin c, ∑ j : Fin c,
    (if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (u i) (u j)) else 0) = 0
  let F (i j : Fin c) : W p G m.1 :=
    if h : i.1 + j.1 + 1 = m.1 then Wcast h (brW p i.1 j.1 (u i) (u j)) else 0
  refine sum_skew_zero F ?_ ?_
  · intro i
    dsimp only [F]
    by_cases h : i.1 + i.1 + 1 = m.1
    · simp only [h, ↓reduceDIte, brW_self, map_zero]
    · simp [h]
  · intro i j
    dsimp only [F]
    by_cases h : i.1 + j.1 + 1 = m.1
    · have h' : j.1 + i.1 + 1 = m.1 := by omega
      simp only [h, h', ↓reduceDIte]
      rw [brW_antisym p i.1 j.1 (u i) (u j), Wcast_trans, map_neg]
    · have h' : ¬ j.1 + i.1 + 1 = m.1 := by omega
      simp [h, h']

theorem brTot_antisym (p c : ℕ) [NeZero p] (u v : Wtot p G c) :
    brTot p c u v = -(brTot p c v u) := by
  have h := brTot_self p c (u + v)
  rw [map_add (brTot p c (u + v)), map_add (brTot p c), LinearMap.add_apply, LinearMap.add_apply,
      brTot_self, brTot_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Wtot satisfies the Jacobi identity (directly from Hall-Witt on W). -/
theorem brTot_jacobi (p c : ℕ) [NeZero p] (u v w : Wtot p G c) :
    brTot p c u (brTot p c v w) =
    brTot p c (brTot p c u v) w - brTot p c (brTot p c u w) v := by
  -- Equivalent to cyclic Jacobi sum = 0
  have hcyc : brTot p c (brTot p c u v) w + brTot p c (brTot p c v w) u +
      brTot p c (brTot p c w u) v = 0 := by
    funext m
    -- Helper: expand brSlot m (brTot a b) d as triple sum
    have hexp : ∀ a b d : Wtot p G c,
        brSlot p c m (brTot p c a b) d =
        ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c,
          if h : i.1 + j.1 + k.1 + 2 = m.1 then
            Wcast (show i.1 + j.1 + 1 + k.1 + 1 = m.1 by omega)
              (brW p (i.1 + j.1 + 1) k.1 (brW p i.1 j.1 (a i) (b j)) (d k))
          else 0 := by
      intro a b d
      change ∑ r : Fin c, ∑ k : Fin c,
        (if hrk : r.1 + k.1 + 1 = m.1 then
          Wcast hrk (brW p r.1 k.1 (∑ i : Fin c, ∑ j : Fin c,
            if hij : i.1 + j.1 + 1 = r.1 then Wcast hij (brW p i.1 j.1 (a i) (b j)) else 0) (d k))
        else 0) = _
      have hinner : ∀ (r k : Fin c),
          (if hrk : r.1 + k.1 + 1 = m.1 then
            Wcast hrk (brW p r.1 k.1 (∑ i : Fin c, ∑ j : Fin c,
              if hij : i.1 + j.1 + 1 = r.1 then Wcast hij (brW p i.1 j.1 (a i) (b j)) else 0) (d k))
          else 0) =
          ∑ i : Fin c, ∑ j : Fin c,
            if hrk : r.1 + k.1 + 1 = m.1 then
              if hij : i.1 + j.1 + 1 = r.1 then
                Wcast (show i.1 + j.1 + 1 + k.1 + 1 = m.1 by omega)
                  (brW p (i.1 + j.1 + 1) k.1 (brW p i.1 j.1 (a i) (b j)) (d k))
              else 0
            else 0 := by
        intro r k
        by_cases hrk : r.1 + k.1 + 1 = m.1
        · simp only [hrk, ↓reduceDIte]
          rw [map_sum, LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i.1 + j.1 + 1 = r.1
          · simp only [hij, ↓reduceDIte]
            exact brW_Wcast_left hij hrk (brW p i.1 j.1 (a i) (b j)) (d k)
          · simp [hij]
        · simp [hrk]
      simp_rw [hinner]
      -- Swap summation order: (r, k, i, j) -> (i, j, k, r)
      rw [Finset.sum_comm]
      calc ∑ k : Fin c, ∑ r : Fin c, ∑ i : Fin c, ∑ j : Fin c, _
          = ∑ k : Fin c, ∑ i : Fin c, ∑ r : Fin c, ∑ j : Fin c, _ :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : Fin c, ∑ i : Fin c, ∑ j : Fin c, ∑ r : Fin c, _ :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin c, ∑ k : Fin c, ∑ j : Fin c, ∑ r : Fin c, _ := Finset.sum_comm
        _ = ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c, ∑ r : Fin c, _ :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c,
            (if h : i.1 + j.1 + k.1 + 2 = m.1 then
              Wcast (show i.1 + j.1 + 1 + k.1 + 1 = m.1 by omega)
                (brW p (i.1 + j.1 + 1) k.1 (brW p i.1 j.1 (a i) (b j)) (d k))
            else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          by_cases h : i.1 + j.1 + k.1 + 2 = m.1
          · have hlt : i.1 + j.1 + 1 < c := by omega
            let r0 : Fin c := ⟨i.1 + j.1 + 1, hlt⟩
            rw [Finset.sum_eq_single r0]
            · have hr0 : i.1 + j.1 + 1 + k.1 + 1 = m.1 := by omega
              simp [r0, h, hr0]
            · intro r _ hne
              by_cases hrk : r.1 + k.1 + 1 = m.1
              · have hij : ¬ i.1 + j.1 + 1 = r.1 := by
                  intro heq; apply hne; ext; exact heq.symm
                simp [hrk, hij]
              · simp [hrk]
            · intro hnot; exact absurd (Finset.mem_univ r0) hnot
          · simp only [h, ↓reduceDIte]
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hrk : r.1 + k.1 + 1 = m.1
            · have hij : ¬ i.1 + j.1 + 1 = r.1 := by omega
              simp [hrk, hij]
            · simp [hrk]
    change brSlot p c m (brTot p c u v) w + brSlot p c m (brTot p c v w) u +
      brSlot p c m (brTot p c w u) v = 0
    rw [hexp u v w, hexp v w u, hexp w u v]
    -- Reindex second sum (j, k, i) -> (i, j, k) and third sum (k, i, j) -> (i, j, k)
    have hs2 : (∑ j : Fin c, ∑ k : Fin c, ∑ i : Fin c,
          if h : j.1 + k.1 + i.1 + 2 = m.1 then
            Wcast (show j.1 + k.1 + 1 + i.1 + 1 = m.1 by omega)
              (brW p (j.1 + k.1 + 1) i.1 (brW p j.1 k.1 (v j) (w k)) (u i))
          else 0) =
        ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c,
          if h : i.1 + j.1 + k.1 + 2 = m.1 then
            Wcast (show j.1 + k.1 + 1 + i.1 + 1 = m.1 by omega)
              (brW p (j.1 + k.1 + 1) i.1 (brW p j.1 k.1 (v j) (w k)) (u i))
          else 0 := by
      calc _ = ∑ j : Fin c, ∑ i : Fin c, ∑ k : Fin c, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c, _ := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          by_cases h : i.1 + j.1 + k.1 + 2 = m.1
          · have h' : j.1 + k.1 + i.1 + 2 = m.1 := by omega
            simp [h, h']
          · have h' : ¬ j.1 + k.1 + i.1 + 2 = m.1 := by omega
            simp [h, h']
    have hs3 : (∑ k : Fin c, ∑ i : Fin c, ∑ j : Fin c,
          if h : k.1 + i.1 + j.1 + 2 = m.1 then
            Wcast (show k.1 + i.1 + 1 + j.1 + 1 = m.1 by omega)
              (brW p (k.1 + i.1 + 1) j.1 (brW p k.1 i.1 (w k) (u i)) (v j))
          else 0) =
        ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c,
          if h : i.1 + j.1 + k.1 + 2 = m.1 then
            Wcast (show k.1 + i.1 + 1 + j.1 + 1 = m.1 by omega)
              (brW p (k.1 + i.1 + 1) j.1 (brW p k.1 i.1 (w k) (u i)) (v j))
          else 0 := by
      calc _ = ∑ i : Fin c, ∑ k : Fin c, ∑ j : Fin c, _ := Finset.sum_comm
        _ = ∑ i : Fin c, ∑ j : Fin c, ∑ k : Fin c, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          by_cases h : i.1 + j.1 + k.1 + 2 = m.1
          · have h' : k.1 + i.1 + j.1 + 2 = m.1 := by omega
            simp [h, h']
          · have h' : ¬ k.1 + i.1 + j.1 + 2 = m.1 := by omega
            simp [h, h']
    rw [hs2, hs3]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h : i.1 + j.1 + k.1 + 2 = m.1
    · simp only [h, ↓reduceDIte]
      have hj := congrArg (Wcast h) (brW_jacobi p i.1 j.1 k.1 (u i) (v j) (w k))
      simp only [map_add, map_zero, Wcast_trans] at hj
      exact hj
    · simp [h]
  have h1 : brTot p c u (brTot p c v w) = -(brTot p c (brTot p c v w) u) := brTot_antisym p c u _
  have h2 : brTot p c (brTot p c w u) v = -(brTot p c (brTot p c u w) v) := by
    rw [brTot_antisym p c w u, map_neg, LinearMap.neg_apply]
  rw [h2] at hcyc
  rw [h1]
  have h3 := eq_neg_of_add_eq_zero_left (show brTot p c (brTot p c u v) w + -(brTot p c (brTot p c u w) v) +
      brTot p c (brTot p c v w) u = 0 by abel_nf at hcyc ⊢; exact hcyc)
  rw [sub_eq_add_neg]
  exact h3.symm

/-- Degree-homogeneous evaluation of brTot on injW. -/
theorem brTot_injW (p c : ℕ) [NeZero p] (i j : ℕ) (u : W p G i) (v : W p G j) :
    brTot p c (injW p c i u) (injW p c j v) = injW p c (i + j + 1) (brW p i j u v) := by
  funext m
  change ∑ a : Fin c, ∑ b : Fin c,
    (if h : a.1 + b.1 + 1 = m.1 then
      Wcast h (brW p a.1 b.1 (injW p c i u a) (injW p c j v b)) else 0) =
    if h : i + j + 1 = m.1 then Wcast h (brW p i j u v) else 0
  by_cases hm : i + j + 1 = m.1
  · simp only [hm, ↓reduceDIte]
    have hi : i < c := by omega
    have hj : j < c := by omega
    let a0 : Fin c := ⟨i, hi⟩
    let b0 : Fin c := ⟨j, hj⟩
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single b0]
      · simp [a0, b0, hm, injW, Wcast_rfl]
      · intro b _ hne
        have hjb : ¬ j = b.1 := fun e => hne (Fin.ext e.symm)
        simp [injW, hjb]
      · intro hnot; exact absurd (Finset.mem_univ b0) hnot
    · intro a _ hne
      have hia : ¬ i = a.1 := fun e => hne (Fin.ext e.symm)
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [injW, hia]
    · intro hnot; exact absurd (Finset.mem_univ a0) hnot
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hia : i = a.1
    · by_cases hjb : j = b.1
      · have : ¬ a.1 + b.1 + 1 = m.1 := by omega
        simp [this]
      · simp [injW, hjb]
    · simp [injW, hia]

/-- Right adjoint on Wtot for a group element x ∈ G. -/
noncomputable def adTot (p c : ℕ) [NeZero p] (x : G) :
    Wtot p G c →ₗ[ZMod p] Wtot p G c where
  toFun u := brTot p c u (injW p c 0 (piW p G 0 ⟨x, Subgroup.mem_top x⟩))
  map_add' u v := by simp [map_add]
  map_smul' r u := by simp [map_smul]

/-- Rank bound on Wtot: finrank (range (adTot x)) ≤ n for every x ∈ S. -/
theorem finrank_adTot_le [Finite G] {p n c : ℕ} (hp : p.Prime)
    {S : Set G} (hS : SmallGenerators p n S) {x : G} (hx : x ∈ S) :
    haveI : Fact p.Prime := ⟨hp⟩
    Module.finrank (ZMod p) (LinearMap.range (adTot p c x)) ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype G := Fintype.ofFinite G
  -- Embed range (adTot x) into ∀ m : Fin c, (if m = 0 then PUnit else range (adW x (m-1)))
  -- Even simpler: compare cardinalities via Fintype.card!
  have hslot : ∀ (u : Wtot p G c) (m : Fin c),
      (adTot p c x u) m =
        if h : 0 < m.1 then
          Wcast (show (m.1 - 1) + 1 = m.1 by omega) (adW p x (m.1 - 1) (u ⟨m.1 - 1, by omega⟩))
        else 0 := by
    intro u m
    change ∑ a : Fin c, ∑ b : Fin c,
      (if hab : a.1 + b.1 + 1 = m.1 then
        Wcast hab (brW p a.1 b.1 (u a) (injW p c 0 (piW p G 0 ⟨x, Subgroup.mem_top x⟩) b)) else 0) = _
    by_cases hm : 0 < m.1
    · simp only [hm, ↓reduceDIte]
      let a0 : Fin c := ⟨m.1 - 1, by omega⟩
      let b0 : Fin c := ⟨0, by omega⟩
      rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single b0]
        · have hab : a0.1 + b0.1 + 1 = m.1 := by dsimp [a0, b0]; omega
          simp only [hab, ↓reduceDIte]
          have hinj : injW p c 0 (piW p G 0 ⟨x, Subgroup.mem_top x⟩) b0 = piW p G 0 ⟨x, Subgroup.mem_top x⟩ := by
            simp [injW, b0, Wcast_rfl]
          rw [hinj, adW_eq_brW, Wcast_trans]
        · intro b _ hne
          have hb0 : ¬ (0 : ℕ) = b.1 := fun e => hne (Fin.ext e.symm)
          simp [injW, hb0]
        · intro hnot; exact absurd (Finset.mem_univ b0) hnot
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb0 : (0 : ℕ) = b.1
        · have : ¬ a.1 + b.1 + 1 = m.1 := by
            intro heq; apply hne; ext; dsimp [a0]; omega
          simp [this]
        · simp [injW, hb0]
      · intro hnot; exact absurd (Finset.mem_univ a0) hnot
    · simp only [hm, ↓reduceDIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have : ¬ a.1 + b.1 + 1 = m.1 := by omega
      simp [this]
  -- Define injective map from LinearMap.range (adTot x) into ∀ i : Fin c, LinearMap.range (adW x i)
  let emb : LinearMap.range (adTot p c x) → (i : Fin c) → LinearMap.range (adW p x i.1) :=
    fun v i =>
      if h : i.1 + 1 < c then
        ⟨Wcast (show i.1 + 1 = i.1 + 1 by rfl) (v.1 ⟨i.1 + 1, h⟩), by
          obtain ⟨u, hu⟩ := v.2
          refine ⟨u i, ?_⟩
          have hs := hslot u ⟨i.1 + 1, h⟩
          simp only [Nat.succ_pos, ↓reduceDIte] at hs
          rw [← hu, hs, Wcast_rfl]
          have hcast : ∀ (k : ℕ) (hk : k = i.1) (hk' : k < c),
              adW p x i.1 (u i) = Wcast (by omega) (adW p x k (u ⟨k, hk'⟩)) := by
            intro k hk hk'; subst hk; rfl
          exact hcast (i.1 + 1 - 1) (Nat.add_sub_cancel i.1 1) (by omega)⟩
      else 0
  have hemb_inj : Function.Injective emb := by
    intro v1 v2 heq
    ext m
    obtain ⟨u1, hu1⟩ := v1.2
    obtain ⟨u2, hu2⟩ := v2.2
    by_cases hm : 0 < m.1
    · let i : Fin c := ⟨m.1 - 1, by omega⟩
      have hi : i.1 + 1 < c := by dsimp [i]; omega
      have hval := congrArg (fun f => (f i).1) heq
      simp only [emb, hi, ↓reduceDIte, Wcast_rfl] at hval
      have hm_eq : (⟨i.1 + 1, hi⟩ : Fin c) = m := by ext; dsimp [i]; omega
      have hfin_eq : ∀ (m1 m2 : Fin c), m1 = m2 → v1.1 m1 = v2.1 m1 → v1.1 m2 = v2.1 m2 := by
        intro m1 m2 h; subst h; exact id
      exact hfin_eq ⟨i.1 + 1, hi⟩ m hm_eq hval
    · rw [← hu1, ← hu2, hslot u1 m, hslot u2 m]
      simp [hm]
  have : Fintype (LinearMap.range (adTot p c x)) := Fintype.ofFinite _
  have : ∀ i : Fin c, Fintype (LinearMap.range (adW p x i.1)) := fun _ => Fintype.ofFinite _
  have hcard_le : Fintype.card (LinearMap.range (adTot p c x)) ≤
      ∏ i : Fin c, Fintype.card (LinearMap.range (adW p x i.1)) := by
    rw [← Fintype.card_pi]
    exact Fintype.card_le_of_injective emb hemb_inj
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hcard_le
  have hprod_eq : (∏ i : Fin c, Fintype.card (LinearMap.range (adW p x i.1))) =
      p ^ (∑ i ∈ Finset.range c, Module.finrank (ZMod p) (LinearMap.range (adW p x i))) := by
    have h1 : ∀ i : Fin c, Fintype.card (LinearMap.range (adW p x i.1)) =
        p ^ Module.finrank (ZMod p) (LinearMap.range (adW p x i.1)) := fun i => by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    simp_rw [h1]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => Module.finrank (ZMod p) (LinearMap.range (adW p x i))) c
  rw [hprod_eq] at hcard_le
  have hle_sum := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
  exact hle_sum.trans (sum_finrank_adW_le hp hS hx c)

end PGroupToW

/-! ## 5. Half B: Finite-dimensional alternating Lie algebra -> Lex Content GradedLieRing d -/

section LexContentDegeneration

/-- Strict lexicographic order on Content d. -/
def lexLt {d : ℕ} (α β : Content d) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → α j = β j) ∧ α i < β i

def lexLe {d : ℕ} (α β : Content d) : Prop :=
  α = β ∨ lexLt α β

theorem lexLt_irrefl {d : ℕ} (α : Content d) : ¬ lexLt α α := by
  rintro ⟨i, _, hi⟩; omega

theorem lexLt_trans {d : ℕ} {α β γ : Content d} (h1 : lexLt α β) (h2 : lexLt β γ) :
    lexLt α γ := by
  obtain ⟨i1, heq1, hlt1⟩ := h1
  obtain ⟨i2, heq2, hlt2⟩ := h2
  rcases lt_trichotomy i1 i2 with h | h | h
  · refine ⟨i1, fun j hj => (heq1 j hj).trans (heq2 j (lt_trans hj h)), ?_⟩
    rw [← heq2 i1 h]; exact hlt1
  · subst h
    exact ⟨i1, fun j hj => (heq1 j hj).trans (heq2 j hj), lt_trans hlt1 hlt2⟩
  · refine ⟨i2, fun j hj => (heq1 j (lt_trans hj h)).trans (heq2 j hj), ?_⟩
    rw [heq1 i2 h]; exact hlt2

theorem lexLt_trichotomy {d : ℕ} (α β : Content d) :
    lexLt α β ∨ α = β ∨ lexLt β α := by
  by_cases heq : α = β
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ i : Fin d, α i ≠ β i := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    have hexN : ∃ k : ℕ, ∃ hk : k < d, α ⟨k, hk⟩ ≠ β ⟨k, hk⟩ := by
      obtain ⟨⟨k, hk⟩, hne⟩ := hex; exact ⟨k, hk, hne⟩
    let k0 := Nat.find hexN
    have hk0_spec := Nat.find_spec hexN
    obtain ⟨hk0_lt, hne0⟩ := hk0_spec
    let i0 : Fin d := ⟨k0, hk0_lt⟩
    have hprev : ∀ j : Fin d, j < i0 → α j = β j := by
      intro j hj
      by_contra hne
      have hle : k0 ≤ j.1 := Nat.find_min' hexN ⟨j.2, hne⟩
      have hlt : j.1 < k0 := hj
      omega
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact Or.inl ⟨i0, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨i0, fun j hj => (hprev j hj).symm, hgt⟩)

theorem lexLe_trans {d : ℕ} {α β γ : Content d} (h1 : lexLe α β) (h2 : lexLe β γ) :
    lexLe α γ := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lexLt_trans h1 h2)

theorem lexLt_of_lexLt_of_lexLe {d : ℕ} {α β γ : Content d} (h1 : lexLt α β) (h2 : lexLe β γ) :
    lexLt α γ := by
  rcases h2 with rfl | h2
  · exact h1
  · exact lexLt_trans h1 h2

theorem lexLt_add_left {d : ℕ} {α1 α2 : Content d} (β : Content d) (h : lexLt α1 α2) :
    lexLt (cAdd α1 β) (cAdd α2 β) := by
  obtain ⟨i, heq, hlt⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp [cAdd, heq j hj]
  · simp [cAdd]; omega

theorem lexLt_add_right {d : ℕ} (α : Content d) {β1 β2 : Content d} (h : lexLt β1 β2) :
    lexLt (cAdd α β1) (cAdd α β2) := by
  rw [cAdd_comm α β1, cAdd_comm α β2]
  exact lexLt_add_left α h

theorem lexLe_add {d : ℕ} {α1 α2 β1 β2 : Content d} (h1 : lexLe α1 α2) (h2 : lexLe β1 β2) :
    lexLe (cAdd α1 β1) (cAdd α2 β2) := by
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (lexLt_add_right _ h2)
  · rcases h2 with rfl | h2
    · exact Or.inr (lexLt_add_left _ h1)
    · exact Or.inr (lexLt_trans (lexLt_add_left _ h1) (lexLt_add_right _ h2))

theorem lexLt_add_of_lt_le {d : ℕ} {α1 α2 β1 β2 : Content d}
    (h1 : lexLt α1 α2) (h2 : lexLe β1 β2) : lexLt (cAdd α1 β1) (cAdd α2 β2) := by
  rcases h2 with rfl | h2
  · exact lexLt_add_left _ h1
  · exact lexLt_trans (lexLt_add_left _ h1) (lexLt_add_right _ h2)

/-- Strict total order on Content d combining (cDeg α, lex α). -/
def cOrderLt {d : ℕ} (α β : Content d) : Prop :=
  cDeg α < cDeg β ∨ (cDeg α = cDeg β ∧ lexLt α β)

theorem cOrderLt_irrefl {d : ℕ} (α : Content d) : ¬ cOrderLt α α := by
  rintro (h | ⟨_, h⟩)
  · omega
  · exact lexLt_irrefl α h

theorem cOrderLt_trans {d : ℕ} {α β γ : Content d} (h1 : cOrderLt α β) (h2 : cOrderLt β γ) :
    cOrderLt α γ := by
  rcases h1 with h1 | ⟨e1, h1⟩
  · rcases h2 with h2 | ⟨e2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
  · rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lexLt_trans h1 h2⟩

theorem cOrderLt_trichotomy {d : ℕ} (α β : Content d) :
    cOrderLt α β ∨ α = β ∨ cOrderLt β α := by
  rcases lt_trichotomy (cDeg α) (cDeg β) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lexLt_trichotomy α β with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Finite set of all contents bounded coordinatewise by γ. -/
def subContents {d : ℕ} (γ : Content d) : Finset (Content d) :=
  Fintype.piFinset (fun i : Fin d => Finset.range (γ i + 1))

theorem mem_subContents_iff {d : ℕ} {γ α : Content d} :
    α ∈ subContents γ ↔ ∀ i : Fin d, α i ≤ γ i := by
  simp [subContents, Fintype.mem_piFinset]

theorem cAdd_cSub_of_mem {d : ℕ} {γ α : Content d} (h : α ∈ subContents γ) :
    cAdd α (cSub γ α) = γ := by
  funext i
  have hi := mem_subContents_iff.mp h i
  simp [cAdd, cSub]; omega

theorem cSub_mem_subContents {d : ℕ} {γ α : Content d} :
    cSub γ α ∈ subContents γ := by
  rw [mem_subContents_iff]; intro i; simp [cSub]

theorem cSub_cSub_of_mem {d : ℕ} {γ α : Content d} (h : α ∈ subContents γ) :
    cSub γ (cSub γ α) = α := by
  funext i
  have hi := mem_subContents_iff.mp h i
  simp [cSub]; omega

/-- Finite set of all contents of degree ≤ c. -/
def boundedContents (d c : ℕ) : Finset (Content d) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (c + 1))).filter (fun α => cDeg α ≤ c)

theorem mem_boundedContents {d c : ℕ} {α : Content d} (h : cDeg α ≤ c) :
    α ∈ boundedContents d c := by
  rw [boundedContents, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => Finset.mem_range.mpr ?_, h⟩
  have := coord_le_cDeg α i
  omega

/-- Evaluation of a binary bracket tree in Wtot using generators genW : Fin d → Wtot. -/
noncomputable def evalTreeW {p c d : ℕ} [NeZero p] {G : Type} [Group G]
    (genW : Fin d → Wtot p G c) : Tree d → Wtot p G c
  | Tree.leaf b => genW b
  | Tree.node t1 t2 => brTot p c (evalTreeW genW t1) (evalTreeW genW t2)

/-- Each tree t evaluates in Wtot to a vector supported purely in slot (cDeg t.content - 1). -/
theorem evalTreeW_slot {p c d : ℕ} [NeZero p] {G : Type} [Group G]
    (gs : Fin d → G) :
    let genW : Fin d → Wtot p G c := fun b => injW p c 0 (piW p G 0 ⟨gs b, Subgroup.mem_top _⟩)
    ∀ (t : Tree d) (m : Fin c), m.1 + 1 ≠ cDeg t.content → evalTreeW genW t m = 0 := by
  intro genW t
  induction t with
  | leaf b =>
    intro m hm
    have hdeg : cDeg (Tree.leaf b).content = 1 := cDeg_unit b
    rw [hdeg] at hm
    have h0 : ¬ (0 : ℕ) = m.1 := by omega
    simp [evalTreeW, genW, injW, h0]
  | node t1 t2 ih1 ih2 =>
    intro m hm
    simp only [evalTreeW]
    change ∑ i : Fin c, ∑ j : Fin c,
      (if h : i.1 + j.1 + 1 = m.1 then
        Wcast h (brW p i.1 j.1 (evalTreeW genW t1 i) (evalTreeW genW t2 j)) else 0) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : i.1 + j.1 + 1 = m.1
    · by_cases hi : i.1 + 1 = cDeg t1.content
      · by_cases hj : j.1 + 1 = cDeg t2.content
        · have : m.1 + 1 = cDeg (Tree.node t1 t2).content := by
            simp only [Tree.content, cDeg_add]; omega
          exact absurd this hm
        · rw [ih2 j hj]; simp [h]
      · rw [ih1 i hi]; simp [h]
    · simp [h]

/-- Left-normed word evaluation in Wtot matches evalListW in slot (w.length - 1). -/
theorem evalTreeW_comb_eq_injW {p c d : ℕ} [NeZero p] {G : Type} [Group G]
    (gs : Fin d → G) :
    let genW : Fin d → Wtot p G c := fun b => injW p c 0 (piW p G 0 ⟨gs b, Subgroup.mem_top _⟩)
    ∀ (a : Fin d) (rest : List (Fin d)),
      let t := rest.foldl (fun acc b => Tree.node acc (Tree.leaf b)) (Tree.leaf a)
      evalTreeW genW t = injW p c rest.length
        (Wcast (show ((a :: rest).map gs).length - 1 = rest.length by simp)
          (evalListW p ((a :: rest).map gs))) := by
  intro genW a rest
  have hgo : ∀ (k : ℕ) (accT : Tree d) (accW : W p G k) (rs : List (Fin d)),
      evalTreeW genW accT = injW p c k accW →
      evalTreeW genW (rs.foldl (fun acc b => Tree.node acc (Tree.leaf b)) accT) =
      injW p c (k + rs.length) (Wcast (by simp) (evalListW.go p k accW (rs.map gs))) := by
    intro k accT accW rs
    induction rs generalizing k accT accW with
    | nil =>
      intro h
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero, Wcast_rfl]
      exact h
    | cons r rs ih =>
      intro h
      simp only [List.foldl_cons, List.length_cons]
      have hstep : evalTreeW genW (Tree.node accT (Tree.leaf r)) =
          injW p c (k + 1) (adW p (gs r) k accW) := by
        simp only [evalTreeW, h, genW, brTot_injW]
        funext m
        simp only [injW, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hm : k + 1 = m.1
        · simp only [hm, ↓reduceDIte, adW_eq_brW, Wcast_trans]
        · simp [hm]
      have hres := ih (k + 1) (Tree.node accT (Tree.leaf r)) (adW p (gs r) k accW) hstep
      rw [hres]
      funext m
      simp only [injW, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hm : k + 1 + rs.length = m.1
      · have hm' : k + (rs.length + 1) = m.1 := by omega
        simp only [hm, hm', ↓reduceDIte, Wcast_trans]
        change Wcast (show k + 1 + (rs.map gs).length = m.1 by simp; omega)
            (evalListW.go p (k + 1) (adW p (gs r) k accW) (rs.map gs)) =
          Wcast (show k + (gs r :: rs.map gs).length = m.1 by simp; omega)
            (evalListW.go p k accW (gs r :: rs.map gs))
        simp only [evalListW.go, Wcast_trans]
      · have hm' : ¬ k + (rs.length + 1) = m.1 := by omega
        simp [hm, hm']
  cases rest with
  | nil =>
    change injW p c 0 (piW p G 0 ⟨gs a, Subgroup.mem_top _⟩) =
      injW p c 0 (Wcast rfl (evalListW p [gs a]))
    simp [evalListW, Wcast_rfl]
  | cons b rs =>
    have h0 := hgo 0 (Tree.leaf a) (piW p G 0 ⟨gs a, Subgroup.mem_top _⟩) (b :: rs) rfl
    simp only [List.foldl_cons, List.length_cons] at h0 ⊢
    rw [h0]
    funext m
    simp only [injW, LinearMap.coe_mk, AddHom.coe_mk, Nat.zero_add]
    by_cases hm' : rs.length + 1 = m.1
    · simp only [hm', ↓reduceDIte, Wcast_trans]
      change Wcast (show 0 + (gs b :: rs.map gs).length = m.1 by simp; omega)
          (evalListW.go p 0 (piW p G 0 ⟨gs a, Subgroup.mem_top _⟩) (gs b :: rs.map gs)) =
        Wcast (show (gs a :: gs b :: rs.map gs).length - 1 = m.1 by simp; omega)
          (evalListW p (gs a :: gs b :: rs.map gs))
      simp only [evalListW, Wcast_trans]
    · simp [hm']

/- Build the lexicographic content-graded Lie ring from Wtot and generators gs : Fin d → G. -/
section BuildGradedLieRing

variable {p c d : ℕ} [NeZero p] {G : Type} [Group G] (gs : Fin d → G)

noncomputable def genW : Fin d → Wtot p G c :=
  fun b => injW p c 0 (piW p G 0 ⟨gs b, Subgroup.mem_top _⟩)

/-- Same-degree lex-filtration submodule F_le α ≤ Wtot. -/
noncomputable def F_le (α : Content d) : Submodule (ZMod p) (Wtot p G c) :=
  Submodule.span (ZMod p)
    { v : Wtot p G c | ∃ t : Tree d, cDeg t.content = cDeg α ∧ lexLe t.content α ∧ evalTreeW (genW gs) t = v }

/-- Strict same-degree lex-filtration submodule F_lt α ≤ Wtot. -/
noncomputable def F_lt (α : Content d) : Submodule (ZMod p) (Wtot p G c) :=
  Submodule.span (ZMod p)
    { v : Wtot p G c | ∃ t : Tree d, cDeg t.content = cDeg α ∧ lexLt t.content α ∧ evalTreeW (genW gs) t = v }

theorem F_lt_le_F_le (α : Content d) : F_lt (p := p) (c := c) gs α ≤ F_le (p := p) (c := c) gs α := by
  apply Submodule.span_mono
  rintro v ⟨t, hdeg, hlt, rfl⟩
  exact ⟨t, hdeg, Or.inr hlt, rfl⟩

theorem F_le_le_F_lt_of_lexLt {α β : Content d} (hdeg : cDeg α = cDeg β) (hlt : lexLt α β) :
    F_le (p := p) (c := c) gs α ≤ F_lt (p := p) (c := c) gs β := by
  apply Submodule.span_mono
  rintro v ⟨t, htdeg, htle, rfl⟩
  exact ⟨t, htdeg.trans hdeg, lexLt_of_lexLt_of_lexLe_rev htle hlt, rfl⟩
where
  lexLt_of_lexLt_of_lexLe_rev {a b e : Content d} (h1 : lexLe a b) (h2 : lexLt b e) : lexLt a e := by
    rcases h1 with rfl | h1
    · exact h2
    · exact lexLt_trans h1 h2

/-- Every vector in F_le α is supported purely in slot (cDeg α - 1). -/
theorem F_le_slot {α : Content d} {v : Wtot p G c} (hv : v ∈ F_le (p := p) (c := c) gs α)
    (m : Fin c) (hm : m.1 + 1 ≠ cDeg α) : v m = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨t, hdeg, _, rfl⟩
    exact evalTreeW_slot gs t m (hdeg.symm ▸ hm)
  · rfl
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro r x _ hx; simp [hx]

/-- F_le α = ⊥ whenever cDeg α > c (since every slot m : Fin c has m.1 + 1 ≤ c). -/
theorem F_le_eq_bot_of_cDeg_gt {α : Content d} (h : c < cDeg α) :
    F_le (p := p) (c := c) gs α = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  change v = 0
  funext m
  exact F_le_slot gs hv m (by omega)

/-- Filtration compatibility of brTot with F_le and F_lt. -/
theorem brTot_F_le_F_le {α β : Content d} {u v : Wtot p G c}
    (hu : u ∈ F_le (p := p) (c := c) gs α) (hv : v ∈ F_le (p := p) (c := c) gs β) :
    brTot p c u v ∈ F_le (p := p) (c := c) gs (cAdd α β) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨t1, hd1, hle1, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨t2, hd2, hle2, rfl⟩
      refine Submodule.subset_span ⟨Tree.node t1 t2, ?_, ?_, rfl⟩
      · simp [Tree.content, cDeg_add, hd1, hd2]
      · exact lexLe_add hle1 hle2
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

theorem brTot_F_lt_F_le {α β : Content d} {u v : Wtot p G c}
    (hu : u ∈ F_lt (p := p) (c := c) gs α) (hv : v ∈ F_le (p := p) (c := c) gs β) :
    brTot p c u v ∈ F_lt (p := p) (c := c) gs (cAdd α β) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨t1, hd1, hlt1, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨t2, hd2, hle2, rfl⟩
      refine Submodule.subset_span ⟨Tree.node t1 t2, ?_, ?_, rfl⟩
      · simp [Tree.content, cDeg_add, hd1, hd2]
      · exact lexLt_add_of_lt_le hlt1 hle2
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  · rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

theorem brTot_F_le_F_lt {α β : Content d} {u v : Wtot p G c}
    (hu : u ∈ F_le (p := p) (c := c) gs α) (hv : v ∈ F_lt (p := p) (c := c) gs β) :
    brTot p c u v ∈ F_lt (p := p) (c := c) gs (cAdd α β) := by
  rw [brTot_antisym, cAdd_comm]
  exact Submodule.neg_mem _ (brTot_F_lt_F_le gs hv hu)

/-- Associated graded piece Piece α = F_le α ⧸ F_lt α. -/
noncomputable abbrev F_ltSub (α : Content d) : Submodule (ZMod p) (F_le (p := p) (c := c) gs α) :=
  (F_lt (p := p) (c := c) gs α).comap (F_le (p := p) (c := c) gs α).subtype

abbrev Piece (α : Content d) : Type :=
  (F_le (p := p) (c := c) gs α) ⧸ (F_ltSub (p := p) (c := c) gs α)

noncomputable def mkPiece (α : Content d) (v : Wtot p G c) (hv : v ∈ F_le (p := p) (c := c) gs α) :
    Piece (p := p) (c := c) gs α :=
  Submodule.Quotient.mk ⟨v, hv⟩

theorem mkPiece_eq_zero_iff {α : Content d} (v : Wtot p G c) (hv : v ∈ F_le (p := p) (c := c) gs α) :
    mkPiece gs α v hv = 0 ↔ v ∈ F_lt (p := p) (c := c) gs α :=
  Submodule.Quotient.mk_eq_zero _

theorem mkPiece_congr {α : Content d} {u v : Wtot p G c} (h : u = v)
    (hu : u ∈ F_le (p := p) (c := c) gs α) (hv : v ∈ F_le (p := p) (c := c) gs α) :
    mkPiece gs α u hu = mkPiece gs α v hv := by
  subst h; rfl

/-- Bilinear bracket on homogeneous pieces Piece α × Piece β → Piece γ (when cAdd α β = γ). -/
noncomputable def brPieceTo {α β γ : Content d} (heq : cAdd α β = γ) :
    Piece (p := p) (c := c) gs α →ₗ[ZMod p] Piece (p := p) (c := c) gs β →ₗ[ZMod p]
      Piece (p := p) (c := c) gs γ := by
  let liftR (u : F_le (p := p) (c := c) gs α) :
      Piece (p := p) (c := c) gs β →ₗ[ZMod p] Piece (p := p) (c := c) gs γ :=
    Submodule.liftQ (F_ltSub gs β)
      { toFun := fun v => mkPiece gs γ (brTot p c u.1 v.1) (heq ▸ brTot_F_le_F_le gs u.2 v.2)
        map_add' := fun v1 v2 => by
          simp only [Submodule.coe_add, map_add]; rfl
        map_smul' := fun r v => by
          simp only [SetLike.val_smul, map_smul, RingHom.id_apply]; rfl }
      (by
        intro v hv
        rw [LinearMap.mem_ker]
        exact (mkPiece_eq_zero_iff gs _ _).mpr (heq ▸ brTot_F_le_F_lt gs u.2 hv))
  refine Submodule.liftQ (F_ltSub gs α)
    { toFun := liftR
      map_add' := fun u1 u2 => by
        refine LinearMap.ext fun v => ?_
        refine Submodule.Quotient.induction_on _ v (fun w => ?_)
        simp only [liftR, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, Submodule.coe_add, map_add]; rfl
      map_smul' := fun r u => by
        refine LinearMap.ext fun v => ?_
        refine Submodule.Quotient.induction_on _ v (fun w => ?_)
        simp only [liftR, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, SetLike.val_smul, map_smul, RingHom.id_apply]; rfl }
    (by
      intro u hu
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v => ?_
      refine Submodule.Quotient.induction_on _ v (fun w => ?_)
      simp only [liftR, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      exact (mkPiece_eq_zero_iff gs _ _).mpr (heq ▸ brTot_F_lt_F_le gs hu w.2))

theorem brPieceTo_mk {α β γ : Content d} (heq : cAdd α β = γ)
    (u : Wtot p G c) (hu : u ∈ F_le (p := p) (c := c) gs α)
    (v : Wtot p G c) (hv : v ∈ F_le (p := p) (c := c) gs β) :
    brPieceTo gs heq (mkPiece gs α u hu) (mkPiece gs β v hv) =
    mkPiece gs γ (brTot p c u v) (heq ▸ brTot_F_le_F_le gs hu hv) := rfl

theorem brPieceTo_self_eq {α β γ : Content d} (h : α = β) (heq : cAdd α β = γ)
    (x : (δ : Content d) → Piece (p := p) (c := c) gs δ) :
    brPieceTo gs heq (x α) (x β) = 0 := by
  subst h
  refine Submodule.Quotient.induction_on _ (x α) fun u => ?_
  change mkPiece gs γ (brTot p c u.1 u.1) _ = 0
  rw [mkPiece_congr gs (brTot_self p c u.1) _ (Submodule.zero_mem _)]
  exact (mkPiece_eq_zero_iff gs _ _).mpr (Submodule.zero_mem _)

theorem brPieceTo_antisym_eq {α β α' γ : Content d} (h : α' = α)
    (h1 : cAdd α β = γ) (h2 : cAdd β α' = γ)
    (x : (δ : Content d) → Piece (p := p) (c := c) gs δ) :
    brPieceTo gs h1 (x α) (x β) = -(brPieceTo gs h2 (x β) (x α')) := by
  subst h
  refine Submodule.Quotient.induction_on _ (x α') fun u =>
    Submodule.Quotient.induction_on _ (x β) fun v => ?_
  change mkPiece gs γ (brTot p c u.1 v.1) _ = -(mkPiece gs γ (brTot p c v.1 u.1) _)
  rw [mkPiece_congr gs (brTot_antisym p c u.1 v.1) _
    (Submodule.neg_mem _ (h2 ▸ brTot_F_le_F_le gs v.2 u.2))]
  rfl

theorem brPieceTo_nested_right {α β δ σ γ : Content d}
    (h1 : cAdd β δ = σ) (h2 : cAdd α σ = γ) (h3 : cAdd α (cAdd β δ) = γ)
    (q1 : Piece (p := p) (c := c) gs α) (q2 : Piece (p := p) (c := c) gs β)
    (q3 : Piece (p := p) (c := c) gs δ) :
    brPieceTo gs h2 q1 (brPieceTo gs h1 q2 q3) =
    brPieceTo gs h3 q1 (brPieceTo gs rfl q2 q3) := by
  subst h1; rfl

theorem brPieceTo_nested_left {α β δ σ γ : Content d}
    (h1 : cAdd α β = σ) (h2 : cAdd σ δ = γ) (h3 : cAdd (cAdd α β) δ = γ)
    (q1 : Piece (p := p) (c := c) gs α) (q2 : Piece (p := p) (c := c) gs β)
    (q3 : Piece (p := p) (c := c) gs δ) :
    brPieceTo gs h2 (brPieceTo gs h1 q1 q2) q3 =
    brPieceTo gs h3 (brPieceTo gs rfl q1 q2) q3 := by
  subst h1; rfl

/-- Carrier of the associated graded Lie ring: Π α : Content d, Piece α. -/
abbrev GrA : Type := (α : Content d) → Piece (p := p) (c := c) gs α

/-- Bracket on GrA = Π α, Piece α. -/
noncomputable def brGr (x y : GrA (p := p) (c := c) gs) (γ : Content d) :
    Piece (p := p) (c := c) gs γ :=
  ∑ α ∈ subContents γ,
    if h : α ∈ subContents γ then
      brPieceTo gs (cAdd_cSub_of_mem h) (x α) (y (cSub γ α))
    else 0

theorem brGr_add_left (x y z : GrA (p := p) (c := c) gs) :
    brGr gs (x + y) z = brGr gs x z + brGr gs y z := by
  funext γ
  simp only [brGr, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α h => ?_
  simp [h, map_add]

theorem brGr_add_right (x y z : GrA (p := p) (c := c) gs) :
    brGr gs x (y + z) = brGr gs x y + brGr gs x z := by
  funext γ
  simp only [brGr, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α h => ?_
  simp [h, map_add]

theorem brGr_zero_left (x : GrA (p := p) (c := c) gs) : brGr gs 0 x = 0 := by
  funext γ; simp [brGr]

theorem brGr_zero_right (x : GrA (p := p) (c := c) gs) : brGr gs x 0 = 0 := by
  funext γ; simp [brGr]

theorem brGr_neg_left (x y : GrA (p := p) (c := c) gs) :
    brGr gs (-x) y = -(brGr gs x y) := by
  funext γ
  simp only [brGr, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α h => ?_
  simp [h, map_neg]

theorem brGr_neg_right (x y : GrA (p := p) (c := c) gs) :
    brGr gs x (-y) = -(brGr gs x y) := by
  funext γ
  simp only [brGr, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α h => ?_
  simp [h, map_neg]

/-- Characteristic-free alternating property brGr x x = 0 via involution α ↦ cSub γ α. -/
theorem brGr_self (x : GrA (p := p) (c := c) gs) : brGr gs x x = 0 := by
  classical
  funext γ
  change ∑ α ∈ subContents γ,
    (if h : α ∈ subContents γ then brPieceTo gs (cAdd_cSub_of_mem h) (x α) (x (cSub γ α)) else 0) = 0
  let F (α : Content d) : Piece (p := p) (c := c) gs γ :=
    if h : α ∈ subContents γ then brPieceTo gs (cAdd_cSub_of_mem h) (x α) (x (cSub γ α)) else 0
  let Slt := (subContents γ).filter (fun α => lexLt α (cSub γ α))
  let Sgt := (subContents γ).filter (fun α => lexLt (cSub γ α) α)
  let Seq := (subContents γ).filter (fun α => α = cSub γ α)
  have hpart : subContents γ = Slt ∪ (Sgt ∪ Seq) := by
    ext α
    simp only [Finset.mem_union, Finset.mem_filter, Slt, Sgt, Seq]
    constructor
    · intro h
      rcases lexLt_trichotomy α (cSub γ α) with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl ⟨h, h'⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Slt (Sgt ∪ Seq) := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Slt, Sgt, Seq] at h1 h2
    rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact lexLt_irrefl α (lexLt_trans h1.2 h2)
    · have hlt := h1.2; rw [← h2] at hlt; exact lexLt_irrefl α hlt
  have hd2 : Disjoint Sgt Seq := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_filter, Sgt, Seq] at h1 h2
    have hlt := h1.2; rw [← h2.2] at hlt; exact lexLt_irrefl α hlt
  change ∑ α ∈ subContents γ, F α = 0
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hSeq : ∑ α ∈ Seq, F α = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    simp only [Finset.mem_filter, Seq] at hα
    simp only [F, hα.1, ↓reduceDIte]
    exact brPieceTo_self_eq gs hα.2 (cAdd_cSub_of_mem hα.1) x
  have hSgt : ∑ α ∈ Sgt, F α = -(∑ α ∈ Slt, F α) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun α _ => cSub γ α) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Sgt, Slt] at hα ⊢
      refine ⟨cSub_mem_subContents, ?_⟩
      rw [cSub_cSub_of_mem hα.1]
      exact hα.2
    · intro α1 h1 α2 h2 heq
      simp only [Finset.mem_filter, Sgt] at h1 h2
      have := congrArg (cSub γ) heq
      rwa [cSub_cSub_of_mem h1.1, cSub_cSub_of_mem h2.1] at this
    · intro α hα
      simp only [Finset.mem_filter, Sgt, Slt] at hα ⊢
      refine ⟨cSub γ α, ⟨cSub_mem_subContents, ?_⟩, cSub_cSub_of_mem hα.1⟩
      rw [cSub_cSub_of_mem hα.1]
      exact hα.2
    · intro α hα
      simp only [Finset.mem_filter, Sgt] at hα
      have hsub_mem : cSub γ α ∈ subContents γ := cSub_mem_subContents
      simp only [F, hα.1, hsub_mem, ↓reduceDIte]
      exact brPieceTo_antisym_eq gs (cSub_cSub_of_mem hα.1) (cAdd_cSub_of_mem hα.1)
        (cAdd_cSub_of_mem hsub_mem) x
  rw [hSeq, hSgt, add_zero, add_neg_cancel]

/-- Jacobi identity on GrA = Π α, Piece α. -/
theorem brGr_jacobi (x y z : GrA (p := p) (c := c) gs) :
    brGr gs x (brGr gs y z) = brGr gs (brGr gs x y) z + -(brGr gs (brGr gs x z) y) := by
  classical
  funext γ
  -- Expand each side as a triple sum over {(α, β, δ) ∈ (subContents γ)^3 | cAdd (cAdd α β) δ = γ}
  let T3 := (subContents γ ×ˢ (subContents γ ×ˢ subContents γ)).filter
    (fun t => cAdd (cAdd t.1 t.2.1) t.2.2 = γ)
  have hexp_L : brGr gs x (brGr gs y z) γ =
      ∑ t ∈ T3,
        if h : cAdd (cAdd t.1 t.2.1) t.2.2 = γ then
          brPieceTo gs (show cAdd t.1 (cAdd t.2.1 t.2.2) = γ by rw [← cAdd_assoc]; exact h)
            (x t.1) (brPieceTo gs rfl (y t.2.1) (z t.2.2))
        else 0 := by
    simp only [brGr]
    have hinner : ∀ α ∈ subContents γ,
        (if h : α ∈ subContents γ then
          brPieceTo gs (cAdd_cSub_of_mem h) (x α)
            (∑ β ∈ subContents (cSub γ α),
              if hβ : β ∈ subContents (cSub γ α) then
                brPieceTo gs (cAdd_cSub_of_mem hβ) (y β) (z (cSub (cSub γ α) β))
              else 0)
        else 0) =
        ∑ β ∈ subContents γ, ∑ δ ∈ subContents γ,
          if h : cAdd (cAdd α β) δ = γ then
            brPieceTo gs (show cAdd α (cAdd β δ) = γ by rw [← cAdd_assoc]; exact h)
              (x α) (brPieceTo gs rfl (y β) (z δ))
          else 0 := by
      intro α hα
      simp only [hα, ↓reduceDIte, map_sum]
      have hsub_le : subContents (cSub γ α) ⊆ subContents γ := by
        intro β hβ
        rw [mem_subContents_iff] at hβ ⊢
        intro i; have := hβ i; simp [cSub] at this; omega
      rw [← Finset.sum_subset hsub_le]
      · refine Finset.sum_congr rfl fun β hβ => ?_
        simp only [hβ, ↓reduceDIte]
        let δ0 := cSub (cSub γ α) β
        have hδ0_mem : δ0 ∈ subContents γ := by
          rw [mem_subContents_iff]; intro i; simp [δ0, cSub]; omega
        have hsum_eq : cAdd (cAdd α β) δ0 = γ := by
          funext i
          have h1 := mem_subContents_iff.mp hα i
          have h2 := mem_subContents_iff.mp hβ i
          simp [cAdd, cSub, δ0] at h2 ⊢; omega
        rw [Finset.sum_eq_single δ0]
        · simp only [hsum_eq, ↓reduceDIte]
          exact brPieceTo_nested_right gs (cAdd_cSub_of_mem hβ) (cAdd_cSub_of_mem hα)
            (show cAdd α (cAdd β δ0) = γ by rw [← cAdd_assoc]; exact hsum_eq) (x α) (y β) (z δ0)
        · intro δ _ hne
          have hne_sum : cAdd (cAdd α β) δ ≠ γ := by
            intro heq; apply hne; funext i
            have hi := congrFun heq i
            simp [cAdd, cSub, δ0] at hi ⊢; omega
          simp [hne_sum]
        · intro hnot; exact absurd hδ0_mem hnot
      · intro β _ hβnot
        refine Finset.sum_eq_zero fun δ _ => ?_
        have hne : cAdd (cAdd α β) δ ≠ γ := by
          intro heq; apply hβnot
          rw [mem_subContents_iff]; intro i
          have hi := congrFun heq i
          simp [cAdd, cSub] at hi ⊢; omega
        simp [hne]
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => ?_
    by_cases h : cAdd (cAdd α β) δ = γ <;> simp [h]
  -- Similarly expand brGr (brGr a b) d into T3
  have hexp_R : ∀ (a b d : GrA (p := p) (c := c) gs),
      brGr gs (brGr gs a b) d γ =
      ∑ t ∈ T3,
        if h : cAdd (cAdd t.1 t.2.1) t.2.2 = γ then
          brPieceTo gs h (brPieceTo gs rfl (a t.1) (b t.2.1)) (d t.2.2)
        else 0 := by
    intro a b d
    simp only [brGr]
    have hinner : ∀ σ ∈ subContents γ,
        (if h : σ ∈ subContents γ then
          brPieceTo gs (cAdd_cSub_of_mem h)
            (∑ α ∈ subContents σ,
              if hα : α ∈ subContents σ then
                brPieceTo gs (cAdd_cSub_of_mem hα) (a α) (b (cSub σ α))
              else 0)
            (d (cSub γ σ))
        else 0) =
        ∑ α ∈ subContents γ, ∑ β ∈ subContents γ,
          if hσ : cAdd α β = σ then
            if h : cAdd (cAdd α β) (cSub γ σ) = γ then
              brPieceTo gs h (brPieceTo gs rfl (a α) (b β)) (d (cSub γ σ))
            else 0
          else 0 := by
      intro σ hσ
      simp only [hσ, ↓reduceDIte, map_sum, LinearMap.sum_apply]
      have hsub_le : subContents σ ⊆ subContents γ := by
        intro α hα; rw [mem_subContents_iff] at hα hσ ⊢
        intro i; exact (hα i).trans (hσ i)
      rw [← Finset.sum_subset hsub_le]
      · refine Finset.sum_congr rfl fun α hα => ?_
        simp only [hα, ↓reduceDIte]
        let β0 := cSub σ α
        have hβ0_mem : β0 ∈ subContents γ := by
          rw [mem_subContents_iff] at hσ ⊢; intro i; have := hσ i; simp [β0, cSub]; omega
        have hαβ : cAdd α β0 = σ := cAdd_cSub_of_mem hα
        have hsum : cAdd (cAdd α β0) (cSub γ σ) = γ := by rw [hαβ]; exact cAdd_cSub_of_mem hσ
        rw [Finset.sum_eq_single β0]
        · rw [dite_eq_left_of_eq_true (eq_true hαβ), dite_eq_left_of_eq_true (eq_true hsum)]
          exact brPieceTo_nested_left gs hαβ (cAdd_cSub_of_mem hσ) hsum (a α) (b β0) (d (cSub γ σ))
        · intro β _ hne
          have : cAdd α β ≠ σ := by
            intro heq; apply hne; funext i
            have hi := congrFun heq i
            simp [cAdd, cSub, β0] at hi ⊢; omega
          simp [this]
        · intro hnot; exact absurd hβ0_mem hnot
      · intro α _ hαnot
        refine Finset.sum_eq_zero fun β _ => ?_
        have : cAdd α β ≠ σ := by
          intro heq; apply hαnot; rw [mem_subContents_iff]; intro i
          have hi := congrFun heq i; simp [cAdd] at hi; omega
        simp [this]
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_comm]
    calc ∑ α ∈ subContents γ, ∑ σ ∈ subContents γ, ∑ β ∈ subContents γ, _
        = ∑ α ∈ subContents γ, ∑ β ∈ subContents γ, ∑ σ ∈ subContents γ, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α ∈ subContents γ, ∑ β ∈ subContents γ, ∑ δ ∈ subContents γ,
          (if h : cAdd (cAdd α β) δ = γ then
            brPieceTo gs h (brPieceTo gs rfl (a α) (b β)) (d δ)
          else 0) := by
        refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
        by_cases hσ : cAdd α β ∈ subContents γ
        · rw [Finset.sum_eq_single (cAdd α β)]
          · let δ0 := cSub γ (cAdd α β)
            have hδ0 : δ0 ∈ subContents γ := cSub_mem_subContents
            have hsum : cAdd (cAdd α β) δ0 = γ := cAdd_cSub_of_mem hσ
            rw [Finset.sum_eq_single δ0]
            · simp [hsum, δ0]
            · intro δ _ hne
              have : cAdd (cAdd α β) δ ≠ γ := by
                intro heq; apply hne; funext i
                have hi := congrFun heq i; simp [cAdd, cSub, δ0] at hi ⊢; omega
              simp [this]
            · intro hnot; exact absurd hδ0 hnot
          · intro σ _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hσ hnot
        · have h1 : ∑ σ ∈ subContents γ,
              (if hσ' : cAdd α β = σ then
                if h : cAdd (cAdd α β) (cSub γ σ) = γ then
                  brPieceTo gs h (brPieceTo gs rfl (a α) (b β)) (d (cSub γ σ))
                else 0
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ hσ' => ?_
            have : cAdd α β ≠ σ := fun e => hσ (e ▸ hσ')
            simp [this]
          have h2 : ∑ δ ∈ subContents γ,
              (if h : cAdd (cAdd α β) δ = γ then
                brPieceTo gs h (brPieceTo gs rfl (a α) (b β)) (d δ)
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun δ _ => ?_
            have : cAdd (cAdd α β) δ ≠ γ := by
              intro heq; apply hσ; rw [mem_subContents_iff]; intro i
              have hi := congrFun heq i; simp [cAdd] at hi ⊢; omega
            simp [this]
          rw [h1, h2]
      _ = _ := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => ?_
        by_cases h : cAdd (cAdd α β) δ = γ <;> simp [h]
  change brGr gs x (brGr gs y z) γ = brGr gs (brGr gs x y) z γ + -(brGr gs (brGr gs x z) y γ)
  rw [hexp_L, hexp_R x y z, hexp_R x z y]
  -- Swap (β, δ) in the third sum T3
  have hswap : (∑ t ∈ T3,
        if h : cAdd (cAdd t.1 t.2.1) t.2.2 = γ then
          brPieceTo gs h (brPieceTo gs rfl (x t.1) (z t.2.1)) (y t.2.2)
        else 0) =
      ∑ t ∈ T3,
        if h : cAdd (cAdd t.1 t.2.1) t.2.2 = γ then
          brPieceTo gs (show cAdd (cAdd t.1 t.2.2) t.2.1 = γ by
              rw [cAdd_assoc, cAdd_comm t.2.2 t.2.1, ← cAdd_assoc]; exact h)
            (brPieceTo gs rfl (x t.1) (z t.2.2)) (y t.2.1)
        else 0 := by
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
    · intro ⟨α, β, δ⟩ ht
      simp only [T3, Finset.mem_filter, Finset.mem_product] at ht ⊢
      refine ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ?_⟩
      rw [cAdd_assoc, cAdd_comm δ β, ← cAdd_assoc]; exact ht.2
    · intro ⟨a1, b1, d1⟩ _ ⟨a2, b2, d2⟩ _ h; cases h; rfl
    · intro ⟨α, β, δ⟩ ht
      refine ⟨(α, δ, β), ?_, rfl⟩
      simp only [T3, Finset.mem_filter, Finset.mem_product] at ht ⊢
      refine ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ?_⟩
      rw [cAdd_assoc, cAdd_comm δ β, ← cAdd_assoc]; exact ht.2
    · intro ⟨α, β, δ⟩ ht
      simp only [T3, Finset.mem_filter] at ht
      have h1 : cAdd (cAdd α β) δ = γ := ht.2
      have h2 : cAdd (cAdd α δ) β = γ := by rw [cAdd_assoc, cAdd_comm δ β, ← cAdd_assoc]; exact h1
      simp [h1, h2]
  rw [hswap, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨α, β, δ⟩ ht => ?_
  simp only [T3, Finset.mem_filter] at ht
  have h : cAdd (cAdd α β) δ = γ := ht.2
  simp only [h, ↓reduceDIte]
  refine Submodule.Quotient.induction_on _ (x α) (fun u => ?_)
  refine Submodule.Quotient.induction_on _ (y β) (fun v => ?_)
  refine Submodule.Quotient.induction_on _ (z δ) (fun w => ?_)
  change mkPiece gs γ (brTot p c u.1 (brTot p c v.1 w.1)) _ =
    mkPiece gs γ (brTot p c (brTot p c u.1 v.1) w.1) _ +
    -(mkPiece gs γ (brTot p c (brTot p c u.1 w.1) v.1) _)
  have hjac : brTot p c u.1 (brTot p c v.1 w.1) =
      brTot p c (brTot p c u.1 v.1) w.1 + -(brTot p c (brTot p c u.1 w.1) v.1) := by
    rw [brTot_jacobi, sub_eq_add_neg]
  have hmem_rhs : brTot p c (brTot p c u.1 v.1) w.1 + -(brTot p c (brTot p c u.1 w.1) v.1) ∈
      F_le (p := p) (c := c) gs γ :=
    Submodule.add_mem _ (h ▸ brTot_F_le_F_le gs (brTot_F_le_F_le gs u.2 v.2) w.2)
      (Submodule.neg_mem _ ((show cAdd (cAdd α δ) β = γ by
          rw [cAdd_assoc, cAdd_comm δ β, ← cAdd_assoc]; exact h) ▸
        brTot_F_le_F_le gs (brTot_F_le_F_le gs u.2 w.2) v.2))
  rw [mkPiece_congr gs hjac _ hmem_rhs]
  rfl

/-- Homogeneous generator in GrA supported at cUnit b. -/
noncomputable def genGr (b : Fin d) : GrA (p := p) (c := c) gs :=
  fun α =>
    if h : α = cUnit b then
      mkPiece gs α (genW gs b) (by
        rw [h]; exact Submodule.subset_span ⟨Tree.leaf b, rfl, Or.inl rfl, rfl⟩)
    else 0

/-- The associated graded Lie ring L : GradedLieRing d built from Wtot and gs. -/
noncomputable def buildGradedLieRing : GradedLieRing d where
  A := GrA (p := p) (c := c) gs
  zero := 0
  add := (· + ·)
  neg := (- ·)
  br := brGr gs
  gen := genGr gs
  add_assoc := fun x y z => add_assoc x y z
  add_comm := fun x y => add_comm x y
  zero_add := fun x => zero_add x
  add_neg := fun x => add_neg_cancel x
  br_add_left := brGr_add_left gs
  br_add_right := brGr_add_right gs
  br_zero_left := brGr_zero_left gs
  br_zero_right := brGr_zero_right gs
  br_neg_left := brGr_neg_left gs
  br_neg_right := brGr_neg_right gs
  br_self := brGr_self gs
  jacobi := brGr_jacobi gs
  hasContent α x := ∀ β, β ≠ α → x β = 0
  hasContent_zero _ _ _ := rfl
  hasContent_add _ _ _ hx hy β hne := by simp [hx β hne, hy β hne]
  hasContent_neg _ _ hx β hne := by simp [hx β hne]
  hasContent_gen b β hne := by simp [genGr, hne]
  hasContent_br α β x y hx hy γ hne := by
    simp only [brGr]
    refine Finset.sum_eq_zero fun α' hα' => ?_
    simp only [hα', ↓reduceDIte]
    by_cases h1 : α' = α
    · subst h1
      have h2 : cSub γ α' ≠ β := by
        intro heq; apply hne; rw [← heq]; exact (cAdd_cSub_of_mem hα').symm
      rw [hy _ h2, map_zero]
    · rw [hx _ h1, map_zero, LinearMap.zero_apply]

theorem brPieceTo_eq_right {α β β' γ : Content d} (h : β = β')
    (h1 : cAdd α β = γ) (h2 : cAdd α β' = γ)
    (q1 : Piece (p := p) (c := c) gs α)
    (f : (δ : Content d) → Piece (p := p) (c := c) gs δ)
    (q2 : Piece (p := p) (c := c) gs β') (hf : f β' = q2) :
    brPieceTo gs h1 q1 (f β) = brPieceTo gs h2 q1 q2 := by
  subst h; rw [hf]

/-- Evaluation of a tree t in buildGradedLieRing is mkPiece of evalTreeW at t.content! -/
theorem eval_buildGradedLieRing (t : Tree d) :
    let L := buildGradedLieRing (p := p) (c := c) gs
    (t.eval L) t.content =
      mkPiece gs t.content (evalTreeW (genW gs) t)
        (Submodule.subset_span ⟨t, rfl, Or.inl rfl, rfl⟩) := by
  induction t with
  | leaf b =>
    simp [Tree.eval, buildGradedLieRing, genGr, Tree.content, evalTreeW]
  | node t1 t2 ih1 ih2 =>
    dsimp only at ih1 ih2 ⊢
    change brGr gs (t1.eval (buildGradedLieRing gs)) (t2.eval (buildGradedLieRing gs))
      (cAdd t1.content t2.content) = _
    simp only [brGr]
    have h1mem : t1.content ∈ subContents (cAdd t1.content t2.content) := by
      rw [mem_subContents_iff]; intro i; simp [cAdd]
    have hhas1 : (buildGradedLieRing (p := p) (c := c) gs).hasContent t1.content (t1.eval (buildGradedLieRing (p := p) (c := c) gs)) := by
      clear ih1 ih2 h1mem
      induction t1 with
      | leaf b => exact (buildGradedLieRing (p := p) (c := c) gs).hasContent_gen b
      | node a b iha ihb => exact (buildGradedLieRing (p := p) (c := c) gs).hasContent_br _ _ _ _ iha ihb
    rw [Finset.sum_eq_single t1.content]
    · simp only [h1mem, ↓reduceDIte]
      have hsub : cSub (cAdd t1.content t2.content) t1.content = t2.content := by
        funext i; simp [cSub, cAdd]
      rw [ih1]
      exact brPieceTo_eq_right gs hsub (cAdd_cSub_of_mem h1mem) rfl _
        (t2.eval (buildGradedLieRing gs)) _ ih2
    · intro α' _ hne
      by_cases hmem : α' ∈ subContents (cAdd t1.content t2.content)
      · simp only [hmem, ↓reduceDIte, hhas1 α' hne, map_zero, LinearMap.zero_apply]
      · simp [hmem]
    · intro hnot; exact absurd h1mem hnot

/-- Active outputs of generator b in buildGradedLieRing have cardinality ≤ finrank (range (adTot (gs b))). -/
theorem activeOutput_bound [Finite G] (hp : p.Prime)
    {n : ℕ} (hrank : ∀ b : Fin d,
      haveI : Fact p.Prime := ⟨hp⟩
      Module.finrank (ZMod p) (LinearMap.range (adTot p c (gs b))) ≤ n) (b : Fin d) :
    let L := buildGradedLieRing (p := p) (c := c) gs
    ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let L := buildGradedLieRing (p := p) (c := c) gs
  -- Every active output α has cDeg α ≤ c and yields a witness w_α ∈ range (adTot (gs b)) ∩ (F_le α \ F_lt α)
  have hwit : ∀ α : Content d, L.ActiveOutput b α →
      cDeg α ≤ c ∧ ∃ w : LinearMap.range (adTot p c (gs b)),
        w.1 ∈ F_le (p := p) (c := c) gs α ∧ w.1 ∉ F_lt (p := p) (c := c) gs α := by
    intro α ⟨x, hx, hαb, hnz⟩
    have hβ_add : cAdd (cSub α (cUnit b)) (cUnit b) = α := by
      funext i
      by_cases h : i = b
      · subst h; simp [cAdd, cSub, cUnit]; omega
      · simp [cAdd, cSub, cUnit, h]
    -- L.br x (L.gen b) is supported purely at α!
    have hhas : L.hasContent α (L.br x (L.gen b)) :=
      hβ_add ▸ L.hasContent_br _ _ _ _ hx (L.hasContent_gen b)
    have hα_nz : (L.br x (L.gen b)) α ≠ 0 := by
      intro h0; apply hnz; funext γ
      by_cases hγα : γ = α
      · exact hγα ▸ h0
      · exact hhas γ hγα
    -- Unpack (L.br x (L.gen b)) α
    have hmemβ : cSub α (cUnit b) ∈ subContents α := by
      rw [mem_subContents_iff]; intro i; simp [cSub]
    have hsubβ : cSub α (cSub α (cUnit b)) = cUnit b := by
      funext i; by_cases h : i = b
      · subst h; simp [cSub, cUnit]; omega
      · simp [cSub, cUnit, h]
    have hval : (L.br x (L.gen b)) α =
        brPieceTo gs (cAdd_cSub_of_mem hmemβ) (x (cSub α (cUnit b)))
          ((L.gen b) (cSub α (cSub α (cUnit b)))) := by
      change ∑ α' ∈ subContents α, _ = _
      rw [Finset.sum_eq_single (cSub α (cUnit b))]
      · simp [hmemβ]
      · intro α' _ hne
        by_cases hm : α' ∈ subContents α
        · simp only [hm, ↓reduceDIte, hx α' hne, map_zero, LinearMap.zero_apply]
        · simp [hm]
      · intro hnot; exact absurd hmemβ hnot
    rw [hval] at hα_nz
    -- Lift x (cSub α (cUnit b)) to a representative u ∈ F_le (cSub α (cUnit b))
    obtain ⟨u, hu_eq⟩ := Submodule.Quotient.mk_surjective _ (x (cSub α (cUnit b)))
    rw [← hu_eq] at hα_nz
    have hgen_eq : (L.gen b) (cSub α (cSub α (cUnit b))) =
        mkPiece gs (cSub α (cSub α (cUnit b))) (genW gs b)
          (by rw [hsubβ]; exact Submodule.subset_span ⟨Tree.leaf b, rfl, Or.inl rfl, rfl⟩) := by
      simp [L, buildGradedLieRing, genGr, hsubβ]
    rw [hgen_eq] at hα_nz
    change mkPiece gs α (brTot p c u.1 (genW gs b)) _ ≠ 0 at hα_nz
    have hmem_le : brTot p c u.1 (genW gs b) ∈ F_le (p := p) (c := c) gs α := by
      have h1 := brTot_F_le_F_le gs u.2
        (show genW gs b ∈ F_le (p := p) (c := c) gs (cSub α (cSub α (cUnit b))) by
          rw [hsubβ]; exact Submodule.subset_span ⟨Tree.leaf b, rfl, Or.inl rfl, rfl⟩)
      rwa [cAdd_cSub_of_mem hmemβ] at h1
    have hnot_lt : brTot p c u.1 (genW gs b) ∉ F_lt (p := p) (c := c) gs α :=
      mt (mkPiece_eq_zero_iff gs _ _).mpr hα_nz
    have hdeg_le : cDeg α ≤ c := by
      by_contra hgt
      have hbot := F_le_eq_bot_of_cDeg_gt (p := p) (c := c) gs (α := α) (by omega)
      rw [hbot, Submodule.mem_bot] at hmem_le
      exact hnot_lt (hmem_le ▸ Submodule.zero_mem _)
    exact ⟨hdeg_le, ⟨⟨brTot p c u.1 (genW gs b), ⟨u.1, rfl⟩⟩, hmem_le, hnot_lt⟩⟩
  -- Form the Finset of all active outputs of b (subset of boundedContents d c)
  let actSet : Finset (Content d) := (boundedContents d c).filter (fun α => L.ActiveOutput b α)
  -- Pick a witness vector w : actSet → range (adTot (gs b))
  let w : actSet → LinearMap.range (adTot p c (gs b)) :=
    fun α => Classical.choose (hwit α.1 (Finset.mem_filter.mp α.2).2).2
  have hw_spec : ∀ α : actSet,
      (w α).1 ∈ F_le (p := p) (c := c) gs α.1 ∧ (w α).1 ∉ F_lt (p := p) (c := c) gs α.1 :=
    fun α => Classical.choose_spec (hwit α.1 (Finset.mem_filter.mp α.2).2).2
  -- Prove LinearIndependent (ZMod p) w via maximum (cDeg, lex) term!
  have hli : LinearIndependent (ZMod p) w := by
    rw [linearIndependent_iff']
    intro s f hsum α0 hα0
    by_contra hnz0
    -- Take the subset s' of s with f α ≠ 0 (nonempty since α0 ∈ s')
    let s' := s.filter (fun α => f α ≠ 0)
    have hs'_ne : s'.Nonempty := ⟨α0, Finset.mem_filter.mpr ⟨hα0, hnz0⟩⟩
    -- Find maximum element αm ∈ s' under strict total order cOrderLt
    have hex_max : ∀ (T : Finset actSet), T.Nonempty →
        ∃ m ∈ T, ∀ x ∈ T, x ≠ m → cOrderLt x.1 m.1 := by
      intro T
      refine Finset.induction_on T (fun h => absurd h (by simp)) ?_
      intro a T ha ih _
      by_cases hT : T.Nonempty
      · obtain ⟨m, hmT, hmax⟩ := ih hT
        rcases cOrderLt_trichotomy a.1 m.1 with hlt | heq | hgt
        · refine ⟨m, Finset.mem_insert_of_mem hmT, fun x hx hxm => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hlt
          · exact hmax x hxT hxm
        · exfalso; exact ha (Subtype.ext heq ▸ hmT)
        · refine ⟨a, Finset.mem_insert_self a T, fun x hx hxa => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact absurd rfl hxa
          · by_cases hxm : x = m
            · exact hxm ▸ hgt
            · exact cOrderLt_trans (hmax x hxT hxm) hgt
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        exact ⟨a, Finset.mem_singleton_self a, fun x hx hxa => absurd (Finset.mem_singleton.mp hx) hxa⟩
    obtain ⟨αm, hαm_s', hαm_max⟩ := hex_max s' hs'_ne
    have hfαm : f αm ≠ 0 := (Finset.mem_filter.mp hαm_s').2
    -- Split the sum over s' (which equals the sum over s = 0) into:
    -- (1) αm, (2) same-degree α ≠ αm, (3) strictly lower-degree α
    have hsum_s' : ∑ α ∈ s', f α • (w α).1 = 0 := by
      have h1 : ∑ α ∈ s', f α • w α = 0 := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.filter_subset _ s) ?_
        intro α hα hnot
        have : f α = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hα, hne⟩)
        rw [this, zero_smul]
      simpa using congrArg Subtype.val h1
    -- Project hsum_s' to slot k_m := cDeg αm.1 - 1!
    -- For every α ∈ s' with cDeg α.1 = cDeg αm.1, (w α).1 is already supported purely in slot k_m,
    -- while every α ∈ s' with cDeg α.1 < cDeg αm.1 vanishes in slot k_m!
    let s_eq := (s'.erase αm).filter (fun α => cDeg α.1 = cDeg αm.1)
    have hsame_eq : f αm • (w αm).1 + ∑ α ∈ s_eq, f α • (w α).1 = 0 := by
      funext m
      by_cases hm : m.1 + 1 = cDeg αm.1
      · have h0 := congrFun hsum_s' m
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h0 ⊢
        rw [← Finset.add_sum_erase s' (fun α => f α • (w α).1 m) hαm_s'] at h0
        have hdrop : ∑ α ∈ s'.erase αm, f α • (w α).1 m = ∑ α ∈ s_eq, f α • (w α).1 m := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro α hα hnot
          have hne_deg : cDeg α.1 ≠ cDeg αm.1 := fun e => hnot (Finset.mem_filter.mpr ⟨hα, e⟩)
          have hslot0 : (w α).1 m = 0 := F_le_slot gs (hw_spec α).1 m (by omega)
          rw [hslot0, smul_zero]
        rwa [hdrop] at h0
      · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.zero_apply]
        have hm0 : (w αm).1 m = 0 := F_le_slot gs (hw_spec αm).1 m hm
        have hsum0 : ∑ α ∈ s_eq, f α • (w α).1 m = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          have hdeg := (Finset.mem_filter.mp hα).2
          rw [F_le_slot gs (hw_spec α).1 m (by omega), smul_zero]
        rw [hm0, smul_zero, hsum0, add_zero]
    -- Every term in s_eq lies in F_lt αm.1!
    have hsum_lt : ∑ α ∈ s_eq, f α • (w α).1 ∈ F_lt (p := p) (c := c) gs αm.1 := by
      refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_
      have ⟨hα_er, hdeg⟩ := Finset.mem_filter.mp hα
      have ⟨hne, hα_s'⟩ := Finset.mem_erase.mp hα_er
      have hord := hαm_max α hα_s' hne
      have hlex : lexLt α.1 αm.1 := by
        rcases hord with hlt | ⟨_, hlex⟩
        · omega
        · exact hlex
      exact F_le_le_F_lt_of_lexLt gs hdeg hlex (hw_spec α).1
    have hfm_lt : f αm • (w αm).1 ∈ F_lt (p := p) (c := c) gs αm.1 := by
      have : f αm • (w αm).1 = -(∑ α ∈ s_eq, f α • (w α).1) := eq_neg_of_add_eq_zero_left hsame_eq
      rw [this]; exact Submodule.neg_mem _ hsum_lt
    have hw_lt : (w αm).1 ∈ F_lt (p := p) (c := c) gs αm.1 := by
      have := Submodule.smul_mem _ (f αm)⁻¹ hfm_lt
      rwa [inv_smul_smul₀ hfαm] at this
    exact (hw_spec αm).2 hw_lt
  -- Conclude actSet.card ≤ finrank (range (adTot (gs b))) ≤ n!
  have : Fintype (LinearMap.range (adTot p c (gs b))) := Fintype.ofFinite _
  have hcard_le : actSet.card ≤ Module.finrank (ZMod p) (LinearMap.range (adTot p c (gs b))) := by
    have := hli.fintype_card_le_finrank
    simpa [Fintype.card_coe] using this
  refine ⟨actSet.toList, ?_, ?_⟩
  · rw [Finset.length_toList]
    exact hcard_le.trans (hrank b)
  · intro α hact
    rw [Finset.mem_toList]
    exact Finset.mem_filter.mpr ⟨mem_boundedContents (hwit α hact).1, hact⟩

end BuildGradedLieRing

end LexContentDegeneration

/-! ## 6. Main End-to-End Bridge Theorem: Finite p-group -> GradedLieRing d -/

/-- Main finite p-group to content-graded alternating Lie ring bridge theorem:
    Every finite p-group G with SmallGenerators p n S and nilpotency class c = Group.nilpotencyClass G ≥ 1
    produces a content-graded alternating Lie ring L : GradedLieRing d and a full-support
    nonzero left-normed word of length c with per-generator active output budgets |H_b| ≤ n. -/
theorem pgroup_to_gradedLieRing {p n : ℕ} (hp : p.Prime)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S)
    (hc : 1 ≤ Group.nilpotencyClass G) :
    let c := Group.nilpotencyClass G
    ∃ (d : ℕ) (L : GradedLieRing d) (word : List (Fin d)),
      word.length = c ∧
      (∀ b : Fin d, b ∈ word) ∧
      evalWord L word ≠ L.zero ∧
      (∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  let c := Group.nilpotencyClass G
  -- Step 1: Existence of a finite list from S supporting a nonzero degree-c bracket in W (c - 1)
  have hex_list : ∃ (d : ℕ) (gs : Fin d → G),
      (∀ b, gs b ∈ S) ∧
      ∃ t : Tree d, cDeg t.content = c ∧ evalTreeW (p := p) (c := c) (genW gs) t ≠ 0 := by
    obtain ⟨w0, hw0_nz⟩ := top_W_nontrivial hp hG hc
    have htop := span_leftNormed_W_eq_top hp hS.1 (c - 1)
    -- Some generator of the span must be nonzero (else span = ⊥, contradicting w0 ≠ 0)
    have hex_gen : ∃ (w : List G) (hw : w.length = c), (∀ x ∈ w, x ∈ S) ∧
        Wcast (show w.length - 1 = c - 1 by omega) (evalListW p w) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsub : { v : W p G (c - 1) | ∃ (w : List G) (hw : w.length = (c - 1) + 1), (∀ x ∈ w, x ∈ S) ∧
          Wcast (show w.length - 1 = c - 1 by omega) (evalListW p w) = v } ⊆ {0} := by
        rintro v ⟨w, hwlen, hwS, rfl⟩
        exact Set.mem_singleton_iff.mpr (hnone w (by omega) hwS)
      have hbot : Submodule.span (ZMod p)
          { v : W p G (c - 1) | ∃ (w : List G) (hw : w.length = (c - 1) + 1), (∀ x ∈ w, x ∈ S) ∧
            Wcast (show w.length - 1 = c - 1 by omega) (evalListW p w) = v } = ⊥ := by
        rw [eq_bot_iff]
        calc _ ≤ Submodule.span (ZMod p) ({0} : Set (W p G (c - 1))) := Submodule.span_mono hsub
          _ = ⊥ := Submodule.span_singleton_eq_bot.mpr rfl
      rw [htop] at hbot
      have h0 : w0 ∈ (⊥ : Submodule (ZMod p) (W p G (c - 1))) := hbot ▸ Submodule.mem_top
      exact hw0_nz ((Submodule.mem_bot (R := ZMod p)).mp h0)
    obtain ⟨w, hwlen, hwS, hwnz⟩ := hex_gen
    cases hw : w with
    | nil => simp [hw] at hwlen; omega
    | cons g0 gs_tail =>
      let d := (g0 :: gs_tail).length
      let gs : Fin d → G := fun i => (g0 :: gs_tail).get i
      have hgsS : ∀ b : Fin d, gs b ∈ S := fun b => hwS _ (by rw [hw]; exact List.get_mem _ b)
      -- Index list [0, 1, ..., d-1]
      let idxs := List.finRange d
      cases hidxs : idxs with
      | nil =>
        have hlen := congrArg List.length hidxs
        simp [idxs, d] at hlen
      | cons a0 rest =>
        let t := rest.foldl (fun acc b => Tree.node acc (Tree.leaf b)) (Tree.leaf a0)
        have hmap_eq : ((a0 :: rest).map gs) = g0 :: gs_tail := by
          rw [← hidxs]
          refine List.ext_getElem (by simp [idxs, d]) fun i h1 h2 => ?_
          simp [idxs, gs]
        have ht_deg : cDeg t.content = c := by
          have hfold_deg : ∀ (acc : Tree d) (rs : List (Fin d)),
              cDeg (rs.foldl (fun u b => Tree.node u (Tree.leaf b)) acc).content =
              cDeg acc.content + rs.length := by
            intro acc rs
            induction rs generalizing acc with
            | nil => simp
            | cons r rs ih => simp [ih, Tree.content, cDeg_add, cDeg_unit]; omega
          rw [hfold_deg, Tree.content, cDeg_unit]
          have hlen := congrArg List.length hidxs
          simp only [idxs, List.length_finRange, List.length_cons, d] at hlen
          rw [hw] at hwlen; simp at hwlen; omega
        have ht_nz : evalTreeW (p := p) (c := c) (genW gs) t ≠ 0 := by
          dsimp only [t]
          change evalTreeW (p := p) (c := c)
            (fun b => injW p c 0 (piW p G 0 ⟨gs b, Subgroup.mem_top _⟩))
            (rest.foldl (fun acc b => Tree.node acc (Tree.leaf b)) (Tree.leaf a0)) ≠ 0
          rw [evalTreeW_comb_eq_injW (p := p) (c := c) gs a0 rest]
          intro h0
          have hrest_len : rest.length = c - 1 := by
            have hlen := congrArg List.length hidxs
            simp only [idxs, List.length_finRange, List.length_cons, d] at hlen
            rw [hw] at hwlen; simp at hwlen; omega
          have hslot := congrFun h0 ⟨c - 1, by omega⟩
          simp only [injW, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hrest_len, ↓reduceDIte, Wcast_trans] at hslot
          have heq_w : ∀ (l1 l2 : List G) (hl : l1 = l2),
              evalListW p l1 = Wcast (congrArg (fun l => l.length - 1) hl.symm) (evalListW p l2) := by
            intro l1 l2 hl; subst hl; rfl
          rw [heq_w _ w (hmap_eq.trans hw.symm), Wcast_trans] at hslot
          exact hwnz hslot
        exact ⟨d, gs, hgsS, t, ht_deg, ht_nz⟩
  -- Step 2: Choose minimal d with Nat.find!
  let d := Nat.find hex_list
  have hd_spec := Nat.find_spec hex_list
  obtain ⟨gs, hgsS, t0, ht0_deg, ht0_nz⟩ := hd_spec
  have hd_min : ∀ d' < d, ¬ ∃ gs' : Fin d' → G, (∀ b, gs' b ∈ S) ∧
      ∃ t' : Tree d', cDeg t'.content = c ∧ evalTreeW (p := p) (c := c) (genW gs') t' ≠ 0 :=
    fun d' hlt => Nat.find_min hex_list hlt
  -- Step 3: Build L := buildGradedLieRing gs
  let L := buildGradedLieRing (p := p) (c := c) gs
  -- Step 4: Find the lexLt-least content α* of degree c with F_le α* ≠ ⊥
  let S_c : Finset (Content d) :=
    (boundedContents d c).filter (fun α => cDeg α = c ∧ F_le (p := p) (c := c) gs α ≠ ⊥)
  have hSc_ne : S_c.Nonempty := by
    refine ⟨t0.content, Finset.mem_filter.mpr ⟨mem_boundedContents (le_of_eq ht0_deg), ht0_deg, ?_⟩⟩
    intro hbot
    have hmem : evalTreeW (genW gs) t0 ∈ F_le (p := p) (c := c) gs t0.content :=
      Submodule.subset_span ⟨t0, rfl, Or.inl rfl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact ht0_nz hmem
  have hex_min : ∀ (T : Finset (Content d)), T.Nonempty →
      ∃ m ∈ T, ∀ x ∈ T, x ≠ m → lexLt m x := by
    intro T
    refine Finset.induction_on T (fun h => absurd h (by simp)) ?_
    intro a T ha ih _
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hmin⟩ := ih hT
      rcases lexLt_trichotomy a m with hlt | heq | hgt
      · refine ⟨a, Finset.mem_insert_self a T, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact absurd rfl hxa
        · by_cases hxm : x = m
          · exact hxm ▸ hlt
          · exact lexLt_trans hlt (hmin x hxT hxm)
      · exact absurd (heq ▸ hmT) ha
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hgt
        · exact hmin x hxT hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨a, Finset.mem_singleton_self a, fun x hx hxa => absurd (Finset.mem_singleton.mp hx) hxa⟩
  obtain ⟨α_star, hαs_mem, hαs_min⟩ := hex_min S_c hSc_ne
  have ⟨_, hαs_deg, hαs_ne_bot⟩ := Finset.mem_filter.mp hαs_mem
  -- F_lt α_star = ⊥ by minimality of α_star!
  have hFlt_bot : F_lt (p := p) (c := c) gs α_star = ⊥ := by
    rw [eq_bot_iff, F_lt, Submodule.span_le]
    rintro v ⟨t, htdeg, htlt, rfl⟩
    change evalTreeW (genW gs) t = 0
    by_contra htnz
    have ht_in : t.content ∈ S_c := by
      refine Finset.mem_filter.mpr ⟨mem_boundedContents (le_of_eq (htdeg.trans hαs_deg)), htdeg.trans hαs_deg, ?_⟩
      intro hbot
      have hmem : evalTreeW (genW gs) t ∈ F_le (p := p) (c := c) gs t.content :=
        Submodule.subset_span ⟨t, rfl, Or.inl rfl, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact htnz hmem
    have hne : t.content ≠ α_star := fun e => lexLt_irrefl _ (e ▸ htlt)
    exact lexLt_irrefl _ (lexLt_trans htlt (hαs_min t.content ht_in hne))
  -- Therefore some tree t* of content α_star has evalTreeW t* ≠ 0!
  have hex_tstar : ∃ t : Tree d, t.content = α_star ∧ evalTreeW (p := p) (c := c) (genW gs) t ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hαs_ne_bot
    rw [eq_bot_iff, F_le, Submodule.span_le]
    rintro v ⟨t, htdeg, htle, rfl⟩
    change evalTreeW (genW gs) t = 0
    rcases htle with heq | hlt
    · exact hnone t heq
    · have hmem : evalTreeW (genW gs) t ∈ F_lt (p := p) (c := c) gs α_star :=
        Submodule.subset_span ⟨t, htdeg, hlt, rfl⟩
      rw [hFlt_bot, Submodule.mem_bot] at hmem
      exact hmem
  obtain ⟨t_star, htstar_ct, htstar_nz⟩ := hex_tstar
  -- Step 5: t_star evaluates to NONZERO in L!
  have htstar_L_nz : t_star.eval L ≠ L.zero := by
    intro h0
    have hslot := congrFun h0 t_star.content
    rw [eval_buildGradedLieRing gs t_star] at hslot
    have hlt := (mkPiece_eq_zero_iff gs _ _).mp hslot
    rw [htstar_ct, hFlt_bot, Submodule.mem_bot] at hlt
    exact htstar_nz hlt
  -- Left-norm t_star into a nonzero word of content α_star (hence length c)
  obtain ⟨word, hword_ct, hword_nz⟩ := exists_word_of_tree_ctx L t_star (LinearCtx.id L) htstar_L_nz
  have hword_len : word.length = c := by
    rw [← cDeg_wordContent, hword_ct, htstar_ct, hαs_deg]
  -- Step 6: By minimality of d, every generator b : Fin d appears in word!
  have hword_all : ∀ b : Fin d, b ∈ word := by
    intro b0
    rw [mem_iff_wordContent_pos, hword_ct]
    by_contra h0
    have hzero : t_star.content b0 = 0 := by omega
    -- Delete b0 from Fin d to build gs' : Fin (d - 1) → G and reindex t_star!
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (Fin.pos b0).ne'
    let emb : Fin (d - 1) → Fin d := fun i =>
      if h : i.1 < b0.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    let gs' : Fin (d - 1) → G := fun i => gs (emb i)
    -- Reindex any tree not using b0
    have hreidx : ∀ (t : Tree d), t.content b0 = 0 →
        ∃ t' : Tree (d - 1), cDeg t'.content = cDeg t.content ∧
          evalTreeW (p := p) (c := c) (genW gs') t' = evalTreeW (p := p) (c := c) (genW gs) t := by
      intro t
      induction t with
      | leaf b =>
        intro hb
        have hne : b ≠ b0 := by intro e; subst e; simp [Tree.content, cUnit] at hb
        let idx : Fin (d - 1) := if h : b.1 < b0.1 then ⟨b.1, by omega⟩ else ⟨b.1 - 1, by omega⟩
        have hemb : emb idx = b := by
          ext; dsimp [emb, idx]
          by_cases h : b.1 < b0.1
          · simp [h]
          · have hgt : b0.1 < b.1 := by
              have : b.1 ≠ b0.1 := fun e => hne (Fin.ext e)
              omega
            have hnot : ¬ b.1 - 1 < b0.1 := by omega
            simp [h, hnot]; omega
        refine ⟨Tree.leaf idx, by simp [Tree.content, cDeg_unit], ?_⟩
        simp [evalTreeW, genW, gs', hemb]
      | node t1 t2 ih1 ih2 =>
        intro h12
        simp only [Tree.content, cAdd] at h12
        obtain ⟨t1', hd1, hev1⟩ := ih1 (by omega)
        obtain ⟨t2', hd2, hev2⟩ := ih2 (by omega)
        refine ⟨Tree.node t1' t2', by simp [Tree.content, cDeg_add, hd1, hd2], ?_⟩
        simp [evalTreeW, hev1, hev2]
    obtain ⟨t', ht'deg, ht'ev⟩ := hreidx t_star hzero
    exact hd_min (d - 1) (by omega) ⟨gs', fun i => hgsS (emb i), t',
      ht'deg.trans (htstar_ct.symm ▸ hαs_deg), ht'ev.symm ▸ htstar_nz⟩
  -- Step 7: Active output rank bound |H_b| ≤ n for every b : Fin d
  have hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb :=
    activeOutput_bound gs hp (fun b => finrank_adTot_le hp hS (hgsS b))
  exact ⟨d, L, word, hword_len, hword_all, hword_nz, hRank⟩


end Kourovka1531AUniformLinearBoundForClass.PGroupBridge
