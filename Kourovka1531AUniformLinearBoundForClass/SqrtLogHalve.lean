/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogDefs
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogTransport

/-!
# The halving step of the transport argument in Lie terms

Instantiates `Transport.compatible` (from module `SqrtLogTransport`)
with `W = Tree d`, `br = Tree.node`, `wt = Tree.weight`,
`pair i x y := i ≤ m ∧ pairAt (G i) (γ i) x y` and
`sel t := ∃ c, t = Tree.leaf c ∧ sel c = true`.

* `move` is Jacobi plus the stabilizer hypothesis `hsel` (the term `[[x,y],c]`
  vanishes under the slot functional);
* `split` is `hG` (the next slot functional is the previous one after
  `[P j, -]`) plus Jacobi: one of the two summands survives.

Core-only (no Mathlib).
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-- The guarded pairing: slot `i ≤ m` is nonzero on `[x,y]` with exactly its content. -/
abbrev halve_pair {d : Nat} {L : GradedLieRing d} (m : Nat) (G : Nat → LinearCtx L)
    (γ : Nat → Content d) (i : Nat) (x y : Tree d) : Prop :=
  i ≤ m ∧ pairAt (G i) (γ i) x y

/-- Selected trees: leaves with a selected label. -/
abbrev halve_sel {d : Nat} (sel : Fin d → Bool) (t : Tree d) : Prop :=
  ∃ c, t = Tree.leaf c ∧ sel c = true

theorem halve_jacobi_move {d : Nat} (L : GradedLieRing d) (F : LinearCtx L) (x b y : L.A)
    (h : F.fn (L.br (L.br x y) b) = L.zero) :
    F.fn (L.br x (L.br b y)) = F.fn (L.br (L.br x b) y) := by
  rw [L.jacobi x b y, F.hadd, F.hneg, h, L.neg_zero, L.add_zero]

theorem halve_content_swap {d : Nat} (x b y : Tree d) :
    cAdd (Tree.node x y).content b.content = cAdd x.content (Tree.node b y).content := by
  funext k; simp only [Tree.content, cAdd]; omega

theorem halve_content_assoc {d : Nat} (x b y : Tree d) :
    cAdd (Tree.node x b).content y.content = cAdd x.content (Tree.node b y).content := by
  funext k; simp only [Tree.content, cAdd]; omega

/-- `move`: a selected leaf passes across the pairing. -/
theorem halve_move {d : Nat} {L : GradedLieRing d} (m : Nat) (G : Nat → LinearCtx L)
    (γ : Nat → Content d) (sel : Fin d → Bool)
    (hsel : ∀ j, j ≤ m → ∀ c, sel c = true → InC (G j) (γ j) (Tree.leaf c))
    (i : Nat) (b : Tree d) (hb : halve_sel sel b) (x y : Tree d) :
    halve_pair m G γ i x (Tree.node b y) ↔ halve_pair m G γ i (Tree.node x b) y := by
  obtain ⟨c, rfl, hc⟩ := hb
  constructor
  · rintro ⟨hi, hcont, hval⟩
    have hz : (G i).fn (L.br (L.br (x.eval L) (y.eval L)) ((Tree.leaf c).eval L)) = L.zero :=
      hsel i hi c hc (Tree.node x y) (by rw [halve_content_swap]; exact hcont)
    refine ⟨hi, by rw [halve_content_assoc]; exact hcont, fun h0 => hval ?_⟩
    exact (halve_jacobi_move L (G i) _ _ _ hz).trans h0
  · rintro ⟨hi, hcont, hval⟩
    have hcont' : cAdd x.content (Tree.node (Tree.leaf c) y).content = γ i := by
      rw [← halve_content_assoc]; exact hcont
    have hz : (G i).fn (L.br (L.br (x.eval L) (y.eval L)) ((Tree.leaf c).eval L)) = L.zero :=
      hsel i hi c hc (Tree.node x y) (by rw [halve_content_swap]; exact hcont')
    refine ⟨hi, hcont', fun h0 => hval ?_⟩
    exact (halve_jacobi_move L (G i) _ _ _ hz).symm.trans h0

/-- `split`: a live pair at slot `i+1` gives a live pair at slot `i` with `P i` attached
to one side. -/
theorem halve_split {d : Nat} {L : GradedLieRing d} (m : Nat) (G : Nat → LinearCtx L)
    (γ : Nat → Content d) (P : Nat → Tree d)
    (hG : ∀ j, j < m → ∀ z, (G (j + 1)).fn z = (G j).fn (L.br ((P j).eval L) z))
    (hγ : ∀ j, j < m → γ j = cAdd (P j).content (γ (j + 1)))
    (i : Nat) (x y : Tree d) (h : halve_pair m G γ (i + 1) x y) :
    halve_pair m G γ i (Tree.node (P i) x) y ∨ halve_pair m G γ i x (Tree.node (P i) y) := by
  obtain ⟨hi, hcont, hval⟩ := h
  have him : i < m := by omega
  have hci : i ≤ m := by omega
  have hval' : (G (i + 1)).fn (L.br (x.eval L) (y.eval L)) ≠ L.zero := hval
  rw [hG i him, L.jacobi, (G i).hadd, (G i).hneg] at hval'
  rcases L.add_ne_zero_elim hval' with h1 | h2
  · left
    refine ⟨hci, ?_, h1⟩
    rw [hγ i him, ← hcont]; funext k; simp only [Tree.content, cAdd]; omega
  · right
    refine ⟨hci, ?_, ?_⟩
    · rw [hγ i him, ← hcont]; funext k; simp only [Tree.content, cAdd]; omega
    · rw [← (G i).hneg, ← L.br_antisym] at h2
      exact h2

theorem halve_right_eq {d : Nat} (l : List (Tree d)) (y : Tree d) :
    Transport.right Tree.node l y = treeRight l y := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    show Tree.node b (Transport.right Tree.node bs y) = Tree.node b (treeRight bs y)
    rw [ih]

/-- Read a sibling-size path off `Transport.route`. -/
theorem halve_route_path {W : Type} (br : W → W → W) (wt : W → Nat)
    (pair : Nat → W → W → Prop) (P : Nat → W) (b : W) :
    ∀ m z0, Transport.route br wt pair P m b z0 → ∃ z : Nat → Nat, z m = z0 ∧
      (∀ j, j ≤ m → Transport.view br wt pair j b (z j)) ∧
      (∀ j, j < m → z j = z (j + 1) ∨ z j = z (j + 1) + wt (P j)) := by
  intro m
  induction m with
  | zero =>
    intro z0 h
    refine ⟨fun _ => z0, rfl, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have hj0 : j = 0 := by omega
    rw [hj0]
    exact h
  | succ m ih =>
    intro z0 h
    obtain ⟨hv, hr⟩ := h
    have hex : ∃ z1, Transport.route br wt pair P m b z1 ∧ (z1 = z0 ∨ z1 = z0 + wt (P m)) := by
      rcases hr with hr | hr
      · exact ⟨z0, hr, Or.inl rfl⟩
      · exact ⟨_, hr, Or.inr rfl⟩
    obtain ⟨z1, hr1, hz1⟩ := hex
    obtain ⟨z, hzm, hview, hstep⟩ := ih z1 hr1
    refine ⟨fun j => if j ≤ m then z j else z0, ?_, ?_, ?_⟩
    · have hm1 : ¬ (m + 1 ≤ m) := by omega
      simp only [hm1, ↓reduceIte]
    · intro j hj
      by_cases hjm : j ≤ m
      · simp only [hjm, ↓reduceIte]
        exact hview j hjm
      · have hj1 : j = m + 1 := by omega
        simp only [hjm, ↓reduceIte]
        rw [hj1]
        exact hv
    · intro j hj
      have hjm' : j ≤ m := by omega
      by_cases hjm : j + 1 ≤ m
      · simp only [hjm', hjm, ↓reduceIte]
        exact hstep j (by omega)
      · have hj' : j = m := by omega
        simp only [hjm', hjm, ↓reduceIte]
        rw [hj', hzm]
        exact hz1

theorem halving {d : Nat} (L : GradedLieRing d) (m : Nat) (G : Nat → LinearCtx L)
    (γ : Nat → Content d) (P : Nat → Tree d)
    (hG : ∀ j, j < m → ∀ z, (G (j + 1)).fn z = (G j).fn (L.br ((P j).eval L) z))
    (hγ : ∀ j, j < m → γ j = cAdd (P j).content (γ (j + 1)))
    (sel : Fin d → Bool)
    (hsel : ∀ j, j ≤ m → ∀ c, sel c = true → InC (G j) (γ j) (Tree.leaf c))
    (x y : Tree d) (xs : List (Fin d)) (hxs : ∀ c ∈ xs, sel c = true)
    (hlong : 2 ^ m ≤ xs.length)
    (hpair : pairAt (G m) (γ m) x (treeRight (xs.map Tree.leaf) y)) :
    ∃ c, sel c = true ∧ ∃ z : Nat → Nat,
      (∀ j, j ≤ m → ∃ U V : Tree d, V.weight = z j ∧
        pairAt (G j) (γ j) U (Tree.node (Tree.leaf c) V)) ∧
      (∀ j, j < m → z j = z (j + 1) ∨ z j = z (j + 1) + (P j).weight) := by
  have hok : ∀ b ∈ xs.map Tree.leaf, halve_sel sel b := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact ⟨c, rfl, hxs c hc⟩
  have hlive : halve_pair m G γ m x (Transport.right Tree.node (xs.map Tree.leaf) y) := by
    rw [halve_right_eq]
    exact ⟨Nat.le_refl m, hpair⟩
  have hlong' : 2 ^ m ≤ (xs.map Tree.leaf).length := by
    rw [List.length_map]; exact hlong
  obtain ⟨b, z0, hb, _, hroute⟩ :=
    Transport.compatible (br := Tree.node) (wt := Tree.weight) (pair := halve_pair m G γ)
      (P := P) (sel := halve_sel sel) (weight := fun _ _ => rfl)
      (move := halve_move m G γ sel hsel) (split := halve_split m G γ P hG hγ)
      m x y (xs.map Tree.leaf) hok hlive hlong'
  obtain ⟨c, rfl, hc⟩ := hb
  obtain ⟨z, _, hview, hstep⟩ :=
    halve_route_path Tree.node Tree.weight (halve_pair m G γ) P (Tree.leaf c) m z0 hroute
  refine ⟨c, hc, z, fun j hj => ?_, hstep⟩
  obtain ⟨U, V, hV, _, hp⟩ := hview j hj
  exact ⟨U, V, hV, hp⟩

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
