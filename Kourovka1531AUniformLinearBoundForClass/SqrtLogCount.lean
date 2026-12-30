/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogDefs

/-!
# Counting lemmas for the TRANSPORT formalization (c < n 2^(19A))

Pure list and Nat combinatorics used by the transport endpoint counts
and the sibling-path counts of §3.4 of the paper:

* `leftEnd_sparse`, `rightEnd_sparse`: the left (right) endpoints of
  intervals `I` with `|I| ≤ Q |I ∩ T|` number at most `Q |T|` (greedy
  removal of one witness interval at a time, strong induction on `|T|`);
* `count_range_inj_sparse`: an injective index map into a sparse set;
* `idxSpace_one`, `idxSpace_take`, `filter_idxSpace_last_bound`: index
  vectors over `SubexpLie.idxSpace`;
* union bounds and sum exchanges over lists, and an averaging lemma.

Core-only (no Mathlib).
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## Helpers -/

/-- A nonempty list has an element minimizing `f`. -/
theorem cnt_exists_argmin {α : Type} (l : List α) (hl : l ≠ []) (f : α → Nat) :
    ∃ a ∈ l, ∀ x ∈ l, f a ≤ f x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons y ys ih =>
    cases ys with
    | nil =>
      refine ⟨y, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact Nat.le_refl _
      · exact absurd hx List.not_mem_nil
    | cons z zs =>
      obtain ⟨a, ha, hmin⟩ := ih (List.cons_ne_nil z zs)
      by_cases hya : f y ≤ f a
      · refine ⟨y, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact Nat.le_refl _
        · exact Nat.le_trans hya (hmin x hx)
      · refine ⟨a, List.mem_cons_of_mem y ha, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; omega
        · exact hmin x hx

/-- A nonempty list has an element maximizing `f`. -/
theorem cnt_exists_argmax {α : Type} (l : List α) (hl : l ≠ []) (f : α → Nat) :
    ∃ a ∈ l, ∀ x ∈ l, f x ≤ f a := by
  induction l with
  | nil => exact absurd rfl hl
  | cons y ys ih =>
    cases ys with
    | nil =>
      refine ⟨y, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact Nat.le_refl _
      · exact absurd hx List.not_mem_nil
    | cons z zs =>
      obtain ⟨a, ha, hmax⟩ := ih (List.cons_ne_nil z zs)
      by_cases hya : f a ≤ f y
      · refine ⟨y, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact Nat.le_refl _
        · exact Nat.le_trans (hmax x hx) hya
      · refine ⟨a, List.mem_cons_of_mem y ha, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; omega
        · exact hmax x hx

/-- Filtering by a weaker predicate first does not change the result. -/
theorem cnt_filter_filter_of_imp {α : Type} (l : List α) (q r : α → Bool)
    (h : ∀ t, q t = true → r t = true) : (l.filter r).filter q = l.filter q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hq : q a
    · cases hr : r a
      · rw [List.filter_cons_of_neg (by rw [hr]; decide), ih,
          List.filter_cons_of_neg (by rw [hq]; decide)]
      · rw [List.filter_cons_of_pos hr, List.filter_cons_of_neg (by rw [hq]; decide), ih,
          List.filter_cons_of_neg (by rw [hq]; decide)]
    · rw [List.filter_cons_of_pos (h a hq), List.filter_cons_of_pos hq, ih,
        List.filter_cons_of_pos hq]

theorem cnt_not_of_bnot {P : Prop} [Decidable P] (h : (!decide P) = true) : ¬ P := by
  intro hp
  rw [decide_eq_true hp] at h
  exact absurd h (by decide)

theorem cnt_le_length (T : List Nat) (a b : Nat) : cnt T a b ≤ T.length :=
  List.length_filter_le _ _

theorem cnt_len_split (T : List Nat) (a b : Nat) :
    T.length = cnt T a b + (T.filter fun t => !decide (a ≤ t ∧ t ≤ b)).length :=
  SubexpLie.list_filter_split_len T _

/-- Removing the entries in `[a1,b1]` does not change counts on a disjoint interval. -/
theorem cnt_remove (T : List Nat) (a1 b1 a b : Nat) (h : b < a1 ∨ b1 < a) :
    cnt (T.filter fun t => !decide (a1 ≤ t ∧ t ≤ b1)) a b = cnt T a b := by
  unfold cnt
  rw [cnt_filter_filter_of_imp]
  intro t ht
  have hab := of_decide_eq_true ht
  cases hd : decide (a1 ≤ t ∧ t ≤ b1)
  · rfl
  · exact absurd (of_decide_eq_true hd) (by omega)

/-! ## Endpoint sparsity -/

theorem cnt_left_aux (Q N : Nat) : ∀ T : List Nat, T.length ≤ N →
    ∀ ps : List Nat, ps.Nodup → (∀ p ∈ ps, isLeftEnd Q T p) → ps.length ≤ Q * T.length := by
  induction N with
  | zero =>
    intro T hT ps _ hps
    cases ps with
    | nil => exact Nat.zero_le _
    | cons p ps' =>
      obtain ⟨b, hpb, hlen⟩ := hps p List.mem_cons_self
      have h1 := cnt_le_length T p b
      have h0 : cnt T p b = 0 := by omega
      rw [h0, Nat.mul_zero] at hlen
      omega
  | succ N ih =>
    intro T hT ps hnd hps
    by_cases hne : ps = []
    · rw [hne]; exact Nat.zero_le _
    obtain ⟨a1, ha1, hmin⟩ := cnt_exists_argmin ps hne (fun p => p)
    obtain ⟨b1, hab1, hlen1⟩ := hps a1 ha1
    have hc1 : 1 ≤ cnt T a1 b1 := by
      cases h : cnt T a1 b1 with
      | zero => rw [h, Nat.mul_zero] at hlen1; omega
      | succ k => omega
    have hsplitT := cnt_len_split T a1 b1
    have hT' : (T.filter fun t => !decide (a1 ≤ t ∧ t ≤ b1)).length ≤ N := by omega
    have hps_split := SubexpLie.list_filter_split_len ps (fun p => decide (p ≤ b1))
    have hlow : (ps.filter fun p => decide (p ≤ b1)).length ≤ b1 + 1 - a1 := by
      apply SubexpLie.nodup_interval_le _ 0 a1 (b1 + 1 - a1) (hnd.filter _)
      intro p hp
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
      have h3 : a1 ≤ p := hmin p hp1
      have h4 := of_decide_eq_true hp2
      omega
    have hhigh : (ps.filter fun p => !decide (p ≤ b1)).length ≤
        Q * (T.filter fun t => !decide (a1 ≤ t ∧ t ≤ b1)).length := by
      apply ih _ hT' _ (hnd.filter _)
      intro p hp
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
      have hpb : b1 < p := Nat.lt_of_not_le (cnt_not_of_bnot hp2)
      obtain ⟨b, hb, hblen⟩ := hps p hp1
      refine ⟨b, hb, ?_⟩
      rw [cnt_remove T a1 b1 p b (Or.inr hpb)]
      exact hblen
    have hmul : Q * T.length =
        Q * cnt T a1 b1 + Q * (T.filter fun t => !decide (a1 ≤ t ∧ t ≤ b1)).length := by
      rw [← Nat.mul_add, ← hsplitT]
    omega

theorem cnt_right_aux (Q N : Nat) : ∀ T : List Nat, T.length ≤ N →
    ∀ ps : List Nat, ps.Nodup → (∀ p ∈ ps, isRightEnd Q T p) → ps.length ≤ Q * T.length := by
  induction N with
  | zero =>
    intro T hT ps _ hps
    cases ps with
    | nil => exact Nat.zero_le _
    | cons p ps' =>
      obtain ⟨a, hap, hlen⟩ := hps p List.mem_cons_self
      have h1 := cnt_le_length T a p
      have h0 : cnt T a p = 0 := by omega
      rw [h0, Nat.mul_zero] at hlen
      omega
  | succ N ih =>
    intro T hT ps hnd hps
    by_cases hne : ps = []
    · rw [hne]; exact Nat.zero_le _
    obtain ⟨b1, hb1, hmax⟩ := cnt_exists_argmax ps hne (fun p => p)
    obtain ⟨a1, hab1, hlen1⟩ := hps b1 hb1
    have hc1 : 1 ≤ cnt T a1 b1 := by
      cases h : cnt T a1 b1 with
      | zero => rw [h, Nat.mul_zero] at hlen1; omega
      | succ k => omega
    have hsplitT := cnt_len_split T a1 b1
    have hT' : (T.filter fun t => !decide (a1 ≤ t ∧ t ≤ b1)).length ≤ N := by omega
    have hps_split := SubexpLie.list_filter_split_len ps (fun p => decide (a1 ≤ p))
    have hhigh : (ps.filter fun p => decide (a1 ≤ p)).length ≤ b1 + 1 - a1 := by
      apply SubexpLie.nodup_interval_le _ 0 a1 (b1 + 1 - a1) (hnd.filter _)
      intro p hp
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
      have h3 : p ≤ b1 := hmax p hp1
      have h4 := of_decide_eq_true hp2
      omega
    have hlow : (ps.filter fun p => !decide (a1 ≤ p)).length ≤
        Q * (T.filter fun t => !decide (a1 ≤ t ∧ t ≤ b1)).length := by
      apply ih _ hT' _ (hnd.filter _)
      intro p hp
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
      have hpa : p < a1 := Nat.lt_of_not_le (cnt_not_of_bnot hp2)
      obtain ⟨a, ha, halen⟩ := hps p hp1
      refine ⟨a, ha, ?_⟩
      rw [cnt_remove T a1 b1 a p (Or.inl hpa)]
      exact halen
    have hmul : Q * T.length =
        Q * cnt T a1 b1 + Q * (T.filter fun t => !decide (a1 ≤ t ∧ t ≤ b1)).length := by
      rw [← Nat.mul_add, ← hsplitT]
    omega

theorem leftEnd_sparse (Q : Nat) (hQ : 1 ≤ Q) (T : List Nat) :
    Sparse (isLeftEnd Q T) (Q * T.length) := by
  -- `hQ` is part of the fixed interface; the bound holds for every `Q`.
  have _ := hQ
  intro ps hnd hps
  exact cnt_left_aux Q T.length T (Nat.le_refl _) ps hnd hps

theorem rightEnd_sparse (Q : Nat) (hQ : 1 ≤ Q) (T : List Nat) :
    Sparse (isRightEnd Q T) (Q * T.length) := by
  -- `hQ` is part of the fixed interface; the bound holds for every `Q`.
  have _ := hQ
  intro ps hnd hps
  exact cnt_right_aux Q T.length T (Nat.le_refl _) ps hnd hps

theorem count_range_inj_sparse (D K : Nat) (f : Nat → Nat) (P : Nat → Prop) (hP : Sparse P K)
    (hf : ∀ x y, x < D → y < D → f x = f y → x = y) :
    ((List.range D).filter fun x => SubexpLie.propBool (P (f x))).length ≤ K := by
  have hnd : (((List.range D).filter fun x => SubexpLie.propBool (P (f x))).map f).Nodup := by
    apply nodup_map_on _ (List.nodup_range.filter _)
    intro x hx y hy hxy
    exact hf x y (List.mem_range.mp (List.mem_filter.mp hx).1)
      (List.mem_range.mp (List.mem_filter.mp hy).1) hxy
  have hall : ∀ p ∈ ((List.range D).filter fun x => SubexpLie.propBool (P (f x))).map f, P p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact (SubexpLie.propBool_eq_true _).mp (List.mem_filter.mp hx).2
  have h := hP _ hnd hall
  rw [List.length_map] at h
  exact h

/-! ## Index vectors -/

theorem idxSpace_one (D : Nat → Nat) (s : Nat) :
    SubexpLie.idxSpace D s 1 = (List.range (D s)).map fun x => [x] := by
  show (List.range (D s)).flatMap (fun x => (SubexpLie.idxSpace D (s + 1) 0).map
    fun xs => x :: xs) = _
  generalize List.range (D s) = l
  induction l with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, List.map_cons, ← ih]; rfl

theorem idxSpace_take (D : Nat → Nat) (s len r : Nat) (v : List Nat)
    (hv : v ∈ SubexpLie.idxSpace D s len) (hr : r ≤ len) :
    v.take r ∈ SubexpLie.idxSpace D s r := by
  have ⟨hlen, hb⟩ := (SubexpLie.idxSpace_spec D s len v).mp hv
  apply (SubexpLie.idxSpace_spec D s r (v.take r)).mpr
  refine ⟨by rw [List.length_take]; omega, fun t ht => ?_⟩
  have ht' : t < v.length := by rw [List.length_take] at ht; omega
  rw [List.getElem_take]
  exact hb t ht'

theorem filter_idxSpace_last_bound (D : Nat → Nat) (start l1 l3 : Nat) (pred : List Nat → Bool) (B : Nat)
    (hB : ∀ u ∈ SubexpLie.idxSpace D start l1,
      ((List.range (D (start + l1))).filter fun x => pred (u ++ [x])).length ≤ B) :
    ((SubexpLie.idxSpace D start (l1 + 1 + l3)).filter fun v => pred (v.take (l1 + 1))).length ≤
      SubexpLie.prodD D start l1 * B * SubexpLie.prodD D (start + l1 + 1) l3 := by
  apply SubexpLie.filter_idxSpace_mid_bound D start l1 1 l3 pred B
  intro p1 hp1
  rw [idxSpace_one, List.filter_map, List.length_map]
  exact hB p1 hp1

/-! ## Union bounds, sums and averaging -/

theorem filter_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter fun a => p a || q a).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp only [List.filter_cons, hp, hq, Bool.or_false, Bool.or_true, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;> omega

theorem filter_any_le {α β : Type} (l : List α) (is : List β) (p : β → α → Bool) :
    (l.filter fun a => is.any fun i => p i a).length ≤ (is.map fun i => (l.filter (p i)).length).sum := by
  induction is with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    have h : (l.filter fun a => ([] : List β).any fun i => p i a) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a _
      exact Bool.false_ne_true
    rw [h]
    exact Nat.le_refl _
  | cons i is ih =>
    have h := filter_or_le l (p i) (fun a => is.any fun i => p i a)
    rw [List.map_cons, List.sum_cons]
    exact Nat.le_trans h (Nat.add_le_add_left ih _)

theorem sum_map_ite_eq {α : Type} (l : List α) (p : α → Bool) (a : Nat) :
    (l.map fun x => if p x = true then a else 0).sum = a * (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases hp : p x
    · rw [List.filter_cons_of_neg (by rw [hp]; decide)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · rw [List.filter_cons_of_pos hp, List.length_cons, Nat.mul_succ]
      simp only [↓reduceIte]
      omega

theorem cnt_sum_map_add {β : Type} (m : List β) (g h : β → Nat) :
    (m.map fun b => g b + h b).sum = (m.map g).sum + (m.map h).sum := by
  induction m with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    omega

theorem cnt_sum_map_zero {β : Type} (m : List β) : (m.map fun _ => (0 : Nat)).sum = 0 := by
  induction m with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, List.sum_cons, ih]

theorem sum_comm_map {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map fun b => f a b).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact (cnt_sum_map_zero m).symm
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (cnt_sum_map_add m (fun b => f a b) (fun b => (as.map fun a => f a b).sum)).symm

theorem cnt_sum_ge {α : Type} (l : List α) (f : α → Nat) (c : Nat) (h : ∀ x ∈ l, c ≤ f x) :
    c * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem exists_le_average {α : Type} (l : List α) (hl : l ≠ []) (f : α → Nat) (M : Nat)
    (h : (l.map f).sum ≤ M) : ∃ a ∈ l, f a * l.length ≤ M := by
  obtain ⟨a, ha, hmin⟩ := cnt_exists_argmin l hl f
  exact ⟨a, ha, Nat.le_trans (cnt_sum_ge l f (f a) hmin) h⟩

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
