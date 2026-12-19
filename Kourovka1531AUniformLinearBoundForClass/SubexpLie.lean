/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-!
End-to-end pure-kernel Lean 4 formalization of the unconditional sub-exponential
class bound `word.length < n * 2 ^ (6 * A ^ 2)` for every pair of integers
`n >= 2` and `A >= 1` satisfying `2 * n <= 2 ^ (A ^ 3)`, every characteristic-free
content-graded alternating Lie ring `L : GradedLieRing d` (valid over any field
including char 2, and over Z) with per-generator active-output budgets `|H_b| <= n`
(`hRank`), and every nonzero left-normed word `word : List (Fin d)` using all `d`
generators (`hall : ∀ b : Fin d, b ∈ word`, `hnz : evalWord L word ≠ L.zero`).

Asymptotic note (outside Lean): optimizing `A` as a function of `n` yields
`c <= n * exp(O((log n)^(2/3)))`.

Architecture (combining the window-decoding and monotone-plateau
one-piece zero-division pure-Nat recipe with exact Jacobi split-set transfer and
minimal-split sliding on `GradedLieRing d`):
  1. Quadratic base case `quad_lie_bound`: `c <= n * n` for `n >= 2`, forcing `A >= 7`
     whenever `c >= n * 2 ^ (6 * A ^ 2)`.
  2. Exact char-free Jacobi split-set transfer (`split_transfer`) and minimal-split
     sliding (`min_split_slide`, `minSplit_chain_jacobi`) on `GradedLieRing d`
     (reusing `RecordsLie.stepStage_exists` and `RecordsLie.nested_jacobi_activeDeg`).
  3. Quantile doubling (`quantile_doubling`) and variable-branching monotone-bin tree
     (`D_i = 2^(i - 1) * n`, `P(i, d) = (u + 1 - i) * (u + 1)^(h - d) * h * 2^(u - 1) * n`).
  4. Backward rounded-loss window decoding (reusing `RecordsLie.window_count`) and
     union bound over the `M_win = A^2 - 2*A + 2` length-`2*A` windows in `[3*A^2, 4*A^2]`.
  5. Overlapping-window telescoping bound and pure-Nat arithmetic closure for all `A >= 7`
     proving `subexp_two_thirds_lie`: `word.length < n * 2 ^ (6 * A ^ 2)`.

Imports only `RecordsLie` (zero Mathlib imports), 0 sorry, 0 native_decide, 0 _private,
standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SubexpLie

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## 0. Core Helpers (Zero-Mathlib, Omega-Safe) -/

/-- Classical boolean decision without polluting the local `Decidable` typeclass
    context (so `omega` reflection always uses the core computable `Decidable` instance). -/
noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem propBool_eq_true (P : Prop) : propBool P = true ↔ P := by
  unfold propBool; exact Iff.of_eq (@decide_eq_true_eq P (Classical.propDecidable P))

theorem propBool_eq_false (P : Prop) : propBool P = false ↔ ¬ P := by
  unfold propBool; exact @decide_eq_false_iff_not P (Classical.propDecidable P)

theorem list_filter_split_len {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;>
      simp only [List.length_cons, List.filter_cons, hp, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] <;> omega

theorem list_filter_filter_le {α : Type} (l : List α) (p q : α → Bool) :
    ((l.filter p).filter q).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem list_filter_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp only [List.filter_cons, hp, hq, Bool.true_or, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;> omega

theorem list_dropLast_append_getLast {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: bs, _ => by
      change a :: ((b :: bs).dropLast ++ [(b :: bs).getLast (by simp)]) = a :: (b :: bs)
      rw [list_dropLast_append_getLast (b :: bs) (by simp)]

theorem list_take_eq_self {α : Type} (l : List α) (n : Nat) (h : l.length = n) :
    l.take n = l := by
  subst h; exact List.take_length

theorem list_drop_append_eq {α : Type} (l1 l2 : List α) (n : Nat) (h : l1.length = n) :
    (l1 ++ l2).drop n = l2 := by
  subst h
  induction l1 with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem list_getD_eq_getElem {α : Type} :
    ∀ (l : List α) (i : Nat) (d : α) (h : i < l.length), l.getD i d = l[i]'h
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: as, i + 1, d, h => list_getD_eq_getElem as i d (Nat.lt_of_succ_lt_succ h)

theorem list_getElem_congr_eq {α : Type} {l1 l2 : List α} (heq : l1 = l2)
    (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) :
    l1[i]'h1 = l2[i]'h2 := by
  subst heq; rfl

theorem list_mem_of_mem_take {α : Type} :
    ∀ (n : Nat) (l : List α) (x : α), x ∈ l.take n → x ∈ l
  | 0, _, _, hx => by simp at hx
  | _ + 1, [], _, hx => by simp at hx
  | n + 1, a :: as, x, hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (list_mem_of_mem_take n as x h)

theorem list_nodup_take {α : Type} :
    ∀ (n : Nat) (l : List α), l.Nodup → (l.take n).Nodup
  | 0, _, _ => List.nodup_nil
  | _ + 1, [], _ => List.nodup_nil
  | n + 1, a :: as, hnd => by
      have ⟨hnot, has⟩ := List.nodup_cons.mp hnd
      exact List.nodup_cons.mpr ⟨fun h => hnot (list_mem_of_mem_take n as a h), list_nodup_take n as has⟩

theorem list_nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: as, hnd, 0, 0, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, _, hj, heq => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      have hnot := (List.nodup_cons.mp hnd).1
      have hmem : a ∈ as := by rw [heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
      exact absurd hmem hnot
  | a :: as, hnd, i + 1, 0, hi, _, heq => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      have hnot := (List.nodup_cons.mp hnd).1
      have hmem : a ∈ as := by rw [← heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
      exact absurd hmem hnot
  | _ :: as, hnd, i + 1, j + 1, hi, hj, heq => by
      have ih := list_nodup_getElem_inj as (List.nodup_cons.mp hnd).2 i j
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
      omega

/-! ## 1. Quadratic Base Bound (`c <= n^2`) and `A >= 7` Forcing -/

/-- Every prefix length `2 <= k <= word.length` of a nonzero left-normed word is an
    active output degree of its `k`-th letter. -/
theorem evalWord_take_activeDeg {d : Nat} (L : GradedLieRing d)
    (a0 : Fin d) (rest : List (Fin d))
    (hnz : evalWord L (a0 :: rest) ≠ L.zero)
    (idx : Nat) (hidx : idx < rest.length) :
    L.ActiveDeg (rest[idx]'hidx) (idx + 2) := by
  have hsplit : rest = rest.take idx ++ (rest[idx]'hidx :: rest.drop (idx + 1)) := by
    have h1 := List.take_append_drop idx rest
    have h2 : rest.drop idx = rest[idx]'hidx :: rest.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx
    rw [← h2]; exact h1.symm
  have hev : evalWord L (a0 :: rest) =
      actLetters L (L.br (actLetters L (L.gen a0) (rest.take idx)) (L.gen (rest[idx]'hidx)))
        (rest.drop (idx + 1)) := by
    calc evalWord L (a0 :: rest)
        = actLetters L (L.gen a0) rest := rfl
      _ = actLetters L (L.gen a0) (rest.take idx ++ (rest[idx]'hidx :: rest.drop (idx + 1))) :=
            congrArg (actLetters L (L.gen a0)) hsplit
      _ = actLetters L (L.br (actLetters L (L.gen a0) (rest.take idx)) (L.gen (rest[idx]'hidx)))
            (rest.drop (idx + 1)) := by rw [actLetters_append, actLetters_cons]
  have hbr_nz : L.br (actLetters L (L.gen a0) (rest.take idx)) (L.gen (rest[idx]'hidx)) ≠ L.zero := by
    rw [hev] at hnz
    exact actLetters_prefix_ne_zero L hnz
  have hct : L.hasContent (cAdd (cUnit a0) (wordContent (rest.take idx)))
      (actLetters L (L.gen a0) (rest.take idx)) :=
    actLetters_hasContent L (L.hasContent_gen a0) (rest.take idx)
  have hact := L.activeDeg_of_br hct hbr_nz
  have hdeg : cDeg (cAdd (cUnit a0) (wordContent (rest.take idx))) + 1 = idx + 2 := by
    rw [cDeg_add, cDeg_unit, cDeg_wordContent, List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx)]
    omega
  rwa [hdeg] at hact

/-- Quadratic bound: for `n >= 2`, any nonzero full-support left-normed word in a
    `GradedLieRing d` with per-generator active-output budgets `|H_b| <= n` has length `<= n * n`. -/
theorem quad_lie_bound {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hn : 2 ≤ n)
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    word.length ≤ n * n := by
  classical
  by_cases hshort : word.length ≤ 2 * n
  · have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  · have hlong : 2 * n < word.length := by omega
    have ⟨_, hdn⟩ := content_gives_d_lt_n L n (by omega) hRank word hall hnz hlong
    cases hword : word with
    | nil => rw [hword] at hnz; exact absurd rfl hnz
    | cons a0 rest =>
      let Tb (b : Fin d) : List Nat := (Classical.choose (hRank b)).map cDeg
      have hTb_len : ∀ b, (Tb b).length ≤ n := fun b => by
        simpa [Tb] using (Classical.choose_spec (hRank b)).1
      have hTb_cov : ∀ b deg, L.ActiveDeg b deg → deg ∈ Tb b := by
        intro b deg ⟨α, hact, hdeg⟩
        exact List.mem_map.mpr ⟨α, (Classical.choose_spec (hRank b)).2 α hact, hdeg⟩
      let allDegs : List Nat := (List.finRange d).flatMap Tb
      have hallDegs_len : allDegs.length ≤ d * n := by
        have hlen_flat : ∀ (xs : List (Fin d)), (xs.flatMap Tb).length ≤ xs.length * n := by
          intro xs
          induction xs with
          | nil => simp
          | cons b bs ih =>
            have hb := hTb_len b
            rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            omega
        simpa [allDegs, List.length_finRange] using hlen_flat (List.finRange d)
      let reqDegs : List Nat := (List.range rest.length).map (· + 2)
      have hreq_nd : reqDegs.Nodup := by
        apply nodup_map_on _ List.nodup_range
        intro x _ y _ heq; omega
      have hreq_sub : ∀ x ∈ reqDegs, x ∈ allDegs := by
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
        have hidx' : idx < rest.length := List.mem_range.mp hidx
        have hact := evalWord_take_activeDeg L a0 rest (hword ▸ hnz) idx hidx'
        exact List.mem_flatMap.mpr ⟨rest[idx]'hidx', List.mem_finRange _, hTb_cov _ _ hact⟩
      have hle := nodup_le_of_subset reqDegs allDegs hreq_nd hreq_sub
      have hreq_len : reqDegs.length = rest.length := by simp [reqDegs]
      rw [hreq_len] at hle
      have hdn1 : d * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
      have hnn : (n - 1) * n + 1 ≤ n * n := by
        have h1 : (n - 1) * n + n = n * n := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      simp only [List.length_cons]
      omega

/-- Power-of-2 monotonicity helper: `2^a <= 2^b -> a <= b`. -/
theorem le_of_pow2_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hpow : 2 ^ b < 2 ^ a := by
      have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hlt
      have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
      rw [Nat.pow_succ] at h1
      omega
    omega

/-- From `c <= n^2`, `2 * n <= 2 ^ (A^3)`, and `n * 2 ^ (6 * A^2) <= c`, force `7 <= A`. -/
theorem force_A_ge_7 {n A c : Nat} (hn : 2 ≤ n)
    (h2n : 2 * n ≤ 2 ^ (A ^ 3)) (hc_quad : c ≤ n * n)
    (hbig : n * 2 ^ (6 * A ^ 2) ≤ c) : 7 ≤ A := by
  have hn_ge : 2 ^ (6 * A ^ 2) ≤ n := by
    have : n * 2 ^ (6 * A ^ 2) ≤ n * n := Nat.le_trans hbig hc_quad
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hpow : 2 ^ (6 * A ^ 2 + 1) ≤ 2 ^ (A ^ 3) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hn_ge) h2n
  have hexp : 6 * A ^ 2 + 1 ≤ A ^ 3 := le_of_pow2_le hpow
  by_cases hA7 : 7 ≤ A
  · exact hA7
  · exfalso
    have hlt : A ≤ 6 := by omega
    have hsq : A ^ 2 = A * A := by simp [Nat.pow_succ]
    have hcu : A ^ 3 = A * A * A := by simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hsq, hcu] at hexp
    have hle6 : A * A * A ≤ 6 * (A * A) := by
      rw [Nat.mul_comm (A * A) A]
      exact Nat.mul_le_mul_right (A * A) hlt
    omega

/-! ## 2. Admissible Splits, Exact Jacobi Split-Set Transfer, and Minimal-Split Sliding -/

/-- Helper: `evalWord` on a nonempty list appended with one letter. -/
theorem evalWord_append_singleton {d : Nat} (L : GradedLieRing d)
    (w : List (Fin d)) (hne : w ≠ []) (a : Fin d) :
    evalWord L (w ++ [a]) = L.br (evalWord L w) (L.gen a) := by
  cases w with
  | nil => exact absurd rfl hne
  | cons b bs =>
    change actLetters L (L.gen b) (bs ++ [a]) = L.br (actLetters L (L.gen b) bs) (L.gen a)
    rw [actLetters_append, actLetters_cons]
    rfl

/-- Helper: `evalWord` on `P ++ A` when `P` is nonempty equals `actLetters L (evalWord L P) A`. -/
theorem evalWord_append_of_ne_nil {d : Nat} (L : GradedLieRing d)
    (P A : List (Fin d)) (hP : P ≠ []) :
    evalWord L (P ++ A) = actLetters L (evalWord L P) A := by
  cases P with
  | nil => exact absurd rfl hP
  | cons b bs =>
    change actLetters L (L.gen b) (bs ++ A) = actLetters L (actLetters L (L.gen b) bs) A
    exact actLetters_append L (L.gen b) bs A

/-- Tree of a nonempty left-normed word `b :: bs`. -/
def wordTree {d : Nat} : (w : List (Fin d)) → w ≠ [] → Tree d
  | [], h => absurd rfl h
  | b :: bs, _ => Tree.combFrom (Tree.leaf b) bs

theorem wordTree_eval {d : Nat} (L : GradedLieRing d) (w : List (Fin d)) (hw : w ≠ []) :
    (wordTree w hw).eval L = evalWord L w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b bs => exact evalWord_combFrom L b bs

theorem wordTree_content {d : Nat} (w : List (Fin d)) (hw : w ≠ []) :
    (wordTree w hw).content = wordContent w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b bs =>
    simp [wordTree, Tree.combFrom_content, Tree.content, wordContent]

theorem wordTree_weight {d : Nat} (w : List (Fin d)) (hw : w ≠ []) :
    (wordTree w hw).weight = w.length := by
  rw [← Tree.cDeg_content, wordTree_content, cDeg_wordContent]

/-- Left-normed expansion of `[X, evalWord A]` under any additive context `E`:
    if `E([X, evalWord A]) != 0` with `A` nonempty, some permutation `A'` (same `wordContent`)
    satisfies `E(actLetters X A') != 0`. -/
theorem expand_br_leftNormed {d : Nat} (L : GradedLieRing d) :
    ∀ (k : Nat) (A : List (Fin d)), A.length = k → A ≠ [] →
      ∀ (E : LinearCtx L) (X : L.A),
        E.fn (L.br X (evalWord L A)) ≠ L.zero →
        ∃ A' : List (Fin d), wordContent A' = wordContent A ∧ E.fn (actLetters L X A') ≠ L.zero := by
  intro k
  induction k with
  | zero =>
    intro A hlen hne
    cases A with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro A hlen hne E X hnz
    let init := A.dropLast
    let last := A.getLast hne
    have hsplit : A = init ++ [last] := (list_dropLast_append_getLast A hne).symm
    have hinit_len : init.length = k := by
      simp [init, List.length_dropLast, hlen]
    cases hinit : init with
    | nil =>
      have hA_eq : A = [last] := by
        rw [hsplit, hinit]; rfl
      refine ⟨[last], by rw [hA_eq], ?_⟩
      rw [hA_eq] at hnz
      exact hnz
    | cons a0 as0 =>
      have hinit_ne : init ≠ [] := by rw [hinit]; simp
      have hEv : evalWord L A = L.br (evalWord L init) (L.gen last) := by
        rw [congrArg (evalWord L) hsplit]
        exact evalWord_append_singleton L init hinit_ne last
      rw [hEv, L.jacobi, E.hadd, E.hneg] at hnz
      rcases L.add_ne_zero_elim hnz with h1 | h2
      · obtain ⟨init', hct, hnz'⟩ :=
          ih init hinit_len hinit_ne (E.compBrLeft (L.gen last)) X h1
        refine ⟨init' ++ [last], ?_, ?_⟩
        · rw [congrArg wordContent hsplit, wordContent_append, wordContent_append, hct]
        · rw [actLetters_append, actLetters_cons]
          exact hnz'
      · have h2' : E.fn (L.br (L.br X (L.gen last)) (evalWord L init)) ≠ L.zero := L.neg_ne_zero h2
        obtain ⟨init', hct, hnz'⟩ :=
          ih init hinit_len hinit_ne E (L.br X (L.gen last)) h2'
        refine ⟨last :: init', ?_, ?_⟩
        · rw [congrArg wordContent hsplit, wordContent_append, wordContent, hct]
          funext i; simp only [wordContent, cAdd, cZero]; omega
        · exact hnz'

/-- Every bracket tree `T` nonzero under an additive context `E` expands to a nonzero
    left-normed word `U'` with the same content `wordContent U' = T.content`. -/
theorem expand_tree_leftNormed {d : Nat} (L : GradedLieRing d) (T : Tree d) :
    ∀ (E : LinearCtx L), E.fn (T.eval L) ≠ L.zero →
      ∃ U' : List (Fin d), U' ≠ [] ∧ wordContent U' = T.content ∧ E.fn (evalWord L U') ≠ L.zero := by
  induction T with
  | leaf b =>
    intro E hnz
    refine ⟨[b], by simp, ?_, hnz⟩
    simp [wordContent, Tree.content, cAdd_zero_right]
  | node T1 T2 ih1 ih2 =>
    intro E hnz
    obtain ⟨U1, hU1_ne, hU1_ct, hnz1⟩ := ih1 (E.compBrLeft (T2.eval L)) hnz
    obtain ⟨U2, hU2_ne, hU2_ct, hnz2⟩ := ih2 (E.compBrRight (evalWord L U1)) hnz1
    obtain ⟨U2', hU2'_ct, hnz3⟩ :=
      expand_br_leftNormed L U2.length U2 rfl hU2_ne E (evalWord L U1) hnz2
    refine ⟨U1 ++ U2', by intro h; exact hU1_ne (List.append_eq_nil_iff.mp h).1, ?_, ?_⟩
    · rw [wordContent_append, hU1_ct, hU2'_ct, hU2_ct]; rfl
    · rw [evalWord_append_of_ne_nil L U1 U2' hU1_ne]; exact hnz3

/-- Admissible split weight `w` of a `StageState L`: there exist nonempty left-normed words
    `P` (length `w`) and `U` (length `st.k - w`) partitioning `st.U.content` with
    `st.ctx.fn ([evalWord P, evalWord U]) != 0`. -/
def isAdmissible {d : Nat} {L : GradedLieRing d} (st : StageState L) (w : Nat) : Prop :=
  1 ≤ w ∧ w < st.k ∧
  ∃ P U : List (Fin d), P.length = w ∧ U.length = st.k - w ∧
    wordContent (P ++ U) = st.U.content ∧
    st.ctx.fn (L.br (evalWord L P) (evalWord L U)) ≠ L.zero

/-- Helper: child `StageState` formed from an admissible split `(P, U)` of `st`. -/
def childOfSplit {d : Nat} {L : GradedLieRing d} (st : StageState L)
    (P U : List (Fin d)) (hU_ne : U ≠ [])
    (hnz : st.ctx.fn (L.br (evalWord L P) (evalWord L U)) ≠ L.zero) : StageState L :=
  match U, hU_ne, hnz with
  | [], hne, _ => absurd rfl hne
  | u0 :: us, _, hnz' =>
    ⟨st.ctx.compBrRight (evalWord L P), u0, us, by
      change st.ctx.fn (L.br (evalWord L P) (((Tree.leaf u0).combFrom us).eval L)) ≠ L.zero
      rw [evalWord_combFrom]
      exact hnz'⟩

theorem childOfSplit_k {d : Nat} {L : GradedLieRing d} (st : StageState L)
    (P U : List (Fin d)) (hU_ne : U ≠ [])
    (hnz : st.ctx.fn (L.br (evalWord L P) (evalWord L U)) ≠ L.zero) :
    (childOfSplit st P U hU_ne hnz).k = U.length := by
  cases U with
  | nil => exact absurd rfl hU_ne
  | cons u0 us => simp [childOfSplit, StageState.k]; omega

theorem childOfSplit_content {d : Nat} {L : GradedLieRing d} (st : StageState L)
    (P U : List (Fin d)) (hU_ne : U ≠ [])
    (hnz : st.ctx.fn (L.br (evalWord L P) (evalWord L U)) ≠ L.zero) :
    (childOfSplit st P U hU_ne hnz).U.content = wordContent U := by
  cases U with
  | nil => exact absurd rfl hU_ne
  | cons u0 us =>
    simp [childOfSplit, StageState.U, Tree.combFrom_content, Tree.content, wordContent]

theorem childOfSplit_ctx {d : Nat} {L : GradedLieRing d} (st : StageState L)
    (P U : List (Fin d)) (hU_ne : U ≠ [])
    (hnz : st.ctx.fn (L.br (evalWord L P) (evalWord L U)) ≠ L.zero) (x : L.A) :
    (childOfSplit st P U hU_ne hnz).ctx.fn x = st.ctx.fn (L.br (evalWord L P) x) := by
  cases U with
  | nil => exact absurd rfl hU_ne
  | cons u0 us => rfl

/-- Exact char-free Jacobi split-set transfer on `GradedLieRing d`:
    for any admissible split `(P, U)` of weight `w`, every admissible split weight `v`
    of the child slot satisfies either `isAdmissible st v` or `isAdmissible st (v + w)`. -/
theorem split_transfer {d : Nat} {L : GradedLieRing d} (st : StageState L)
    (w : Nat) (hw1 : 1 ≤ w) (hwk : w < st.k)
    (P U : List (Fin d)) (hPlen : P.length = w) (hUlen : U.length = st.k - w)
    (hct : wordContent (P ++ U) = st.U.content)
    (hnz : st.ctx.fn (L.br (evalWord L P) (evalWord L U)) ≠ L.zero)
    (v : Nat) :
    let hU_ne : U ≠ [] := by intro h; rw [h] at hUlen; simp at hUlen; omega
    isAdmissible (childOfSplit st P U hU_ne hnz) v →
    isAdmissible st v ∨ isAdmissible st (v + w) := by
  intro hU_ne hv
  obtain ⟨hv1, hvk, A, B, hAlen, hBlen, hAB_ct, hAB_nz⟩ := hv
  rw [childOfSplit_k] at hvk hBlen
  rw [childOfSplit_content] at hAB_ct
  rw [childOfSplit_ctx] at hAB_nz
  have hP_ne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
  have hA_ne : A ≠ [] := by intro h; rw [h] at hAlen; simp at hAlen; omega
  have hB_ne : B ≠ [] := by intro h; rw [h] at hBlen; simp at hBlen; omega
  rw [L.jacobi, st.ctx.hadd, st.ctx.hneg] at hAB_nz
  rcases L.add_ne_zero_elim hAB_nz with h1 | h2
  · right
    obtain ⟨A', hA'_ct, hnz1⟩ :=
      expand_br_leftNormed L A.length A rfl hA_ne (st.ctx.compBrLeft (evalWord L B)) (evalWord L P) h1
    have hA'_len : A'.length = v := by
      rw [← cDeg_wordContent, hA'_ct, cDeg_wordContent, hAlen]
    refine ⟨by omega, by omega, P ++ A', B, by simp [hPlen, hA'_len]; omega, by omega, ?_, ?_⟩
    · rw [wordContent_append, wordContent_append, hA'_ct, cAdd_assoc, ← wordContent_append,
          hAB_ct, ← wordContent_append, hct]
    · rw [evalWord_append_of_ne_nil L P A' hP_ne]
      exact hnz1
  · left
    have h2' : st.ctx.fn (L.br (L.br (evalWord L P) (evalWord L B)) (evalWord L A)) ≠ L.zero :=
      L.neg_ne_zero h2
    obtain ⟨B', hB'_ct, hnz2⟩ :=
      expand_br_leftNormed L B.length B rfl hB_ne (st.ctx.compBrLeft (evalWord L A)) (evalWord L P) h2'
    have hB'_len : B'.length = st.k - w - v := by
      rw [← cDeg_wordContent, hB'_ct, cDeg_wordContent, hBlen, hUlen]
    have hnz2' : st.ctx.fn (L.br (evalWord L A) (evalWord L (P ++ B'))) ≠ L.zero := by
      rw [evalWord_append_of_ne_nil L P B' hP_ne]
      intro h0
      apply hnz2
      change st.ctx.fn (L.br (actLetters L (evalWord L P) B') (evalWord L A)) = L.zero
      rw [L.br_antisym, st.ctx.hneg, h0, L.neg_zero]
    refine ⟨hv1, by omega, A, P ++ B', hAlen, by simp [hPlen, hB'_len]; omega, ?_, hnz2'⟩
    · rw [wordContent_append, wordContent_append, hB'_ct, cAdd_comm (wordContent P),
          ← cAdd_assoc, ← wordContent_append, hAB_ct, cAdd_comm, ← wordContent_append, hct]

/-- Every input `1 <= p < st.k` admits an admissible split in `[p, p + 2 * n - 1]`,
    directly from `RecordsLie.stepStage_exists`. -/
theorem exists_admissible_in_window {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (st : StageState L) (p : Nat) (hp1 : 1 ≤ p) (hpk : p < st.k) :
    ∃ w : Nat, p ≤ w ∧ w < p + 2 * n ∧ isAdmissible st w := by
  obtain ⟨step⟩ := stepStage_exists L n hDegRank st p hp1 hpk
  have hnz0 : st.ctx.fn (L.br (step.CTree.eval L) (step.next.U.eval L)) ≠ L.zero := by
    rw [← step.hctx_eq]; exact step.next.hnz
  obtain ⟨P, hP_ne, hP_ct, hP_nz⟩ :=
    expand_tree_leftNormed L step.CTree (st.ctx.compBrLeft (step.next.U.eval L)) hnz0
  let U := step.next.b0 :: step.next.bs
  have hU_eval : evalWord L U = step.next.U.eval L :=
    (evalWord_combFrom L step.next.b0 step.next.bs).symm
  have hU_ct : wordContent U = step.next.U.content := by
    simp [U, StageState.U, Tree.combFrom_content, Tree.content, wordContent]
  have hPlen : P.length = p + step.W.length := by
    rw [← cDeg_wordContent, hP_ct, Tree.cDeg_content, step.hCTree_w]
  have hUlen : U.length = st.k - (p + step.W.length) := by
    have hk := step.hk_eq
    have hU : U.length = step.next.k := by simp [U, StageState.k]; omega
    omega
  have hN := step.hN_le
  have hk_next : 1 ≤ step.next.k := by simp [StageState.k]
  have hk_eq := step.hk_eq
  refine ⟨p + step.W.length, by omega, by omega, by omega, by omega, P, U, hPlen, hUlen, ?_, ?_⟩
  · rw [wordContent_append, hP_ct, hU_ct, step.hct_eq]
  · rw [hU_eval]; exact hP_nz

/-- Minimum admissible split weight in `[p, p + 2 * n - 1]`. -/
theorem exists_min_admissible {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (st : StageState L) (p : Nat) (hp1 : 1 ≤ p) (hpk : p < st.k) :
    ∃ w : Nat, p ≤ w ∧ w < p + 2 * n ∧ isAdmissible st w ∧
      ∀ v : Nat, p ≤ v → v < w → ¬ isAdmissible st v := by
  classical
  have hex := exists_admissible_in_window L n hDegRank st p hp1 hpk
  -- Strong induction on the upper witness `w0`
  have hmin : ∀ (k : Nat), (∃ w, p ≤ w ∧ w ≤ p + k ∧ isAdmissible st w) →
      ∃ w, p ≤ w ∧ w ≤ p + k ∧ isAdmissible st w ∧ ∀ v, p ≤ v → v < w → ¬ isAdmissible st v := by
    intro k
    induction k with
    | zero =>
      intro ⟨w, hpw, hwk, hadm⟩
      have heq : w = p := by omega
      rw [heq] at hadm
      exact ⟨p, Nat.le_refl _, Nat.le_refl _, hadm, fun v hv1 hv2 => by omega⟩
    | succ k ih =>
      intro ⟨w, hpw, hwk, hadm⟩
      by_cases hlt : ∃ w', p ≤ w' ∧ w' ≤ p + k ∧ isAdmissible st w'
      · obtain ⟨w', h1, h2, h3, h4⟩ := ih hlt
        exact ⟨w', h1, by omega, h3, h4⟩
      · have hw_eq : w = p + (k + 1) := by
          by_cases hle : w ≤ p + k
          · exact absurd ⟨w, hpw, hle, hadm⟩ hlt
          · omega
        rw [hw_eq] at hadm
        refine ⟨p + (k + 1), by omega, Nat.le_refl _, hadm, fun v hv1 hv2 hv_adm => ?_⟩
        exact hlt ⟨v, hv1, by omega, hv_adm⟩
  obtain ⟨w0, hw0_ge, hw0_lt, hw0_adm⟩ := hex
  obtain ⟨w, h1, h2, h3, h4⟩ := hmin (2 * n - 1) ⟨w0, hw0_ge, by omega, hw0_adm⟩
  exact ⟨w, h1, by omega, h3, h4⟩

/-- Contrapositive of `expand_tree_leftNormed`: if `v` is not an admissible split weight
    of `st`, then `st.ctx.fn ([T1.eval, T2.eval]) = 0` for every pair of trees `(T1, T2)`
    with `cDeg T1.content = v` and `cAdd T1.content T2.content = st.U.content`. -/
theorem not_admissible_tree_br_eq_zero {d : Nat} {L : GradedLieRing d}
    (st : StageState L) (v : Nat) (hv1 : 1 ≤ v) (hvk : v < st.k)
    (hnot : ¬ isAdmissible st v)
    (T1 T2 : Tree d) (hdeg1 : cDeg T1.content = v)
    (hct : cAdd T1.content T2.content = st.U.content) :
    st.ctx.fn (L.br (T1.eval L) (T2.eval L)) = L.zero := by
  classical
  by_cases h0 : st.ctx.fn (L.br (T1.eval L) (T2.eval L)) = L.zero
  · exact h0
  · exfalso
    obtain ⟨P, _, hP_ct, hnz1⟩ :=
      expand_tree_leftNormed L T1 (st.ctx.compBrLeft (T2.eval L)) h0
    obtain ⟨U, _, hU_ct, hnz2⟩ :=
      expand_tree_leftNormed L T2 (st.ctx.compBrRight (evalWord L P)) hnz1
    have hPlen : P.length = v := by rw [← cDeg_wordContent, hP_ct, hdeg1]
    have hPU_ct : wordContent (P ++ U) = st.U.content := by
      rw [wordContent_append, hP_ct, hU_ct, hct]
    have hUlen : U.length = st.k - v := by
      have hd := congrArg cDeg hPU_ct
      rw [cDeg_wordContent, List.length_append, hPlen, Tree.cDeg_content, StageState.U_weight] at hd
      omega
    exact hnot ⟨hv1, hvk, P, U, hPlen, hUlen, hPU_ct, hnz2⟩

/-- Left-bracketing a list of outer letters `E` onto an element `X`:
    `actLeft [e1, e2, ...] X = [... [e2, [e1, X]]...]`. -/
def actLeft {d : Nat} (L : GradedLieRing d) : List (Fin d) → L.A → L.A
  | [], X => X
  | e :: es, X => actLeft L es (L.br (L.gen e) X)

theorem actLeft_add {d : Nat} (L : GradedLieRing d) (E : List (Fin d)) (X Y : L.A) :
    actLeft L E (L.add X Y) = L.add (actLeft L E X) (actLeft L E Y) := by
  induction E generalizing X Y with
  | nil => rfl
  | cons e es ih => simp only [actLeft, L.br_add_right, ih]

theorem actLeft_neg {d : Nat} (L : GradedLieRing d) (E : List (Fin d)) (X : L.A) :
    actLeft L E (L.neg X) = L.neg (actLeft L E X) := by
  induction E generalizing X with
  | nil => rfl
  | cons e es ih => simp only [actLeft, L.br_neg_right, ih]

/-- Compose a `LinearCtx` with `actLeft L E`. -/
def compActLeft {d : Nat} {L : GradedLieRing d} (ctx : LinearCtx L) (E : List (Fin d)) :
    LinearCtx L where
  fn := fun X => ctx.fn (actLeft L E X)
  hadd := fun X Y => by rw [actLeft_add, ctx.hadd]
  hneg := fun X => by rw [actLeft_neg, ctx.hneg]

/-- Key vanishing invariant: if `st` has no admissible split in `[p, w_min - 1]`,
    then bracketing any list `E` of outer letters around `[T1, T2]` vanishes under `st.ctx`
    whenever `p <= cDeg T1.content` and `cDeg T1.content + E.length < w_min`. -/
theorem outer_letters_vanish {d : Nat} {L : GradedLieRing d}
    (st : StageState L) (p w_min : Nat) (hp1 : 1 ≤ p) (hwk : w_min < st.k)
    (hmin : ∀ v, p ≤ v → v < w_min → ¬ isAdmissible st v) :
    ∀ (E : List (Fin d)) (T1 T2 : Tree d),
      p ≤ cDeg T1.content →
      cDeg T1.content + E.length < w_min →
      cAdd (wordContent E) (cAdd T1.content T2.content) = st.U.content →
      st.ctx.fn (actLeft L E (L.br (T1.eval L) (T2.eval L))) = L.zero := by
  intro E
  induction E with
  | nil =>
    intro T1 T2 hpT hTw hct
    simp only [actLeft, List.length_nil, Nat.add_zero] at hTw ⊢
    rw [wordContent, cAdd_zero_left] at hct
    exact not_admissible_tree_br_eq_zero st (cDeg T1.content) (by omega) (by omega)
      (hmin _ hpT hTw) T1 T2 rfl hct
  | cons e es ih =>
    intro T1 T2 hpT hTw hct
    simp only [actLeft, List.length_cons] at hTw ⊢
    rw [L.jacobi, actLeft_add, actLeft_neg, st.ctx.hadd, st.ctx.hneg]
    have hct_eq : cAdd (wordContent es) (cAdd (cAdd (cUnit e) T1.content) T2.content) = st.U.content := by
      rw [← hct]; funext i; simp only [wordContent, cAdd]; omega
    have h1 : st.ctx.fn (actLeft L es (L.br ((Tree.node (Tree.leaf e) T1).eval L) (T2.eval L))) = L.zero := by
      apply ih (Tree.node (Tree.leaf e) T1) T2
      · simp [Tree.content, cDeg_add, cDeg_unit]; omega
      · simp [Tree.content, cDeg_add, cDeg_unit]; omega
      · simpa [Tree.content] using hct_eq
    have hct_eq2 : cAdd (wordContent es) (cAdd T1.content (cAdd (cUnit e) T2.content)) = st.U.content := by
      rw [← hct_eq]; funext i; simp only [cAdd]; omega
    have h2' : st.ctx.fn (actLeft L es (L.br (T1.eval L) ((Tree.node (Tree.leaf e) T2).eval L))) = L.zero := by
      apply ih T1 (Tree.node (Tree.leaf e) T2)
      · exact hpT
      · omega
      · simpa [Tree.content] using hct_eq2
    have h2 : st.ctx.fn (actLeft L es (L.br (L.br (L.gen e) (T2.eval L)) (T1.eval L))) = L.zero := by
      rw [L.br_antisym, actLeft_neg, st.ctx.hneg]
      change L.neg (st.ctx.fn (actLeft L es (L.br (T1.eval L) ((Tree.node (Tree.leaf e) T2).eval L)))) = L.zero
      rw [h2', L.neg_zero]
    change L.add (st.ctx.fn (actLeft L es (L.br ((Tree.node (Tree.leaf e) T1).eval L) (T2.eval L))))
      (L.neg (st.ctx.fn (actLeft L es (L.br (L.br (L.gen e) (T2.eval L)) (T1.eval L))))) = L.zero
    rw [h1, h2, L.neg_zero, L.zero_add]

/-- Minimal-split sliding lemma: if `w_min` is the least admissible split weight `>= p` of `st`,
    and `actLeft E ([actLetters Q R, T_U])` is nonzero under `st.ctx` with `|Q| >= p` and
    `|Q| + |R| + |E| = w_min`, then sliding all letters of `R` outside preserves non-vanishing! -/
theorem min_split_slide_aux {d : Nat} {L : GradedLieRing d}
    (st : StageState L) (p w_min : Nat) (hp1 : 1 ≤ p) (hwk : w_min < st.k)
    (hmin : ∀ v, p ≤ v → v < w_min → ¬ isAdmissible st v) :
    ∀ (k : Nat) (R E : List (Fin d)) (Q T_U : Tree d),
      R.length = k →
      p ≤ cDeg Q.content →
      cDeg Q.content + R.length + E.length = w_min →
      cAdd (wordContent E) (cAdd (cAdd Q.content (wordContent R)) T_U.content) = st.U.content →
      st.ctx.fn (actLeft L E (L.br (actLetters L (Q.eval L) R) (T_U.eval L))) ≠ L.zero →
      ∃ E' : List (Fin d), st.ctx.fn (actLeft L E' (L.br (Q.eval L) (T_U.eval L))) ≠ L.zero := by
  intro k
  induction k with
  | zero =>
    intro R E Q T_U hRlen _ _ _ hnz
    cases R with
    | nil => exact ⟨E, hnz⟩
    | cons _ _ => simp at hRlen
  | succ k ih =>
    intro R E Q T_U hRlen hpQ hsum hct hnz
    have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen
    let R0 := R.dropLast
    let a := R.getLast hRne
    have hsplit : R = R0 ++ [a] := (list_dropLast_append_getLast R hRne).symm
    have hR0_len : R0.length = k := by simp [R0, List.length_dropLast, hRlen]
    let Q0 := Tree.combFrom Q R0
    have hQ0_eval : Q0.eval L = actLetters L (Q.eval L) R0 := combFrom_eval_eq_actLetters L Q R0
    have hQ0_ct : Q0.content = cAdd Q.content (wordContent R0) := Tree.combFrom_content Q R0
    have hR_ct : wordContent R = cAdd (wordContent R0) (cUnit a) := by
      rw [congrArg wordContent hsplit, wordContent_append]
      funext i; simp only [wordContent, cAdd, cZero]; omega
    have hbr_eq : actLetters L (Q.eval L) R = L.br (Q0.eval L) (L.gen a) := by
      rw [congrArg (actLetters L (Q.eval L)) hsplit, actLetters_append, actLetters_cons, ← hQ0_eval]; rfl
    rw [hbr_eq] at hnz
    -- Jacobi: [[Q0, a], T_U] = [Q0, [a, T_U]] - [a, [Q0, T_U]]
    -- Use antisymmetry + L.jacobi: [T_U, [Q0, a]] = [[T_U, Q0], a] - [[T_U, a], Q0]
    have hjac : L.br (L.br (Q0.eval L) (L.gen a)) (T_U.eval L) =
        L.add (L.br (Q0.eval L) (L.br (L.gen a) (T_U.eval L)))
          (L.neg (L.br (L.gen a) (L.br (Q0.eval L) (T_U.eval L)))) := by
      have h1 := L.jacobi (Q0.eval L) (L.gen a) (T_U.eval L)
      -- h1 : [Q0, [a, T_U]] = [[Q0, a], T_U] - [[Q0, T_U], a]
      -- Since -[[Q0, T_U], a] = [a, [Q0, T_U]], we get [[Q0, a], T_U] = [Q0, [a, T_U]] - [a, [Q0, T_U]]!
      have hanti : L.neg (L.br (L.br (Q0.eval L) (T_U.eval L)) (L.gen a)) =
          L.br (L.gen a) (L.br (Q0.eval L) (T_U.eval L)) := by
        rw [L.br_antisym (L.gen a)]
      rw [hanti] at h1
      have h2 := congrArg (fun u => L.add u (L.neg (L.br (L.gen a) (L.br (Q0.eval L) (T_U.eval L))))) h1
      rw [L.add_assoc, L.add_neg, L.add_zero] at h2
      exact h2.symm
    rw [hjac, actLeft_add, actLeft_neg, st.ctx.hadd, st.ctx.hneg] at hnz
    -- First term vanishes by `outer_letters_vanish`!
    have hQ0_deg : cDeg Q0.content = cDeg Q.content + k := by
      rw [hQ0_ct, cDeg_add, cDeg_wordContent, hR0_len]
    have hct1 : cAdd (wordContent E) (cAdd Q0.content (Tree.node (Tree.leaf a) T_U).content) = st.U.content := by
      rw [hQ0_ct, Tree.content, Tree.content]
      rw [← hct, hR_ct]
      congr 1
      rw [← cAdd_assoc (cAdd Q.content (wordContent R0)), cAdd_assoc Q.content]
    have hterm1 : st.ctx.fn (actLeft L E (L.br (Q0.eval L) (L.br (L.gen a) (T_U.eval L)))) = L.zero := by
      change st.ctx.fn (actLeft L E (L.br (Q0.eval L) ((Tree.node (Tree.leaf a) T_U).eval L))) = L.zero
      exact outer_letters_vanish st p w_min hp1 hwk hmin E Q0 (Tree.node (Tree.leaf a) T_U)
        (by omega) (by omega) hct1
    rw [hterm1, L.zero_add] at hnz
    have hnz2 : st.ctx.fn (actLeft L (a :: E) (L.br (actLetters L (Q.eval L) R0) (T_U.eval L))) ≠ L.zero := by
      simp only [actLeft, ← hQ0_eval]
      exact L.neg_ne_zero hnz
    have hct2 : cAdd (wordContent (a :: E)) (cAdd (cAdd Q.content (wordContent R0)) T_U.content) = st.U.content := by
      rw [← hct, hR_ct]; funext i; simp only [wordContent, cAdd]; omega
    exact ih R0 (a :: E) Q T_U hR0_len hpQ (by simp; omega) hct2 hnz2

/-- Minimal-split slide theorem: for any `r <= w_min - p`, the prefix `P.take (p + r)`
    brackets nontrivially against ANY surviving child tree `T_U` under some outer linear context. -/
theorem min_split_slide {d : Nat} {L : GradedLieRing d}
    (st : StageState L) (p w_min : Nat) (hp1 : 1 ≤ p) (hpw : p ≤ w_min) (hwk : w_min < st.k)
    (hmin : ∀ v, p ≤ v → v < w_min → ¬ isAdmissible st v)
    (P U : List (Fin d)) (hPlen : P.length = w_min)
    (hct_PU : wordContent (P ++ U) = st.U.content)
    (T_U : Tree d) (hTU_ct : T_U.content = wordContent U)
    (hnz : st.ctx.fn (L.br (evalWord L P) (T_U.eval L)) ≠ L.zero)
    (r : Nat) (hr : r ≤ w_min - p) :
    ∃ (E : LinearCtx L),
      E.fn (L.br (evalWord L (P.take (p + r))) (T_U.eval L)) ≠ L.zero := by
  let Ql := P.take (p + r)
  let Rl := P.drop (p + r)
  have hQlen : Ql.length = p + r := by simp [Ql, List.length_take, hPlen]; omega
  have hQne : Ql ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen; omega
  have hRlen : Rl.length = w_min - (p + r) := by simp [Rl, List.length_drop, hPlen]
  have hPR : Ql ++ Rl = P := List.take_append_drop (p + r) P
  let Q := wordTree Ql hQne
  have hQ_eval : Q.eval L = evalWord L Ql := wordTree_eval L Ql hQne
  have hQ_ct : Q.content = wordContent Ql := wordTree_content Ql hQne
  have hQ_deg : cDeg Q.content = p + r := by rw [hQ_ct, cDeg_wordContent, hQlen]
  have hP_eval : evalWord L P = actLetters L (Q.eval L) Rl := by
    rw [hQ_eval, ← evalWord_append_of_ne_nil L Ql Rl hQne, hPR]
  have hct_all : cAdd (wordContent ([] : List (Fin d))) (cAdd (cAdd Q.content (wordContent Rl)) T_U.content) = st.U.content := by
    rw [wordContent, cAdd_zero_left, hQ_ct, ← wordContent_append, hPR, hTU_ct, ← wordContent_append, hct_PU]
  obtain ⟨E', hnz'⟩ := min_split_slide_aux st p w_min hp1 hwk hmin Rl.length Rl [] Q T_U
    rfl (by omega) (by simp [hQ_deg, hRlen]; omega) hct_all (by simpa [actLeft, hP_eval] using hnz)
  exact ⟨compActLeft st.ctx E', by simpa [compActLeft, hQ_eval] using hnz'⟩

/-- Deterministic minimal-split step structure from `st` at input `p >= 1`. -/
structure MinSplitStep {d : Nat} (L : GradedLieRing d) (st : StageState L) (p : Nat) where
  w : Nat
  P : List (Fin d)
  U : List (Fin d)
  hp1 : 1 ≤ p
  hw_ge : p ≤ w
  hw_lt_k : w < st.k
  hPlen : P.length = w
  hUlen : U.length = st.k - w
  hU_ne : U ≠ []
  hct : wordContent (P ++ U) = st.U.content
  hnz : st.ctx.fn (L.br (evalWord L P) (evalWord L U)) ≠ L.zero
  hmin : ∀ v, p ≤ v → v < w → ¬ isAdmissible st v

def MinSplitStep.next {d : Nat} {L : GradedLieRing d} {st : StageState L} {p : Nat}
    (s : MinSplitStep L st p) : StageState L :=
  childOfSplit st s.P s.U s.hU_ne s.hnz

/-- Iterated minimal-split chain of length `m`. -/
inductive MinSplitChain {d : Nat} (L : GradedLieRing d) : StageState L → List Nat → Type where
  | nil (st : StageState L) : MinSplitChain L st []
  | cons {st : StageState L} {p : Nat} {ps : List Nat}
      (step : MinSplitStep L st p) (tail : MinSplitChain L step.next ps) :
      MinSplitChain L st (p :: ps)

def MinSplitChain.endState {d : Nat} {L : GradedLieRing d} {st : StageState L} {ps : List Nat} :
    MinSplitChain L st ps → StageState L
  | .nil st => st
  | .cons _ tail => tail.endState

def MinSplitChain.wList {d : Nat} {L : GradedLieRing d} {st : StageState L} {ps : List Nat} :
    MinSplitChain L st ps → List Nat
  | .nil _ => []
  | .cons step tail => step.w :: tail.wList

theorem MinSplitChain.wList_length {d : Nat} {L : GradedLieRing d} {st : StageState L} {ps : List Nat}
    (ch : MinSplitChain L st ps) : ch.wList.length = ps.length := by
  induction ch with
  | nil _ => rfl
  | cons _ _ ih => simp [MinSplitChain.wList, ih]

theorem MinSplitChain.sum_wList {d : Nat} {L : GradedLieRing d} {st : StageState L} {ps : List Nat}
    (ch : MinSplitChain L st ps) : ch.endState.k + ch.wList.sum = st.k := by
  induction ch with
  | nil _ => simp [MinSplitChain.endState, MinSplitChain.wList]
  | cons step tail ih =>
    rename_i st0 p0 ps0
    simp only [MinSplitChain.endState, MinSplitChain.wList, List.sum_cons]
    have hnext : step.next.k = st0.k - step.w := by
      rw [MinSplitStep.next, childOfSplit_k, step.hUlen]
    have hwk := step.hw_lt_k
    omega

/-- Canonical terminal generator of a `StageState` of weight `>= 2`. -/
def lastLetter {d : Nat} {L : GradedLieRing d} (st : StageState L) (h2 : 2 ≤ st.k) : Fin d :=
  st.bs.getLast (by intro h; simp [StageState.k, h] at h2)

/-- Build the right-nested tree `T = [P_1, [P_2, ..., [P_m, [V, b]]...]]` for a `MinSplitChain`
    whose final state has `k >= 2`, with canonical terminal generator `b = lastLetter ch.endState`. -/
theorem minSplitChain_rightNest {d : Nat} {L : GradedLieRing d} {st : StageState L} {ps : List Nat}
    (ch : MinSplitChain L st ps) (hend : 2 ≤ ch.endState.k) :
    ∃ cs : List (Tree d),
      (rightNest cs (lastLetter ch.endState hend)).content = st.U.content ∧
      st.ctx.fn ((rightNest cs (lastLetter ch.endState hend)).eval L) ≠ L.zero ∧
      cs.map Tree.weight = ch.wList ++ [ch.endState.k - 1] := by
  induction ch with
  | nil st =>
    have hbs_ne : st.bs ≠ [] := by intro h; simp [MinSplitChain.endState, StageState.k, h] at hend
    let b := lastLetter st hend
    have hsplit : st.bs = st.bs.dropLast ++ [b] :=
      (list_dropLast_append_getLast st.bs hbs_ne).symm
    let V := Tree.combFrom (Tree.leaf st.b0) st.bs.dropLast
    have hU_eq : st.U = Tree.node V (Tree.leaf b) := by
      change Tree.combFrom (Tree.leaf st.b0) st.bs = Tree.combFrom V [b]
      rw [← Tree.combFrom_append, ← hsplit]
    refine ⟨[V], ?_, ?_, ?_⟩
    · change (Tree.node V (Tree.leaf b)).content = st.U.content; rw [← hU_eq]
    · change st.ctx.fn ((Tree.node V (Tree.leaf b)).eval L) ≠ L.zero
      rw [← hU_eq]; exact st.hnz
    · simp only [MinSplitChain.endState, StageState.k] at hend
      simp only [List.map_cons, List.map_nil, MinSplitChain.wList, List.nil_append, MinSplitChain.endState]
      congr 1
      simp [V, Tree.combFrom_weight, Tree.weight, List.length_dropLast, StageState.k]
      omega
  | cons step tail ih =>
    rename_i st0 p0 ps0
    obtain ⟨cs, hct, hnz, hw⟩ := ih hend
    have hPne : step.P ≠ [] := by
      intro h; have hPl := step.hPlen; rw [h] at hPl; simp at hPl
      have := step.hp1; have := step.hw_ge; omega
    let PT := wordTree step.P hPne
    refine ⟨PT :: cs, ?_, ?_, ?_⟩
    · change cAdd PT.content (rightNest cs (lastLetter tail.endState hend)).content = st0.U.content
      rw [wordTree_content, hct, MinSplitStep.next, childOfSplit_content, ← wordContent_append, step.hct]
    · simp only [PT, MinSplitChain.endState, rightNest, Tree.eval, wordTree_eval]
      simpa [MinSplitStep.next, childOfSplit_ctx] using hnz
    · simp only [PT, List.map_cons, wordTree_weight, step.hPlen, hw, MinSplitChain.wList,
        MinSplitChain.endState, List.cons_append]

/-- Iterated Jacobi along any `MinSplitChain`: for any position `idx < ps.length` and any
    `r <= ch.wList[idx] - ps[idx]`, there exists a subset mask `s < 2 ^ (ps.length - idx)` with
    `ps[idx] + 1 + r + bitSumFrom 0 ((ch.wList.drop (idx + 1)) ++ [ch.endState.k - 1]) s`
    an active output degree of `b := lastLetter ch.endState hend`! -/
theorem minSplitChain_jacobi {d : Nat} {L : GradedLieRing d} {st : StageState L} {ps : List Nat}
    (ch : MinSplitChain L st ps) (hend : 2 ≤ ch.endState.k) :
    ∀ (idx : Nat) (hidx : idx < ps.length) (r : Nat),
      r ≤ ch.wList[idx]'(by rw [ch.wList_length]; exact hidx) - ps[idx]'hidx →
      ∃ s : Nat, s < 2 ^ (ps.length - idx) ∧
        L.ActiveDeg (lastLetter ch.endState hend)
          (ps[idx]'hidx + 1 + r +
            bitSumFrom 0 (ch.wList.drop (idx + 1) ++ [ch.endState.k - 1]) s) := by
  induction ch with
  | nil _ => intro _ hidx; simp at hidx
  | cons step tail ih =>
    rename_i st0 p0 ps0
    intro idx hidx r hr
    cases idx with
    | zero =>
      simp only [MinSplitChain.wList, List.getElem_cons_zero] at hr
      obtain ⟨cs, hct, hnz, hw⟩ := minSplitChain_rightNest tail hend
      have hct' : (rightNest cs (lastLetter tail.endState hend)).content = wordContent step.U := by
        simpa [MinSplitStep.next, childOfSplit_content] using hct
      have hnz' : st0.ctx.fn (L.br (evalWord L step.P) ((rightNest cs (lastLetter tail.endState hend)).eval L)) ≠ L.zero := by
        simpa [MinSplitStep.next, childOfSplit_ctx] using hnz
      obtain ⟨E, hEnz⟩ :=
        min_split_slide st0 p0 step.w step.hp1 step.hw_ge step.hw_lt_k step.hmin step.P step.U
          step.hPlen step.hct (rightNest cs (lastLetter tail.endState hend)) hct' hnz' r hr
      let Ql := step.P.take (p0 + r)
      have hQlen : Ql.length = p0 + r := by
        simp [Ql, List.length_take, step.hPlen]; have := step.hw_ge; omega
      obtain ⟨ms, hms_len, hact⟩ :=
        nested_jacobi_activeDeg L (lastLetter tail.endState hend) cs
          (wordContent Ql) (evalWord L Ql) E (evalWord_hasContent L Ql) hEnz
      have hcs_len : cs.length = ps0.length + 1 := by
        have := congrArg List.length hw
        simp [tail.wList_length] at this
        exact this
      refine ⟨maskToNat ms, ?_, ?_⟩
      · have hlt := maskToNat_lt ms
        rw [hms_len, hcs_len] at hlt
        simpa using hlt
      · rw [maskedWeightSum_eq_bitSum cs ms hms_len, hw, cDeg_wordContent, hQlen] at hact
        have hadd : p0 + r + 1 = p0 + 1 + r := by omega
        rw [hadd] at hact
        simpa [MinSplitChain.wList, MinSplitChain.endState] using hact
    | succ idx' =>
      have hidx' : idx' < ps0.length := by simp at hidx; omega
      have hsub : (p0 :: ps0).length - (idx' + 1) = ps0.length - idx' := by simp
      rw [hsub]
      simpa [MinSplitChain.wList, MinSplitChain.endState] using ih hend idx' hidx' r hr



/-! ## 3. Quantile Doubling, Variable-Branching Monotone Tree, and Path Enumeration -/

/-- Number of inputs `p ∈ [1, X]` admitting a split in `[p, p + T - 1]`. -/
noncomputable def Fcount {d : Nat} {L : GradedLieRing d} (st : StageState L) (T X : Nat) : Nat :=
  ((List.range X).filter (fun idx => propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + T ∧ isAdmissible st w))).length

theorem Fcount_mono_X {d : Nat} {L : GradedLieRing d} (st : StageState L) (T X1 X2 : Nat)
    (hX : X1 ≤ X2) : Fcount st T X1 ≤ Fcount st T X2 := by
  unfold Fcount
  apply nodup_le_of_subset _ _ (nodup_filter _ List.nodup_range)
  intro idx hidx
  have ⟨h1, h2⟩ := List.mem_filter.mp hidx
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have := List.mem_range.mp h1; omega), h2⟩

theorem Fcount_zero_T {d : Nat} {L : GradedLieRing d} (st : StageState L) (X : Nat) :
    Fcount st 0 X = 0 := by
  unfold Fcount
  have h : ((List.range X).filter (fun idx =>
      propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 0 ∧ isAdmissible st w))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro idx _
    rw [propBool_eq_true]
    rintro ⟨w, h1, h2, _⟩; omega
  rw [h]; rfl

theorem Fcount_eq_X_of_two_n {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (st : StageState L) (T X : Nat) (hT : 2 * n ≤ T) (hXk : X < st.k) :
    Fcount st T X = X := by
  unfold Fcount
  have h : (List.range X).filter (fun idx =>
      propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + T ∧ isAdmissible st w)) = List.range X := by
    rw [List.filter_eq_self]
    intro idx hidx
    have hlt := List.mem_range.mp hidx
    rw [propBool_eq_true]
    obtain ⟨w, hw1, hw2, hadm⟩ := exists_admissible_in_window L n hDegRank st (idx + 1) (by omega) (by omega)
    exact ⟨w, hw1, by omega, hadm⟩
  rw [h, List.length_range]

/-- Quantile doubling from exact Jacobi split-set transfer:
    `Fcount step.next T X <= 2 * Fcount st T (X + step.w)`. -/
theorem quantile_doubling {d : Nat} {L : GradedLieRing d} {st : StageState L} {p : Nat}
    (step : MinSplitStep L st p) (T X : Nat) :
    Fcount step.next T X ≤ 2 * Fcount st T (X + step.w) := by
  let Pchild (idx : Nat) : Bool :=
    propBool (∃ v, idx + 1 ≤ v ∧ v < idx + 1 + T ∧ isAdmissible step.next v)
  let Ppar (idx : Nat) : Bool :=
    propBool (∃ v, idx + 1 ≤ v ∧ v < idx + 1 + T ∧ isAdmissible st v)
  let A := (List.range X).filter Pchild
  let B := (List.range (X + step.w)).filter Ppar
  have hA_nd : A.Nodup := nodup_filter _ List.nodup_range
  let A1 := A.filter Ppar
  let A2 := A.filter (fun idx => !Ppar idx)
  have hsplit : A.length = A1.length + A2.length := by
    have hgen : ∀ (l : List Nat), l.length = (l.filter Ppar).length + (l.filter (fun x => !Ppar x)).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases hx : Ppar x <;> simp [hx, ih] <;> omega
    exact hgen A
  have hA1_le : A1.length ≤ B.length := by
    apply nodup_le_of_subset _ _ (nodup_filter _ hA_nd)
    intro idx hidx
    have ⟨hA_mem, hP⟩ := List.mem_filter.mp hidx
    have hR := List.mem_range.mp (List.mem_filter.mp hA_mem).1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hP⟩
  have hA2_le : A2.length ≤ B.length := by
    have hmap_nd : (A2.map (· + step.w)).Nodup := by
      apply nodup_map_on _ (nodup_filter _ hA_nd)
      intro x _ y _ heq; omega
    have hsub : ∀ y ∈ A2.map (· + step.w), y ∈ B := by
      intro y hy
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hy
      have ⟨hA_mem, hnotP⟩ := List.mem_filter.mp hidx
      have ⟨hR_mem, hPc⟩ := List.mem_filter.mp hA_mem
      have hR := List.mem_range.mp hR_mem
      have ⟨v, hv1, hv2, hv_adm⟩ := (propBool_eq_true _).mp hPc
      have htr := split_transfer st step.w (by have := step.hp1; have := step.hw_ge; omega)
        step.hw_lt_k step.P step.U step.hPlen step.hUlen step.hct step.hnz v hv_adm
      rcases htr with hpar | hshift
      · exfalso
        have htrue : Ppar idx = true := (propBool_eq_true _).mpr ⟨v, hv1, hv2, hpar⟩
        simp [htrue] at hnotP
      · refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
        exact (propBool_eq_true _).mpr ⟨v + step.w, by omega, by omega, hshift⟩
    have hle := nodup_le_of_subset _ _ hmap_nd hsub
    simpa using hle
  change A.length ≤ 2 * B.length
  omega

/-- Pure-Nat schedule parameters for the one-piece `c < n * 2^(6 * A^2)` proof. -/
def schU (A : Nat) : Nat := 4 * A * A
def schS0 (A : Nat) : Nat := 3 * A * A
def schL (A : Nat) : Nat := 2 * A
def schMwin (A : Nat) : Nat := A * A - 2 * A + 2
def schDelta (A : Nat) : Nat := A * A
def schD (n i : Nat) : Nat := 2 ^ (i - 1) * n
def schP (A n i d : Nat) : Nat :=
  (schU A + 1 - i) * (schU A + 1) ^ (A - d) * A * 2 ^ (schU A - 1) * n
def schH (A n : Nat) : Nat :=
  schP A n 1 1 + 2 * n + 2 ^ (A ^ 3)

/-- Top bin `d = A` always qualifies: `schP A n i A >= A * schD n i` for `1 <= i <= schU A`. -/
theorem schP_top_qualifies (A n i : Nat) (_hA : 1 ≤ A) (hi1 : 1 ≤ i) (hiu : i ≤ schU A) :
    A * schD n i ≤ schP A n i A := by
  unfold schP schD
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  have h1 : 1 ≤ schU A + 1 - i := by omega
  have h2 : 2 ^ (i - 1) ≤ 2 ^ (schU A - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 1 * A * 2 ^ (i - 1) * n ≤ (schU A + 1 - i) * A * 2 ^ (schU A - 1) * n := by
    have ha : 1 * A ≤ (schU A + 1 - i) * A := Nat.mul_le_mul_right A h1
    have hb : (1 * A) * 2 ^ (i - 1) ≤ ((schU A + 1 - i) * A) * 2 ^ (schU A - 1) :=
      Nat.mul_le_mul ha h2
    exact Nat.mul_le_mul_right n hb
  have heq : A * (2 ^ (i - 1) * n) = 1 * A * 2 ^ (i - 1) * n := by
    rw [Nat.one_mul, Nat.mul_assoc]
  rw [heq]; exact h3

/-- `schP` is nonincreasing in `d`. -/
theorem schP_anti_d (A n i d1 d2 : Nat) (hd : d1 ≤ d2) :
    schP A n i d2 ≤ schP A n i d1 := by
  unfold schP
  have hpow : (schU A + 1) ^ (A - d2) ≤ (schU A + 1) ^ (A - d1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right A (Nat.mul_le_mul_left _ hpow)))

/-- `schP A n i d <= schP A n 1 1` for all `1 <= i`, `1 <= d`. -/
theorem schP_le_P11 (A n i d : Nat) (hi : 1 ≤ i) (hd : 1 ≤ d) :
    schP A n i d ≤ schP A n 1 1 := by
  have h1 := schP_anti_d A n i 1 d hd
  have h2 : schP A n i 1 ≤ schP A n 1 1 := by
    unfold schP
    have hi' : schU A + 1 - i ≤ schU A + 1 - 1 := by omega
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right A (Nat.mul_le_mul_right _ hi')))
  exact Nat.le_trans h1 h2

/-- Transfer room: for `1 <= e < d <= A` and `1 <= i < schU A`,
    `schP A n (i + 1) e + schP A n i d + 2 * n <= schP A n i e`. -/
theorem schP_transfer_room (A n i e d : Nat) (hA : 1 ≤ A) (hi1 : 1 ≤ i) (hiu : i < schU A)
    (_he1 : 1 ≤ e) (hed : e < d) (hdA : d ≤ A) :
    schP A n (i + 1) e + schP A n i d + 2 * n ≤ schP A n i e := by
  let u := schU A
  let J := (u + 1) ^ (A - e - 1) * A * 2 ^ (u - 1) * n
  have hpow_split : (u + 1) ^ (A - e) = (u + 1) * (u + 1) ^ (A - e - 1) := by
    have h1 : A - e = (A - e - 1) + 1 := by omega
    calc (u + 1) ^ (A - e)
        = (u + 1) ^ ((A - e - 1) + 1) := congrArg ((u + 1) ^ ·) h1
      _ = (u + 1) * (u + 1) ^ (A - e - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiff : schP A n i e = schP A n (i + 1) e + (u + 1) * J := by
    unfold schP
    change (u + 1 - i) * (u + 1) ^ (A - e) * A * 2 ^ (u - 1) * n =
      (u + 1 - (i + 1)) * (u + 1) ^ (A - e) * A * 2 ^ (u - 1) * n + (u + 1) * J
    have hstep : u + 1 - i = (u + 1 - (i + 1)) + 1 := by omega
    rw [hstep, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    congr 1
    rw [hpow_split]; dsimp only [J]; ac_rfl
  have hPd_le : schP A n i d ≤ u * J := by
    unfold schP
    have h1 : u + 1 - i ≤ u := by omega
    have h2 : (u + 1) ^ (A - d) ≤ (u + 1) ^ (A - e - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (u + 1 - i) * (u + 1) ^ (A - d) ≤ u * (u + 1) ^ (A - e - 1) :=
      Nat.mul_le_mul h1 h2
    have h4 := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2 ^ (u - 1)) (Nat.mul_le_mul_right A h3))
    have h5 : u * (u + 1) ^ (A - e - 1) * A * 2 ^ (u - 1) * n = u * J := by
      dsimp only [J]; ac_rfl
    rw [h5] at h4; exact h4
  have h2n_le_J : 2 * n ≤ J := by
    have hu4 : 4 ≤ u := by
      dsimp only [u, schU]
      have hsq : 1 ≤ A * A := Nat.mul_le_mul hA hA
      have hmul : 4 * A * A = 4 * (A * A) := Nat.mul_assoc 4 A A
      omega
    have h2u : 2 ≤ 2 ^ (u - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hp1 : 1 ≤ (u + 1) ^ (A - e - 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : 1 * 1 * 2 ≤ (u + 1) ^ (A - e - 1) * A * 2 ^ (u - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hp1 hA) h2u
    have h2 := Nat.mul_le_mul_right n h1
    simpa [J] using h2
  rw [hdiff]
  have : (u + 1) * J = u * J + J := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Least qualifying bin `d ∈ [1, A]` at `(st, i)` (assuming `schP A n 1 1 < st.k` and `2*n <= 2^(A^3)`). -/
theorem exists_min_bin {d : Nat} (L : GradedLieRing d) (A n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (st : StageState L) (i : Nat) (hi1 : 1 ≤ i) (hiu : i ≤ schU A)
    (hk : schP A n 1 1 < st.k) :
    ∃ b : Nat, 1 ≤ b ∧ b ≤ A ∧
      b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (schP A n i b) ∧
      ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (schP A n i a) < a * schD n i := by
  classical
  have htop : A * schD n i ≤ Fcount st (2 ^ (A * schDelta A)) (schP A n i A) := by
    have hA3 : A * schDelta A = A ^ 3 := by
      unfold schDelta; simp [Nat.pow_succ, Nat.mul_assoc]
    rw [hA3]
    have hP_lt : schP A n i A < st.k := Nat.lt_of_le_of_lt (schP_le_P11 A n i A hi1 hA) hk
    rw [Fcount_eq_X_of_two_n L n hDegRank st (2 ^ (A ^ 3)) (schP A n i A) h2n hP_lt]
    exact schP_top_qualifies A n i hA hi1 hiu
  have hmin : ∀ k, (∃ b, 1 ≤ b ∧ b ≤ k ∧ b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (schP A n i b)) →
      ∃ b, 1 ≤ b ∧ b ≤ k ∧ b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (schP A n i b) ∧
        ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (schP A n i a) < a * schD n i := by
    intro k
    induction k with
    | zero => intro ⟨b, hb1, hb0, _⟩; omega
    | succ k ih =>
      intro ⟨b, hb1, hbk, hq⟩
      by_cases hlt : ∃ b', 1 ≤ b' ∧ b' ≤ k ∧ b' * schD n i ≤ Fcount st (2 ^ (b' * schDelta A)) (schP A n i b')
      · obtain ⟨b', h1, h2, h3, h4⟩ := ih hlt
        exact ⟨b', h1, by omega, h3, h4⟩
      · have hbeq : b = k + 1 := by
          by_cases hle : b ≤ k
          · exact absurd ⟨b, hb1, hle, hq⟩ hlt
          · omega
        subst hbeq
        refine ⟨k + 1, hb1, Nat.le_refl _, hq, fun a ha1 ha_lt => ?_⟩
        by_cases hge : a * schD n i ≤ Fcount st (2 ^ (a * schDelta A)) (schP A n i a)
        · exact absurd ⟨a, ha1, by omega, hge⟩ hlt
        · omega
  exact hmin A ⟨A, hA, Nat.le_refl _, htop⟩

/-- Exact-bin inputs in `[1, schP A n i b]` have size `>= schD n i` when `b` is the minimal qualifying bin! -/
theorem exact_bin_inputs_ge {d : Nat} {L : GradedLieRing d} (A n : Nat)
    (st : StageState L) (i b : Nat) (hb1 : 1 ≤ b)
    (hqual : b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (schP A n i b))
    (hmin : ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (schP A n i a) < a * schD n i) :
    let P_in (idx : Nat) : Bool :=
      propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ (b * schDelta A) ∧ isAdmissible st w)
    let P_prev (idx : Nat) : Bool :=
      if b = 1 then false
      else propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w)
    let good := ((List.range (schP A n i b)).filter (fun idx => P_in idx && !P_prev idx)).map (· + 1)
    schD n i ≤ good.length ∧ good.Nodup ∧
    (∀ p ∈ good, 1 ≤ p ∧ p ≤ schP A n i b ∧
      (∃ w, p ≤ w ∧ w < p + 2 ^ (b * schDelta A) ∧ isAdmissible st w) ∧
      (b = 1 ∨ ¬ ∃ w, p ≤ w ∧ w < p + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w)) := by
  intro P_in P_prev good
  let S_all := (List.range (schP A n i b)).filter P_in
  let S_good := (List.range (schP A n i b)).filter (fun idx => P_in idx && !P_prev idx)
  let S_bad := (List.range (schP A n i b)).filter (fun idx => P_in idx && P_prev idx)
  have hsplit : S_all.length = S_good.length + S_bad.length := by
    have hgen : ∀ (l : List Nat),
        (l.filter P_in).length =
        (l.filter (fun x => P_in x && !P_prev x)).length + (l.filter (fun x => P_in x && P_prev x)).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases h1 : P_in x <;> cases h2 : P_prev x <;> simp [h1, h2, ih] <;> omega
    exact hgen (List.range (schP A n i b))
  have hbad_lt : S_bad.length ≤ (b - 1) * schD n i := by
    by_cases hb : b = 1
    · have h0 : S_bad = [] := by
        rw [List.filter_eq_nil_iff]
        intro idx _; simp [P_prev, hb]
      rw [h0]; simp
    · have hb_ge2 : 2 ≤ b := by omega
      have hprev_lt : Fcount st (2 ^ ((b - 1) * schDelta A)) (schP A n i (b - 1)) < (b - 1) * schD n i :=
        hmin (b - 1) (by omega) (by omega)
      have hP_mono : schP A n i b ≤ schP A n i (b - 1) := schP_anti_d A n i (b - 1) b (by omega)
      have hmono := Fcount_mono_X st (2 ^ ((b - 1) * schDelta A)) (schP A n i b) (schP A n i (b - 1)) hP_mono
      have hsub : S_bad.length ≤ Fcount st (2 ^ ((b - 1) * schDelta A)) (schP A n i b) := by
        unfold Fcount
        apply nodup_le_of_subset _ _ (nodup_filter _ List.nodup_range)
        intro idx hidx
        have ⟨hR, hcond⟩ := List.mem_filter.mp hidx
        have hP2 : P_prev idx = true := (Bool.and_eq_true _ _).mp hcond |>.2
        simp only [P_prev, hb, ↓reduceIte] at hP2
        exact List.mem_filter.mpr ⟨hR, hP2⟩
      omega
  have hgood_ge : schD n i ≤ good.length := by
    have hmap : good.length = S_good.length := by simp [good, S_good]
    have hSall : S_all.length = Fcount st (2 ^ (b * schDelta A)) (schP A n i b) := rfl
    have hmul : b * schD n i = (b - 1) * schD n i + schD n i := by
      have h1 : b = (b - 1) + 1 := by omega
      calc b * schD n i = ((b - 1) + 1) * schD n i := congrArg (· * schD n i) h1
        _ = (b - 1) * schD n i + schD n i := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hgood_nd : good.Nodup := by
    apply nodup_map_on _ (nodup_filter _ List.nodup_range)
    intro x _ y _ heq; omega
  refine ⟨hgood_ge, hgood_nd, ?_⟩
  intro p hp
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hp
  have ⟨hR, hcond⟩ := List.mem_filter.mp hidx
  have hR' := List.mem_range.mp hR
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcond
  refine ⟨by omega, by omega, (propBool_eq_true _).mp h1, ?_⟩
  by_cases hb : b = 1
  · left; exact hb
  · right
    simp only [P_prev, hb, ↓reduceIte, Bool.not_eq_true'] at h2
    exact (propBool_eq_false _).mp h2

/-- Variable-branching index space `idxSpace D start len` of length `prodD D start len`. -/
def idxSpace (D : Nat → Nat) : (start len : Nat) → List (List Nat)
  | _, 0 => [[]]
  | start, len + 1 =>
      (List.range (D start)).flatMap fun x =>
        (idxSpace D (start + 1) len).map fun xs => x :: xs

def prodD (D : Nat → Nat) : (start len : Nat) → Nat
  | _, 0 => 1
  | start, len + 1 => D start * prodD D (start + 1) len

theorem idxSpace_length (D : Nat → Nat) (start len : Nat) :
    (idxSpace D start len).length = prodD D start len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    simp only [idxSpace, prodD]
    have hlen : ∀ (xs : List Nat),
        (xs.flatMap (fun x => (idxSpace D (start + 1) len).map (fun t => x :: t))).length =
        xs.length * (idxSpace D (start + 1) len).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ihxs =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ihxs, List.length_cons, Nat.succ_mul]
        omega
    rw [hlen, List.length_range, ih]

theorem idxSpace_nodup (D : Nat → Nat) (start len : Nat) :
    (idxSpace D start len).Nodup := by
  induction len generalizing start with
  | zero => simp [idxSpace]
  | succ len ih =>
    simp only [idxSpace]
    have hflat : ∀ (xs : List Nat), xs.Nodup →
        (xs.flatMap (fun x => (idxSpace D (start + 1) len).map (fun t => x :: t))).Nodup := by
      intro xs hnd
      induction xs with
      | nil => simp
      | cons x xs ihxs =>
        have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihxs hxs, ?_⟩
        · apply nodup_map_on _ (ih (start + 1))
          intro a _ b _ heq; exact (List.cons.inj heq).2
        · intro a ha b hb heq
          subst heq
          obtain ⟨t1, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y, hy, ht2⟩ := List.mem_flatMap.mp hb
          obtain ⟨t2, _, hcons⟩ := List.mem_map.mp ht2
          have : y = x := (List.cons.inj hcons).1
          exact hxnot (this ▸ hy)
    exact hflat (List.range (D start)) List.nodup_range

theorem idxSpace_spec (D : Nat → Nat) (start len : Nat) (v : List Nat) :
    v ∈ idxSpace D start len ↔ v.length = len ∧ ∀ t (ht : t < v.length), v[t]'ht < D (start + t) := by
  induction len generalizing start v with
  | zero =>
    cases v with
    | nil => simp [idxSpace]
    | cons _ _ => simp [idxSpace]
  | succ len ih =>
    constructor
    · intro hv
      obtain ⟨x, hx, hv'⟩ := List.mem_flatMap.mp hv
      obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hv'
      have hx' := List.mem_range.mp hx
      have ⟨hlen, hb⟩ := (ih (start + 1) xs).mp hxs
      refine ⟨by simp [hlen], fun t ht => ?_⟩
      cases t with
      | zero => simpa using hx'
      | succ t' =>
        have := hb t' (by simp at ht; omega)
        have hadd : start + (t' + 1) = start + 1 + t' := by omega
        simpa [hadd] using this
    · intro ⟨hlen, hb⟩
      cases v with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons] at hlen
        have hx : x < D start := hb 0 (Nat.zero_lt_succ _)
        have hxs : xs ∈ idxSpace D (start + 1) len := by
          apply (ih (start + 1) xs).mpr
          refine ⟨by omega, fun t ht => ?_⟩
          have := hb (t + 1) (by simp; omega)
          have hadd : start + (t + 1) = start + 1 + t := by omega
          simpa [hadd] using this
        exact List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨xs, hxs, rfl⟩⟩

theorem prodD_add (D : Nat → Nat) (start l1 l2 : Nat) :
    prodD D start (l1 + l2) = prodD D start l1 * prodD D (start + l1) l2 := by
  induction l1 generalizing start with
  | zero => simp [prodD]
  | succ l1 ih =>
    have h1 : l1 + 1 + l2 = (l1 + l2) + 1 := by omega
    rw [h1]
    simp only [prodD, ih (start + 1)]
    have h2 : start + 1 + l1 = start + (l1 + 1) := by omega
    rw [h2, Nat.mul_assoc]

/-- Exact formula for `prodD (schD n) start len = n^len * 2^(len * (start - 1) + len * (len - 1) / 2)`. -/
theorem prodD_schD (n start len : Nat) (hstart : 1 ≤ start) :
    prodD (schD n) start len = n ^ len * 2 ^ (len * (start - 1) + len * (len - 1) / 2) := by
  induction len generalizing start with
  | zero => simp [prodD]
  | succ len ih =>
    simp only [prodD, schD, ih (start + 1) (by omega)]
    have hexp : (start - 1) + (len * start + len * (len - 1) / 2) =
        (len + 1) * (start - 1) + (len + 1) * len / 2 := by
      have htri : (len + 1) * len / 2 = len + len * (len - 1) / 2 := by
        cases len with
        | zero => rfl
        | succ k =>
          have hmul : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
            rw [Nat.add_mul, Nat.mul_comm (k + 1) k]; omega
          rw [hmul, Nat.mul_add_div (by decide)]
          simp
      have hmul2 : len * start = len * (start - 1) + len := by
        have h1 : start = (start - 1) + 1 := by omega
        calc len * start = len * ((start - 1) + 1) := congrArg (len * ·) h1
          _ = len * (start - 1) + len := by rw [Nat.mul_add, Nat.mul_one]
      rw [htri, hmul2, Nat.succ_mul]
      omega
    have hsub_len : len + 1 - 1 = len := by omega
    rw [hsub_len]
    calc 2 ^ (start - 1) * n * (n ^ len * 2 ^ (len * (start + 1 - 1) + len * (len - 1) / 2))
        = (n * n ^ len) * (2 ^ (start - 1) * 2 ^ (len * start + len * (len - 1) / 2)) := by
            have : start + 1 - 1 = start := by omega
            rw [this]; ac_rfl
      _ = n ^ (len + 1) * 2 ^ ((len + 1) * (start - 1) + (len + 1) * len / 2) := by
            rw [Nat.pow_succ, Nat.mul_comm (n ^ len) n, ← Nat.pow_add, hexp]

/-- Counting lemma over `idxSpace`: if for every prefix `p1 ∈ idxSpace D start l1` and every
    suffix `p3 ∈ idxSpace D (start + l1 + l2) l3`, at most `B` middle segments `p2 ∈ idxSpace D (start + l1) l2`
    satisfy `pred (p1 ++ p2 ++ p3)` (in fact, even simpler: when `pred` depends ONLY on `p1 ++ p2`,
    multiply by `prodD D (start + l1 + l2) l3`!). -/
theorem filter_idxSpace_split (D : Nat → Nat) (start l1 l2 : Nat) (pred : List Nat → Bool) :
    ((idxSpace D start (l1 + l2)).filter pred).length =
    ((idxSpace D start l1).map fun p1 =>
      ((idxSpace D (start + l1) l2).filter fun p2 => pred (p1 ++ p2)).length).sum := by
  induction l1 generalizing start pred with
  | zero =>
    simp [idxSpace]
  | succ l1 ih =>
    have h1 : l1 + 1 + l2 = (l1 + l2) + 1 := by omega
    rw [h1]
    simp only [idxSpace]
    have hflat_filter : ∀ (xs : List Nat),
        ((xs.flatMap (fun x => (idxSpace D (start + 1) (l1 + l2)).map (fun t => x :: t))).filter pred).length =
        (xs.map fun x => ((idxSpace D (start + 1) (l1 + l2)).filter (fun t => pred (x :: t))).length).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ihxs =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ihxs]
        congr 1
        rw [List.filter_map, List.length_map]
        rfl
    rw [hflat_filter]
    have hflat_sum : ∀ (xs : List Nat) (f : List Nat → Nat),
        ((xs.flatMap (fun x => (idxSpace D (start + 1) l1).map (fun t => x :: t))).map f).sum =
        (xs.map fun x => ((idxSpace D (start + 1) l1).map (fun t => f (x :: t))).sum).sum := by
      intro xs f
      induction xs with
      | nil => simp
      | cons x xs ihxs =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ihxs]
        congr 1
        rw [List.map_map]
        rfl
    rw [hflat_sum]
    congr 1
    apply List.map_congr_left
    intro x _
    have hadd : start + 1 + l1 = start + (l1 + 1) := by omega
    have hrec := ih (start + 1) (fun t => pred (x :: t))
    simpa [hadd] using hrec

theorem filter_idxSpace_mid_bound (D : Nat → Nat) (start l1 l2 l3 : Nat)
    (pred : List Nat → Bool) (B : Nat)
    (hB : ∀ p1 ∈ idxSpace D start l1,
      ((idxSpace D (start + l1) l2).filter fun p2 => pred (p1 ++ p2)).length ≤ B) :
    ((idxSpace D start (l1 + l2 + l3)).filter fun v => pred (v.take (l1 + l2))).length ≤
    prodD D start l1 * B * prodD D (start + l1 + l2) l3 := by
  have h1 := filter_idxSpace_split D start (l1 + l2) l3 (fun v => pred (v.take (l1 + l2)))
  rw [h1]
  have hsum_le : ∀ {α : Type} (l : List α) (f : α → Nat) (C : Nat),
      (∀ a ∈ l, f a ≤ C) → (l.map f).sum ≤ l.length * C := by
    intro α l f C hC
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hC a (by simp)
      have has := ih (fun x hx => hC x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have hstep1 :
      ((idxSpace D start (l1 + l2)).map fun p12 =>
        ((idxSpace D (start + (l1 + l2)) l3).filter fun p3 => pred ((p12 ++ p3).take (l1 + l2))).length).sum =
      ((idxSpace D start (l1 + l2)).filter pred).length * prodD D (start + l1 + l2) l3 := by
    have htake : ∀ p12 ∈ idxSpace D start (l1 + l2),
        ((idxSpace D (start + (l1 + l2)) l3).filter fun p3 => pred ((p12 ++ p3).take (l1 + l2))).length =
        if pred p12 then prodD D (start + l1 + l2) l3 else 0 := by
      intro p12 hp12
      have hlen : p12.length = l1 + l2 := ((idxSpace_spec D start (l1 + l2) p12).mp hp12).1
      have htk : ∀ p3, (p12 ++ p3).take (l1 + l2) = p12 := fun p3 => by
        rw [List.take_append_of_le_length (by omega), list_take_eq_self p12 (l1 + l2) hlen]
      have hadd : start + (l1 + l2) = start + l1 + l2 := by omega
      cases hpr : pred p12
      · simp [htk, hpr]
      · simp only [htk, hpr, hadd, ↓reduceIte]
        rw [List.filter_eq_self.mpr (fun _ _ => rfl), idxSpace_length]
    have hgen : ∀ (l : List (List Nat)),
        (l.map fun p12 => if pred p12 then prodD D (start + l1 + l2) l3 else 0).sum =
        (l.filter pred).length * prodD D (start + l1 + l2) l3 := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        cases hpr : pred a
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, hpr, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, hpr, ↓reduceIte, List.length_cons, Nat.succ_mul, ih]
          omega
    have hcongr :
        ((idxSpace D start (l1 + l2)).map fun p12 =>
          ((idxSpace D (start + (l1 + l2)) l3).filter fun p3 => pred ((p12 ++ p3).take (l1 + l2))).length) =
        ((idxSpace D start (l1 + l2)).map fun p12 => if pred p12 then prodD D (start + l1 + l2) l3 else 0) :=
      List.map_congr_left htake
    rw [hcongr]
    exact hgen (idxSpace D start (l1 + l2))
  rw [hstep1]
  have h2 := filter_idxSpace_split D start l1 l2 pred
  rw [h2]
  have hle1 : ((idxSpace D start l1).map fun p1 =>
      ((idxSpace D (start + l1) l2).filter fun p2 => pred (p1 ++ p2)).length).sum ≤
      (idxSpace D start l1).length * B := hsum_le _ _ B hB
  rw [idxSpace_length] at hle1
  exact Nat.mul_le_mul_right _ hle1


/-! ## 4. Variable-Cap Backward Decoding, Monotone Walk, and Window Union Bound -/

/-- Product `∏_{i=0}^{k-1} f i`. -/
def prodFn (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => f 0 * prodFn (fun i => f (i + 1)) k

theorem prodFn_pos (f : Nat → Nat) (k : Nat) (h : ∀ i < k, 0 < f i) : 0 < prodFn f k := by
  induction k generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [prodFn]
    exact Nat.mul_pos (h 0 (by omega)) (ih (fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)))

theorem prodFn_mul (f g : Nat → Nat) (k : Nat) :
    prodFn (fun i => f i * g i) k = prodFn f k * prodFn g k := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [prodFn, ih]
    ac_rfl

theorem prodFn_congr (f g : Nat → Nat) (k : Nat) (h : ∀ i < k, f i = g i) :
    prodFn f k = prodFn g k := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [prodFn, h 0 (by omega), ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))]

theorem prodFn_const (c k : Nat) : prodFn (fun _ => c) k = c ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prodFn, ih, Nat.pow_succ, Nat.mul_comm]

theorem prodFn_pow2 (e : Nat → Nat) (k : Nat) :
    prodFn (fun i => 2 ^ e i) k = 2 ^ ((List.range k).map e).sum := by
  induction k generalizing e with
  | zero => simp [prodFn]
  | succ k ih =>
    simp only [prodFn, ih (fun i => e (i + 1))]
    rw [← Nat.pow_add, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rfl

/-- Variable-cap backward suffix bound on a `Nodup` list of length-`L` tuples:
    if at every coordinate `idx < L` and every suffix `tail`, the number of distinct values
    of `v[idx]` among `v ∈ S` with `v.drop (idx + 1) = tail` satisfies `(#vals) * B idx <= C idx`,
    then `S.length * prodFn B L <= prodFn C L`. -/
theorem backward_list_bound :
    ∀ (L : Nat) (B C : Nat → Nat) (S : List (List Nat)),
      S.Nodup →
      (∀ v ∈ S, v.length = L) →
      (∀ (idx : Nat), idx < L → ∀ tail : List Nat,
        (dedupList ((S.filter (fun v => decide (v.drop (idx + 1) = tail))).map (fun v => v.getD idx 0))).length * B idx ≤ C idx) →
      S.length * prodFn B L ≤ prodFn C L := by
  intro L
  induction L with
  | zero =>
    intro B C S hnd hlen _
    simp only [prodFn, Nat.mul_one]
    cases S with
    | nil => simp
    | cons v vs =>
      cases vs with
      | nil => simp
      | cons v2 vs2 =>
        exfalso
        have hv1 : v = [] := List.eq_nil_of_length_eq_zero (hlen v (by simp))
        have hv2 : v2 = [] := List.eq_nil_of_length_eq_zero (hlen v2 (by simp))
        have h1 := (List.nodup_cons.mp hnd).1
        apply h1; rw [hv1, ← hv2]; simp
  | succ L ih =>
    intro B C S hnd hlen hstep
    let tails := dedupList (S.map (fun v => v.drop 1))
    have htails_nd : tails.Nodup := nodup_dedupList _
    have htails_len : ∀ t ∈ tails, t.length = L := by
      intro t ht
      obtain ⟨v, hvS, rfl⟩ := List.mem_map.mp ((mem_dedupList _ t).mp ht)
      have hvlen := hlen v hvS
      simp [hvlen]
    -- Fiber over each tail has length <= (#distinct heads for that tail)
    have hfiber_le : ∀ t ∈ tails,
        (S.filter (fun v => decide (v.drop 1 = t))).length * B 0 ≤ C 0 := by
      intro t _
      let fib := S.filter (fun v => decide (v.drop 1 = t))
      have hfib_nd : fib.Nodup := nodup_filter _ hnd
      have hinj : (fib.map (fun v => v.getD 0 0)).Nodup := by
        apply nodup_map_on _ hfib_nd
        intro v1 hv1 v2 hv2 hget
        have ⟨hv1S, ht1⟩ := List.mem_filter.mp hv1
        have ⟨hv2S, ht2⟩ := List.mem_filter.mp hv2
        have hlen1 := hlen v1 hv1S
        have hlen2 := hlen v2 hv2S
        cases v1 with
        | nil => simp at hlen1
        | cons a1 t1 =>
          cases v2 with
          | nil => simp at hlen2
          | cons a2 t2 =>
            simp only [List.getD_cons_zero] at hget
            have hd1 : t1 = t := by simpa using of_decide_eq_true ht1
            have hd2 : t2 = t := by simpa using of_decide_eq_true ht2
            rw [hget, hd1, hd2]
      have hlen_eq : (dedupList (fib.map (fun v => v.getD 0 0))).length = fib.length := by
        rw [dedupList_length_eq_of_nodup _ hinj, List.length_map]
      rw [← hlen_eq]
      exact hstep 0 (by omega) t
    have hS_cov : ∀ v ∈ S, v.drop 1 ∈ tails := fun v hv =>
      (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
    -- Sum fibers: S.length * B 0 <= tails.length * C 0
    have hS_mul : S.length * B 0 ≤ tails.length * C 0 := by
      have hsum_eq : ∀ (ts : List (List Nat)), ts.Nodup →
          ∀ (xs : List (List Nat)), (∀ v ∈ xs, v.drop 1 ∈ ts) →
          (∀ t ∈ ts, (xs.filter (fun v => decide (v.drop 1 = t))).length * B 0 ≤ C 0) →
          xs.length * B 0 ≤ ts.length * C 0 := by
        intro ts hts_nd
        induction ts with
        | nil =>
          intro xs hcov _
          cases xs with
          | nil => simp
          | cons v _ => exact absurd (hcov v (by simp)) (by simp)
        | cons t0 ts ih_ts =>
          intro xs hcov hfb
          have ⟨ht0_not, hts'⟩ := List.nodup_cons.mp hts_nd
          let xs1 := xs.filter (fun v => decide (v.drop 1 = t0))
          let xs2 := xs.filter (fun v => !decide (v.drop 1 = t0))
          have hsp : xs.length = xs1.length + xs2.length :=
            list_filter_split_len xs (fun v => decide (v.drop 1 = t0))
          have h1 : xs1.length * B 0 ≤ C 0 := hfb t0 (by simp)
          have h2 : xs2.length * B 0 ≤ ts.length * C 0 := by
            apply ih_ts hts' xs2
            · intro v hv
              have ⟨hvxs, hne⟩ := List.mem_filter.mp hv
              rcases List.mem_cons.mp (hcov v hvxs) with heq | hmem
              · simp [heq] at hne
              · exact hmem
            · intro t ht
              have hsub_len : (xs2.filter (fun v => decide (v.drop 1 = t))).length ≤
                  (xs.filter (fun v => decide (v.drop 1 = t))).length :=
                list_filter_filter_le xs _ _
              exact Nat.le_trans (Nat.mul_le_mul_right (B 0) hsub_len) (hfb t (by simp [ht]))
          rw [hsp, Nat.add_mul, List.length_cons, Nat.succ_mul]
          omega
      exact hsum_eq tails htails_nd S hS_cov hfiber_le
    -- Apply IH to tails with shifted B, C!
    have hstep_tails : ∀ (idx : Nat), idx < L → ∀ tail : List Nat,
        (dedupList ((tails.filter (fun t => decide (t.drop (idx + 1) = tail))).map (fun t => t.getD idx 0))).length *
          B (idx + 1) ≤ C (idx + 1) := by
      intro idx hidx tail
      let lhsL := dedupList ((tails.filter (fun t => decide (t.drop (idx + 1) = tail))).map (fun t => t.getD idx 0))
      let rhsL := dedupList ((S.filter (fun v => decide (v.drop (idx + 1 + 1) = tail))).map (fun v => v.getD (idx + 1) 0))
      have hsub : ∀ x ∈ lhsL, x ∈ rhsL := by
        intro x hx
        obtain ⟨t, htF, rfl⟩ := List.mem_map.mp ((mem_dedupList _ x).mp hx)
        have ⟨ht_mem, ht_drop⟩ := List.mem_filter.mp htF
        obtain ⟨v, hvS, rfl⟩ := List.mem_map.mp ((mem_dedupList _ t).mp ht_mem)
        have hdrop2 : v.drop (idx + 1 + 1) = tail := by
          have hdd : (v.drop 1).drop (idx + 1) = v.drop (idx + 1 + 1) := by cases v <;> rfl
          rw [← hdd]
          exact of_decide_eq_true ht_drop
        have hget : (v.drop 1).getD idx 0 = v.getD (idx + 1) 0 := by
          cases v with
          | nil =>
            have hvlen := hlen [] hvS; simp at hvlen
          | cons a vs => rfl
        rw [hget]
        refine (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨v, ?_, rfl⟩)
        exact List.mem_filter.mpr ⟨hvS, decide_eq_true hdrop2⟩
      have hle := nodup_le_of_subset lhsL rhsL (nodup_dedupList _) hsub
      exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (hstep (idx + 1) (by omega) tail)
    have hih := ih (fun i => B (i + 1)) (fun i => C (i + 1)) tails htails_nd htails_len hstep_tails
    simp only [prodFn]
    calc S.length * (B 0 * prodFn (fun i => B (i + 1)) L)
        = (S.length * B 0) * prodFn (fun i => B (i + 1)) L := by rw [Nat.mul_assoc]
      _ ≤ (tails.length * C 0) * prodFn (fun i => B (i + 1)) L := Nat.mul_le_mul_right _ hS_mul
      _ = C 0 * (tails.length * prodFn (fun i => B (i + 1)) L) := by ac_rfl
      _ ≤ C 0 * prodFn (fun i => C (i + 1)) L := Nat.mul_le_mul_left _ hih

/-- Interval counting helper: if a `Nodup` list `ps` satisfies `lo <= p + shift` and
    `p + shift < lo + W` for every `p ∈ ps`, then `ps.length <= W`. -/
theorem nodup_interval_le (ps : List Nat) (shift lo W : Nat) (hnd : ps.Nodup)
    (hbounds : ∀ p ∈ ps, lo ≤ p + shift ∧ p + shift < lo + W) :
    ps.length ≤ W := by
  have hmap_nd : (ps.map (fun p => p + shift - lo)).Nodup := by
    apply nodup_map_on _ hnd
    intro p1 hp1 p2 hp2 heq
    have ⟨h1, _⟩ := hbounds p1 hp1
    have ⟨h2, _⟩ := hbounds p2 hp2
    omega
  have hsub : ∀ x ∈ ps.map (fun p => p + shift - lo), x ∈ List.range W := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have ⟨h1, h2⟩ := hbounds p hp
    exact List.mem_range.mpr (by omega)
  have hle := nodup_le_of_subset _ _ hmap_nd hsub
  simpa using hle

/-- Deterministic minimal-split step from `st` at input `p` (valid when `1 <= p < st.k`). -/
noncomputable def detMinStep {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (st : StageState L) (p : Nat) (hp1 : 1 ≤ p) (hpk : p < st.k) :
    MinSplitStep L st p := by
  have hex := exists_min_admissible L n hDegRank st p hp1 hpk
  let w := Classical.choose hex
  have hw := Classical.choose_spec hex
  have hadm := hw.2.2.1
  let P := Classical.choose hadm.2.2
  have hP := Classical.choose_spec hadm.2.2
  let U := Classical.choose hP
  have hU := Classical.choose_spec hP
  exact ⟨w, P, U, hp1, hw.1, hadm.2.1, hU.1, hU.2.1,
    by intro h; have hU2 : U.length = st.k - w := hU.2.1; rw [h] at hU2; simp at hU2; have := hadm.2.1; omega,
    hU.2.2.1, hU.2.2.2, hw.2.2.2⟩

theorem detMinStep_w_le_2n {d : Nat} (L : GradedLieRing d) (n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (st : StageState L) (p : Nat) (hp1 : 1 ≤ p) (hpk : p < st.k) :
    (detMinStep L n hDegRank st p hp1 hpk).w < p + 2 * n := by
  unfold detMinStep
  exact (Classical.choose_spec (exists_min_admissible L n hDegRank st p hp1 hpk)).2.1

-- Canonical deterministic step operator on `StageState L` (valid whenever `schP A n 1 1 < st.k`).
section MonotoneWalk

variable {d : Nat} (L : GradedLieRing d) (A n : Nat)
variable (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
variable (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))

noncomputable def chooseBin (st : StageState L) (i : Nat) : Nat :=
  if h : 1 ≤ i ∧ i ≤ schU A ∧ schP A n 1 1 < st.k then
    Classical.choose (exists_min_bin L A n hDegRank hA h2n st i h.1 h.2.1 h.2.2)
  else 1

theorem chooseBin_spec (st : StageState L) (i : Nat)
    (hi1 : 1 ≤ i) (hiu : i ≤ schU A) (hk : schP A n 1 1 < st.k) :
    let b := chooseBin L A n hDegRank hA h2n st i
    1 ≤ b ∧ b ≤ A ∧
    b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (schP A n i b) ∧
    ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (schP A n i a) < a * schD n i := by
  simp only [chooseBin, hi1, hiu, hk, and_self, ↓reduceDIte]
  exact Classical.choose_spec (exists_min_bin L A n hDegRank hA h2n st i hi1 hiu hk)

noncomputable def chooseInputs (st : StageState L) (i : Nat) : List Nat :=
  let b := chooseBin L A n hDegRank hA h2n st i
  let P_in (idx : Nat) : Bool :=
    propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ (b * schDelta A) ∧ isAdmissible st w)
  let P_prev (idx : Nat) : Bool :=
    if b = 1 then false
    else propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w)
  (((List.range (schP A n i b)).filter (fun idx => P_in idx && !P_prev idx)).map (· + 1)).take (schD n i)

theorem chooseInputs_spec (st : StageState L) (i : Nat)
    (hi1 : 1 ≤ i) (hiu : i ≤ schU A) (hk : schP A n 1 1 < st.k) :
    let b := chooseBin L A n hDegRank hA h2n st i
    let gs := chooseInputs L A n hDegRank hA h2n st i
    gs.length = schD n i ∧ gs.Nodup ∧
    ∀ p ∈ gs, 1 ≤ p ∧ p ≤ schP A n i b ∧
      (∃ w, p ≤ w ∧ w < p + 2 ^ (b * schDelta A) ∧ isAdmissible st w) ∧
      (b = 1 ∨ ¬ ∃ w, p ≤ w ∧ w < p + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w) := by
  have hbin := chooseBin_spec L A n hDegRank hA h2n st i hi1 hiu hk
  have hex := exact_bin_inputs_ge A n st i _ hbin.1 hbin.2.2.1 hbin.2.2.2
  have hlen : (chooseInputs L A n hDegRank hA h2n st i).length = schD n i := by
    simp only [chooseInputs, List.length_take]
    exact Nat.min_eq_left hex.1
  have hnd : (chooseInputs L A n hDegRank hA h2n st i).Nodup :=
    list_nodup_take _ _ hex.2.1
  refine ⟨hlen, hnd, fun p hp => hex.2.2 p (list_mem_of_mem_take _ _ p hp)⟩

/-- Monotonicity of `chooseBin` along any `detMinStep` from `chooseInputs`:
    if `i < schU A`, then `chooseBin st_child (i + 1) >= chooseBin st i`! -/
theorem chooseBin_mono_step (st : StageState L) (i : Nat)
    (hi1 : 1 ≤ i) (hiu : i < schU A)
    (hk : schP A n 1 1 < st.k)
    (p : Nat) (hp_mem : p ∈ chooseInputs L A n hDegRank hA h2n st i)
    (hk_next : schP A n 1 1 < (detMinStep L n hDegRank st p
      ((chooseInputs_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).1
      (Nat.lt_of_le_of_lt (Nat.le_trans ((chooseInputs_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).2.1
        (schP_le_P11 A n i _ hi1 (chooseBin_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).1)) hk)).next.k) :
    chooseBin L A n hDegRank hA h2n st i ≤
    chooseBin L A n hDegRank hA h2n
      (detMinStep L n hDegRank st p
        ((chooseInputs_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).1
        (Nat.lt_of_le_of_lt (Nat.le_trans ((chooseInputs_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).2.1
          (schP_le_P11 A n i _ hi1 (chooseBin_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).1)) hk)).next
      (i + 1) := by
  let b := chooseBin L A n hDegRank hA h2n st i
  have hb := chooseBin_spec L A n hDegRank hA h2n st i hi1 (by omega) hk
  have hp_sp := (chooseInputs_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem
  have hpk : p < st.k :=
    Nat.lt_of_le_of_lt (Nat.le_trans hp_sp.2.1 (schP_le_P11 A n i b hi1 hb.1)) hk
  let step := detMinStep L n hDegRank st p hp_sp.1 hpk
  let b' := chooseBin L A n hDegRank hA h2n step.next (i + 1)
  have hb' := chooseBin_spec L A n hDegRank hA h2n step.next (i + 1) (by omega) (by omega) hk_next
  by_cases hle : b ≤ b'
  · exact hle
  · exfalso
    have hlt : b' < b := by omega
    have hw_lt : step.w < p + 2 * n := detMinStep_w_le_2n L n hDegRank st p hp_sp.1 hpk
    have hroom := schP_transfer_room A n i b' b hA hi1 hiu hb'.1 hlt hb.2.1
    have hp_le_Pb : p ≤ schP A n i b := hp_sp.2.1
    have hX_le : schP A n (i + 1) b' + step.w ≤ schP A n i b' := by omega
    have hq := quantile_doubling step (2 ^ (b' * schDelta A)) (schP A n (i + 1) b')
    have hmono := Fcount_mono_X st (2 ^ (b' * schDelta A)) (schP A n (i + 1) b' + step.w) (schP A n i b') hX_le
    have hpar_lt := hb.2.2.2 b' hb'.1 hlt
    have hD_dbl : schD n (i + 1) = 2 * schD n i := by
      unfold schD
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm (2 ^ (i - 1)) 2, Nat.mul_assoc]
    have hchild_ge : b' * schD n (i + 1) ≤ Fcount step.next (2 ^ (b' * schDelta A)) (schP A n (i + 1) b') :=
      hb'.2.2.1
    rw [hD_dbl] at hchild_ge
    have hmul_eq : b' * (2 * schD n i) = 2 * (b' * schD n i) := by ac_rfl
    omega

/-- Deterministic walk along a child-index list `idxs` starting from `(start, st)` under
    sufficient remaining slot weight budget. Returns `(endState, inputs, bins, chain)`. -/
structure WalkRes (st : StageState L) (len : Nat) where
  endSt : StageState L
  inputs : List Nat
  bins : List Nat
  chain : MinSplitChain L st inputs
  hend_eq : chain.endState = endSt
  hin_len : inputs.length = len
  hbin_len : bins.length = len
  hbins_rng : ∀ b ∈ bins, 1 ≤ b ∧ b ≤ A
  hbins_mono : ∀ idx (h1 : idx + 1 < bins.length), bins[idx]'(by omega) ≤ bins[idx + 1]'h1
  hstep_bounds : ∀ idx (hidx : idx < len),
    let p := inputs[idx]'(by rw [hin_len]; exact hidx)
    let w := chain.wList[idx]'(by rw [chain.wList_length, hin_len]; exact hidx)
    let b := bins[idx]'(by rw [hbin_len]; exact hidx)
    1 ≤ p ∧ p ≤ schP A n 1 1 ∧ p ≤ w ∧ w < p + 2 * n ∧
    w < p + 2 ^ (b * schDelta A) ∧
    (b = 1 ∨ p + 2 ^ ((b - 1) * schDelta A) ≤ w)

/-- Helper building `WalkRes` together with its head-bin invariant so `runWalk` needs
    no self-unfolding during recursion. -/
noncomputable def runWalkPair :
    ∀ (start len : Nat) (st : StageState L) (idxs : List Nat),
      1 ≤ start → start + len ≤ schU A + 1 →
      idxs ∈ idxSpace (schD n) start len →
      len * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k →
      { res : WalkRes L A n st len //
        ∀ hpos : 0 < len, res.bins[0]'(by rw [res.hbin_len]; exact hpos) =
          chooseBin L A n hDegRank hA h2n st start }
  | _, 0, st, _, _, _, _, _ =>
      ⟨⟨st, [], [], .nil st, rfl, rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by omega⟩, fun h => by omega⟩
  | start, len + 1, _, [], _, _, hidxs, _ =>
      absurd ((idxSpace_spec (schD n) start (len + 1) []).mp hidxs).1 (by simp)
  | start, len + 1, st, x :: xs, hst1, hstu, hidxs, hbud => by
      have ⟨hlen, hidx_lt⟩ := (idxSpace_spec (schD n) start (len + 1) (x :: xs)).mp hidxs
      have hx_lt : x < schD n start := hidx_lt 0 (Nat.zero_lt_succ _)
      have hxs_mem : xs ∈ idxSpace (schD n) (start + 1) len := by
        rw [idxSpace_spec]
        refine ⟨by simp at hlen; omega, fun t ht => ?_⟩
        have := hidx_lt (t + 1) (by simp; omega)
        have hadd : start + (t + 1) = start + 1 + t := by omega
        simpa [hadd] using this
      have hk_st : schP A n 1 1 < st.k := by omega
      let b := chooseBin L A n hDegRank hA h2n st start
      have hb := chooseBin_spec L A n hDegRank hA h2n st start hst1 (by omega) hk_st
      let gs := chooseInputs L A n hDegRank hA h2n st start
      have hgs := chooseInputs_spec L A n hDegRank hA h2n st start hst1 (by omega) hk_st
      let p := gs[x]'(by rw [hgs.1]; exact hx_lt)
      have hp_mem : p ∈ gs := List.getElem_mem _
      have hp_sp := hgs.2.2 p hp_mem
      have hp_P11 : p ≤ schP A n 1 1 := Nat.le_trans hp_sp.2.1 (schP_le_P11 A n start b hst1 hb.1)
      have hpk : p < st.k := Nat.lt_of_le_of_lt hp_P11 hk_st
      let step := detMinStep L n hDegRank st p hp_sp.1 hpk
      have hw_2n : step.w < p + 2 * n := detMinStep_w_le_2n L n hDegRank st p hp_sp.1 hpk
      have hk_next : step.next.k = st.k - step.w := by
        rw [MinSplitStep.next, childOfSplit_k, step.hUlen]
      have hbud_next : len * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ step.next.k := by
        rw [Nat.succ_mul] at hbud
        omega
      let resPair := runWalkPair (start + 1) len step.next xs (by omega) (by omega) hxs_mem hbud_next
      let res := resPair.1
      have hbin_head := resPair.2
      -- Check `step.w < p + 2 ^ (b * schDelta A)` and `(b = 1 ∨ p + 2 ^ ((b-1)*schDelta A) <= step.w)`
      have hw_upper : step.w < p + 2 ^ (b * schDelta A) := by
        obtain ⟨w0, hw0_ge, hw0_lt, hw0_adm⟩ := hp_sp.2.2.1
        by_cases hle : step.w ≤ w0
        · dsimp only [b]; omega
        · exfalso; exact step.hmin w0 hw0_ge (by omega) hw0_adm
      have hw_lower : b = 1 ∨ p + 2 ^ ((b - 1) * schDelta A) ≤ step.w := by
        rcases hp_sp.2.2.2 with h1 | hno
        · left; exact h1
        · right
          by_cases hlt : step.w < p + 2 ^ ((b - 1) * schDelta A)
          · exfalso
            exact hno ⟨step.w, step.hw_ge, hlt,
              by have := step.hp1; have := step.hw_ge; omega, step.hw_lt_k,
              step.P, step.U, step.hPlen, step.hUlen, step.hct, step.hnz⟩
          · omega
      refine ⟨⟨res.endSt, p :: res.inputs, b :: res.bins, .cons step res.chain,
        res.hend_eq, by simp [res.hin_len], by simp [res.hbin_len],
        fun b0 hb0 => by
          rcases List.mem_cons.mp hb0 with rfl | hb0'
          · exact ⟨hb.1, hb.2.1⟩
          · exact res.hbins_rng b0 hb0',
        fun idx h1 => ?_,
        fun idx hidx => ?_⟩, fun _ => rfl⟩
      · cases idx with
        | zero =>
          have hpos : 0 < len := by simp [res.hbin_len] at h1; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [hbin_head hpos]
          have hk_next' : schP A n 1 1 < step.next.k := by omega
          exact chooseBin_mono_step L A n hDegRank hA h2n st start hst1 (by omega) hk_st p hp_mem hk_next'
        | succ idx' =>
          simp only [List.getElem_cons_succ]
          exact res.hbins_mono idx' (by simp at h1; omega)
      · cases idx with
        | zero =>
          simp only [List.getElem_cons_zero, MinSplitChain.wList]
          exact ⟨hp_sp.1, hp_P11, step.hw_ge, hw_2n, hw_upper, hw_lower⟩
        | succ idx' =>
          simp only [List.getElem_cons_succ, MinSplitChain.wList]
          exact res.hstep_bounds idx' (by omega)

/-- Build the deterministic `WalkRes` along any valid index tuple `idxs ∈ idxSpace (schD n) start len`,
    assuming budget `len * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 <= st.k`. -/
noncomputable def runWalk (start len : Nat) (st : StageState L) (idxs : List Nat)
    (hst1 : 1 ≤ start) (hstu : start + len ≤ schU A + 1)
    (hidxs : idxs ∈ idxSpace (schD n) start len)
    (hbud : len * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k) :
    WalkRes L A n st len :=
  (runWalkPair L A n hDegRank hA h2n start len st idxs hst1 hstu hidxs hbud).1

/-- Distinct valid index tuples `idxs1 ≠ idxs2` from the same starting `(start, st)`
    produce DISTINCT input tuples `inputs` (because `chooseInputs` is `Nodup` at every node!). -/
theorem runWalk_inputs_inj :
    ∀ (start len : Nat) (st : StageState L) (v1 v2 : List Nat)
      (hst1 : 1 ≤ start) (hstu : start + len ≤ schU A + 1)
      (hv1 : v1 ∈ idxSpace (schD n) start len) (hv2 : v2 ∈ idxSpace (schD n) start len)
      (hbud : len * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k),
      (runWalk L A n hDegRank hA h2n start len st v1 hst1 hstu hv1 hbud).inputs =
      (runWalk L A n hDegRank hA h2n start len st v2 hst1 hstu hv2 hbud).inputs →
      v1 = v2 := by
  intro start len
  induction len generalizing start with
  | zero =>
    intro st v1 v2 _ _ hv1 hv2 _ _
    have h1 := ((idxSpace_spec _ _ _ _).mp hv1).1
    have h2 := ((idxSpace_spec _ _ _ _).mp hv2).1
    rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | succ len ih =>
    intro st v1 v2 hst1 hstu hv1 hv2 hbud heq
    have hlen1 := ((idxSpace_spec _ _ _ _).mp hv1).1
    have hlen2 := ((idxSpace_spec _ _ _ _).mp hv2).1
    cases v1 with
    | nil => simp at hlen1
    | cons x1 xs1 =>
      cases v2 with
      | nil => simp at hlen2
      | cons x2 xs2 =>
        have hgs := chooseInputs_spec L A n hDegRank hA h2n st start hst1 (by omega) (by omega)
        have hx1 : x1 < schD n start := ((idxSpace_spec _ _ _ _).mp hv1).2 0 (Nat.zero_lt_succ _)
        have hx2 : x2 < schD n start := ((idxSpace_spec _ _ _ _).mp hv2).2 0 (Nat.zero_lt_succ _)
        simp only [runWalk, runWalkPair] at heq
        have hcons := List.cons.inj heq
        have hx_eq : x1 = x2 :=
          list_nodup_getElem_inj _ hgs.2.1 x1 x2 (by rw [hgs.1]; exact hx1) (by rw [hgs.1]; exact hx2) hcons.1
        subst hx_eq
        congr 1
        exact ih (start + 1) _ xs1 xs2 (by omega) (by omega) _ _ _ hcons.2

/-- Splitting `runWalk` over `v1 ++ v2`: the second half starts at `(runWalk ... v1).endSt`
    and its `bins` / `inputs` equal the corresponding slices of `runWalk ... (v1 ++ v2)`! -/
theorem runWalk_append :
    ∀ (start l1 l2 : Nat) (st : StageState L) (v1 v2 : List Nat)
      (hst1 : 1 ≤ start) (hstu : start + (l1 + l2) ≤ schU A + 1)
      (hv1 : v1 ∈ idxSpace (schD n) start l1)
      (hv2 : v2 ∈ idxSpace (schD n) (start + l1) l2)
      (hv12 : v1 ++ v2 ∈ idxSpace (schD n) start (l1 + l2))
      (hbud : (l1 + l2) * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k),
      ∃ (hbud1 : l1 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k)
        (hbud2 : l2 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤
          (runWalk L A n hDegRank hA h2n start l1 st v1 hst1 (by omega) hv1 hbud1).endSt.k),
        let r12 := runWalk L A n hDegRank hA h2n start (l1 + l2) st (v1 ++ v2) hst1 hstu hv12 hbud
        let r1 := runWalk L A n hDegRank hA h2n start l1 st v1 hst1 (by omega) hv1 hbud1
        let r2 := runWalk L A n hDegRank hA h2n (start + l1) l2 r1.endSt v2 (by omega) (by omega) hv2 hbud2
        r12.bins = r1.bins ++ r2.bins ∧ r12.inputs = r1.inputs ++ r2.inputs := by
  intro start l1
  induction l1 generalizing start with
  | zero =>
    intro l2 st v1 v2 hst1 hstu hv1 hv2 hv12 hbud
    have hv1_nil : v1 = [] := List.eq_nil_of_length_eq_zero ((idxSpace_spec _ _ _ _).mp hv1).1
    subst hv1_nil
    refine ⟨by omega, by simpa [runWalk, runWalkPair] using hbud, ?_, ?_⟩
    · have hgen : ∀ (k : Nat) (hk : k = l2) (s' : Nat) (hs' : s' = start)
          (st' : StageState L) (hst' : st' = st)
          (hs1 : 1 ≤ s') (hu1 : start + k ≤ schU A + 1) (hu2 : s' + l2 ≤ schU A + 1)
          (hm1 : [] ++ v2 ∈ idxSpace (schD n) start k) (hm2 : v2 ∈ idxSpace (schD n) s' l2)
          (hb1 : k * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k)
          (hb2 : l2 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st'.k),
          (runWalk L A n hDegRank hA h2n start k st ([] ++ v2) hst1 hu1 hm1 hb1).bins =
          (runWalk L A n hDegRank hA h2n s' l2 st' v2 hs1 hu2 hm2 hb2).bins := by
        intro k hk s' hs' st' hst'; subst hk; subst hs'; subst hst'; intros; rfl
      have h0_end : (runWalk L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 (by omega)).endSt = st := by
        simp only [runWalk, runWalkPair]
      have h0_bins : (runWalk L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 (by omega)).bins = [] := by
        simp only [runWalk, runWalkPair]
      rw [h0_bins]
      exact hgen (0 + l2) (Nat.zero_add l2) (start + 0) (Nat.add_zero start) _ h0_end
        (by omega) hstu (by omega) hv12 hv2 hbud _
    · have hgen : ∀ (k : Nat) (hk : k = l2) (s' : Nat) (hs' : s' = start)
          (st' : StageState L) (hst' : st' = st)
          (hs1 : 1 ≤ s') (hu1 : start + k ≤ schU A + 1) (hu2 : s' + l2 ≤ schU A + 1)
          (hm1 : [] ++ v2 ∈ idxSpace (schD n) start k) (hm2 : v2 ∈ idxSpace (schD n) s' l2)
          (hb1 : k * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k)
          (hb2 : l2 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st'.k),
          (runWalk L A n hDegRank hA h2n start k st ([] ++ v2) hst1 hu1 hm1 hb1).inputs =
          (runWalk L A n hDegRank hA h2n s' l2 st' v2 hs1 hu2 hm2 hb2).inputs := by
        intro k hk s' hs' st' hst'; subst hk; subst hs'; subst hst'; intros; rfl
      have h0_end : (runWalk L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 (by omega)).endSt = st := by
        simp only [runWalk, runWalkPair]
      have h0_in : (runWalk L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 (by omega)).inputs = [] := by
        simp only [runWalk, runWalkPair]
      rw [h0_in]
      exact hgen (0 + l2) (Nat.zero_add l2) (start + 0) (Nat.add_zero start) _ h0_end
        (by omega) hstu (by omega) hv12 hv2 hbud _
  | succ l1 ih =>
    intro l2 st v1 v2 hst1 hstu hv1 hv2 hv12 hbud
    have hv1_len := ((idxSpace_spec _ _ _ _).mp hv1).1
    cases v1 with
    | nil => simp at hv1_len
    | cons x xs =>
      have hbud1 : (l1 + 1) * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k := by
        have : l1 + 1 ≤ l1 + 1 + l2 := by omega
        have := Nat.mul_le_mul_right (schP A n 1 1 + 2 * n) this
        omega
      have hstep_eq : l1 + 1 + l2 = (l1 + l2) + 1 := by omega
      -- Step 1 is identical for `x :: xs` and `x :: (xs ++ v2)`!
      let b := chooseBin L A n hDegRank hA h2n st start
      have hgs := chooseInputs_spec L A n hDegRank hA h2n st start hst1 (by omega) (by omega)
      have hx_lt : x < schD n start := ((idxSpace_spec _ _ _ _).mp hv1).2 0 (Nat.zero_lt_succ _)
      let p := (chooseInputs L A n hDegRank hA h2n st start)[x]'(by rw [hgs.1]; exact hx_lt)
      have hp_mem : p ∈ chooseInputs L A n hDegRank hA h2n st start := List.getElem_mem _
      have hp_sp := hgs.2.2 p hp_mem
      have hpk : p < st.k := Nat.lt_of_le_of_lt (Nat.le_trans hp_sp.2.1
        (schP_le_P11 A n start b hst1 (chooseBin_spec L A n hDegRank hA h2n st start hst1 (by omega) (by omega)).1)) (by omega)
      let step := detMinStep L n hDegRank st p hp_sp.1 hpk
      have hw_2n : step.w < p + 2 * n := detMinStep_w_le_2n L n hDegRank st p hp_sp.1 hpk
      have hk_next : step.next.k = st.k - step.w := by
        rw [MinSplitStep.next, childOfSplit_k, step.hUlen]
      have hp_P11 : p ≤ schP A n 1 1 := Nat.le_trans hp_sp.2.1
        (schP_le_P11 A n start b hst1 (chooseBin_spec L A n hDegRank hA h2n st start hst1 (by omega) (by omega)).1)
      have hbud_tail : (l1 + l2) * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ step.next.k := by
        rw [hstep_eq, Nat.succ_mul] at hbud; omega
      have hxs_mem : xs ∈ idxSpace (schD n) (start + 1) l1 := by
        rw [idxSpace_spec]
        refine ⟨by simp at hv1_len; omega, fun t ht => ?_⟩
        have := ((idxSpace_spec _ _ _ _).mp hv1).2 (t + 1) (by simp; omega)
        have hadd : start + (t + 1) = start + 1 + t := by omega
        simpa [hadd] using this
      have hv2' : v2 ∈ idxSpace (schD n) (start + 1 + l1) l2 := by
        have hadd : start + 1 + l1 = start + (l1 + 1) := by omega
        simpa [hadd] using hv2
      have hxs_v2 : xs ++ v2 ∈ idxSpace (schD n) (start + 1) (l1 + l2) := by
        rw [idxSpace_spec]
        refine ⟨by simp [((idxSpace_spec _ _ _ _).mp hxs_mem).1, ((idxSpace_spec _ _ _ _).mp hv2).1], fun t ht => ?_⟩
        have := ((idxSpace_spec _ _ _ _).mp hv12).2 (t + 1) (by simp at ht ⊢; omega)
        have hadd : start + (t + 1) = start + 1 + t := by omega
        simpa [hadd] using this
      obtain ⟨hbud1_t, hbud2_t, hbins_t, hinputs_t⟩ :=
        ih (start + 1) l2 step.next xs v2 (by omega) (by omega) hxs_mem hv2' hxs_v2 hbud_tail
      have hr1_step :
          (runWalk L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).endSt =
          (runWalk L A n hDegRank hA h2n (start + 1) l1 step.next xs (by omega) (by omega) hxs_mem hbud1_t).endSt ∧
          (runWalk L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).bins =
          b :: (runWalk L A n hDegRank hA h2n (start + 1) l1 step.next xs (by omega) (by omega) hxs_mem hbud1_t).bins ∧
          (runWalk L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).inputs =
          p :: (runWalk L A n hDegRank hA h2n (start + 1) l1 step.next xs (by omega) (by omega) hxs_mem hbud1_t).inputs := by
        simp only [runWalk, runWalkPair]; exact ⟨rfl, rfl, rfl⟩
      have hbud2 : l2 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤
          (runWalk L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).endSt.k := by
        rw [hr1_step.1]; exact hbud2_t
      have hr2_eq :
          ∀ (s1 s2 : Nat) (hs : s1 = s2) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
            (hu1 : s1 + l2 ≤ schU A + 1) (hu2 : s2 + l2 ≤ schU A + 1)
            (hm1 : v2 ∈ idxSpace (schD n) s1 l2) (hm2 : v2 ∈ idxSpace (schD n) s2 l2)
            (st1 st2 : StageState L) (hst_eq : st1 = st2)
            (hb1 : l2 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st1.k)
            (hb2 : l2 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st2.k),
            (runWalk L A n hDegRank hA h2n s1 l2 st1 v2 hs1 hu1 hm1 hb1).bins =
            (runWalk L A n hDegRank hA h2n s2 l2 st2 v2 hs2 hu2 hm2 hb2).bins ∧
            (runWalk L A n hDegRank hA h2n s1 l2 st1 v2 hs1 hu1 hm1 hb1).inputs =
            (runWalk L A n hDegRank hA h2n s2 l2 st2 v2 hs2 hu2 hm2 hb2).inputs := by
        intro s1 s2 hs; subst hs; intro _ _ _ _ _ _ st1 st2 hst_eq; subst hst_eq; intros; exact ⟨rfl, rfl⟩
      have hr2_pair := hr2_eq (start + 1 + l1) (start + (l1 + 1)) (by omega) (by omega) (by omega)
        (by omega) (by omega) hv2' hv2 _ _ hr1_step.1.symm hbud2_t hbud2
      refine ⟨hbud1, hbud2, ?_, ?_⟩
      · have hr12_eq : ∀ (k : Nat) (hk : k = (l1 + l2) + 1) (hu : start + k ≤ schU A + 1)
            (hv : (x :: xs) ++ v2 ∈ idxSpace (schD n) start k)
            (hb : k * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k),
            (runWalk L A n hDegRank hA h2n start k st ((x :: xs) ++ v2) hst1 hu hv hb).bins =
            b :: (runWalk L A n hDegRank hA h2n (start + 1) (l1 + l2) step.next (xs ++ v2)
              (by omega) (by omega) hxs_v2 hbud_tail).bins := by
          intro k hk; subst hk; intro hu hv hb
          simp only [List.cons_append, runWalk, runWalkPair]
          rfl
        rw [hr12_eq (l1 + 1 + l2) hstep_eq hstu hv12 hbud, hbins_t, hr2_pair.1, hr1_step.2.1]
        rfl
      · have hr12_eq : ∀ (k : Nat) (hk : k = (l1 + l2) + 1) (hu : start + k ≤ schU A + 1)
            (hv : (x :: xs) ++ v2 ∈ idxSpace (schD n) start k)
            (hb : k * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k),
            (runWalk L A n hDegRank hA h2n start k st ((x :: xs) ++ v2) hst1 hu hv hb).inputs =
            p :: (runWalk L A n hDegRank hA h2n (start + 1) (l1 + l2) step.next (xs ++ v2)
              (by omega) (by omega) hxs_v2 hbud_tail).inputs := by
          intro k hk; subst hk; intro hu hv hb
          simp only [List.cons_append, runWalk, runWalkPair]
          rfl
        rw [hr12_eq (l1 + 1 + l2) hstep_eq hstu hv12 hbud, hinputs_t, hr2_pair.2, hr1_step.2.2]
        rfl

/-- Profile gap sum: `∑_{idx=1}^{L-1} (prof[L-1] * Delta - prof[idx] * Delta)`. -/
def profGapSum (Delta : Nat) (prof : List Nat) : Nat :=
  let X := prof.getD (prof.length - 1) 1 * Delta
  ((List.range (prof.length - 1)).map fun t => X - prof.getD (t + 1) 1 * Delta).sum

/-- Backward rounded-loss window decoding for a fixed starting state `st`, window length `L >= 1`,
    and fixed nondecreasing bin profile `prof` (`prof.length = L`, `1 <= b <= A`):
    proves the exact pure-Nat continuation bound
      `(#mids with profile prof) <= n^L * L * H * (L + 1)^L * 2^(L*(L-1)/2 + (L-1)*Delta + profGapSum Delta prof)`! -/
theorem decode_window_profile (hdn : d ≤ n) (_hn : 1 ≤ n)
    (j len : Nat) (hj1 : 1 ≤ j) (hlen1 : 1 ≤ len) (hju : j + len ≤ schU A + 1)
    (st : StageState L)
    (hbud : len * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st.k)
    (prof : List Nat) (hprof_len : prof.length = len)
    (hprof_rng : ∀ b ∈ prof, 1 ≤ b ∧ b ≤ A)
    (hprof_mono : ∀ idx (h1 : idx + 1 < prof.length), prof[idx]'(by omega) ≤ prof[idx + 1]'h1) :
    let mids := (idxSpace (schD n) j len).filter fun mid =>
      if hmid : mid ∈ idxSpace (schD n) j len then
        decide ((runWalk L A n hDegRank hA h2n j len st mid hj1 hju hmid hbud).bins = prof)
      else false
    mids.length ≤
      n ^ len * len * schH A n * (len + 1) ^ len *
      2 ^ (len * (len - 1) / 2 + (len - 1) * schDelta A + profGapSum (schDelta A) prof) := by
  intro mids
  let Tb (b : Fin d) : List Nat := Classical.choose (hDegRank b)
  have hTb_len : ∀ b, (Tb b).length ≤ n := fun b => (Classical.choose_spec (hDegRank b)).1
  have hTb_cov : ∀ b deg, L.ActiveDeg b deg → deg ∈ Tb b := fun b => (Classical.choose_spec (hDegRank b)).2
  let Delta := schDelta A
  let bLast := prof.getD (len - 1) 1
  have hbLast_rng : 1 ≤ bLast ∧ bLast ≤ A := by
    have hlt : len - 1 < prof.length := by omega
    have hget : bLast = prof[len - 1]'hlt := list_getD_eq_getElem prof (len - 1) 1 hlt
    rw [hget]; exact hprof_rng _ (List.getElem_mem hlt)
  have hprof_le_last : ∀ idx < len, prof.getD idx 1 ≤ bLast := by
    intro idx hidx
    have hlt1 : idx < prof.length := by omega
    have hlt2 : len - 1 < prof.length := by omega
    have hg1 : prof.getD idx 1 = prof[idx]'hlt1 := list_getD_eq_getElem prof idx 1 hlt1
    have hg2 : bLast = prof[len - 1]'hlt2 := list_getD_eq_getElem prof (len - 1) 1 hlt2
    rw [hg1, hg2]
    have hmono_le : ∀ a b (ha : a ≤ b) (hb : b < prof.length), prof[a]'(by omega) ≤ prof[b]'hb := by
      intro a b ha hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact Nat.le_refl _
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; exact Nat.le_refl _
        · exact Nat.le_trans (ih (by omega) (by omega)) (hprof_mono b hb)
    exact hmono_le idx (len - 1) (by omega) hlt2
  let X := bLast * Delta
  let W := 2 ^ X
  have hW_pos : 0 < W := Nat.pow_pos (by decide)
  have hW_le_A3 : W ≤ 2 ^ (A ^ 3) := by
    have h1 : X ≤ A ^ 3 := by
      dsimp only [X, Delta, schDelta]
      have hA3 : A * (A * A) = A ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      rw [← hA3]
      exact Nat.mul_le_mul_right (A * A) hbLast_rng.2
    exact Nat.pow_le_pow_right (by decide) h1
  -- Tag each `mid ∈ mids` by `(b_end, q)` where `q = (st.k - endSt.k) / W`
  let walkOf (mid : List Nat) (hmid : mid ∈ idxSpace (schD n) j len) :=
    runWalk L A n hDegRank hA h2n j len st mid hj1 hju hmid hbud
  have hend_ge2 : ∀ mid (hmid : mid ∈ idxSpace (schD n) j len), 2 ≤ (walkOf mid hmid).endSt.k := by
    intro mid hmid
    have hsum := (walkOf mid hmid).chain.sum_wList
    rw [(walkOf mid hmid).hend_eq] at hsum
    have hw_sum : (walkOf mid hmid).chain.wList.sum ≤ len * (schP A n 1 1 + 2 * n) := by
      have hgen : ∀ (l : List Nat) (B : Nat), (∀ i (hi : i < l.length), l[i]'hi ≤ B) → l.sum ≤ l.length * B := by
        intro l B hB
        induction l with
        | nil => simp
        | cons a as ih =>
          have h0 : a ≤ B := hB 0 (Nat.zero_lt_succ _)
          have hrest := ih (fun i hi => hB (i + 1) (Nat.succ_lt_succ hi))
          simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      have hlen_w : (walkOf mid hmid).chain.wList.length = len := by
        rw [(walkOf mid hmid).chain.wList_length, (walkOf mid hmid).hin_len]
      calc (walkOf mid hmid).chain.wList.sum
          ≤ (walkOf mid hmid).chain.wList.length * (schP A n 1 1 + 2 * n) :=
            hgen _ _ (fun idx hidx => by
              have hsp := (walkOf mid hmid).hstep_bounds idx (by omega)
              omega)
        _ = len * (schP A n 1 1 + 2 * n) := by rw [hlen_w]
    omega
  -- Number of possible quotients `q`: `(st.k - endSt.k) <= len * (P11 + 2n)`, so `(q + 1) * W <= len * H`!
  let numQ := len * schH A n / W
  have hnumQ_mul : numQ * W ≤ len * schH A n := by
    have := Nat.div_mul_le_self (len * schH A n) W
    exact this
  have hq_lt : ∀ mid (hmid : mid ∈ idxSpace (schD n) j len),
      (st.k - (walkOf mid hmid).endSt.k) / W < numQ := by
    intro mid hmid
    have hsum := (walkOf mid hmid).chain.sum_wList
    rw [(walkOf mid hmid).hend_eq] at hsum
    have hw_sum : (walkOf mid hmid).chain.wList.sum ≤ len * (schP A n 1 1 + 2 * n) := by
      have hgen : ∀ (l : List Nat) (B : Nat), (∀ i (hi : i < l.length), l[i]'hi ≤ B) → l.sum ≤ l.length * B := by
        intro l B hB
        induction l with
        | nil => simp
        | cons a as ih =>
          have h0 : a ≤ B := hB 0 (Nat.zero_lt_succ _)
          have hrest := ih (fun i hi => hB (i + 1) (Nat.succ_lt_succ hi))
          simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      have hlen_w : (walkOf mid hmid).chain.wList.length = len := by
        rw [(walkOf mid hmid).chain.wList_length, (walkOf mid hmid).hin_len]
      calc (walkOf mid hmid).chain.wList.sum
          ≤ (walkOf mid hmid).chain.wList.length * (schP A n 1 1 + 2 * n) :=
            hgen _ _ (fun idx hidx => by
              have hsp := (walkOf mid hmid).hstep_bounds idx (by omega)
              omega)
        _ = len * (schP A n 1 1 + 2 * n) := by rw [hlen_w]
    have hdiff_le : st.k - (walkOf mid hmid).endSt.k ≤ len * (schP A n 1 1 + 2 * n) := by omega
    have hmul : ((st.k - (walkOf mid hmid).endSt.k) / W + 1) * W ≤ len * schH A n := by
      have h1 : (st.k - (walkOf mid hmid).endSt.k) / W * W ≤ st.k - (walkOf mid hmid).endSt.k :=
        Nat.div_mul_le_self _ _
      have hW_len : W ≤ len * 2 ^ (A ^ 3) := by
        calc W ≤ 2 ^ (A ^ 3) := hW_le_A3
          _ = 1 * 2 ^ (A ^ 3) := (Nat.one_mul _).symm
          _ ≤ len * 2 ^ (A ^ 3) := Nat.mul_le_mul_right _ hlen1
      unfold schH
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    have hle := (Nat.le_div_iff_mul_le hW_pos).mpr hmul
    omega
  -- Partition `mids` by tag `(b_end, q) ∈ (List.finRange d) × (List.range numQ)`
  let b0 : Fin d := st.b0
  let tagOf (mid : List Nat) : Fin d × Nat :=
    if hmid : mid ∈ idxSpace (schD n) j len then
      (lastLetter (walkOf mid hmid).endSt (hend_ge2 mid hmid),
       (st.k - (walkOf mid hmid).endSt.k) / W)
    else (b0, 0)
  let tagUniv : List (Fin d × Nat) :=
    (List.finRange d).flatMap fun b => (List.range numQ).map fun q => (b, q)
  have htagUniv_len : tagUniv.length = d * numQ := by
    have hlen : ∀ (xs : List (Fin d)), (xs.flatMap (fun b => (List.range numQ).map (fun q => (b, q)))).length =
        xs.length * numQ := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih, List.length_cons, Nat.succ_mul]
        omega
    rw [hlen, List.length_finRange]
  have htag_cov : ∀ mid ∈ mids, tagOf mid ∈ tagUniv := by
    intro mid hmid
    have hmid_sp : mid ∈ idxSpace (schD n) j len := (List.mem_filter.mp hmid).1
    simp only [tagOf, hmid_sp, ↓reduceDIte]
    exact List.mem_flatMap.mpr ⟨_, List.mem_finRange _, List.mem_map.mpr ⟨_, List.mem_range.mpr (hq_lt mid hmid_sp), rfl⟩⟩
  -- For each tag `(b_end, q)`, bound fiber size via `backward_list_bound` + `window_count`!
  let Bfn (idx : Nat) : Nat :=
    if idx = 0 then 1 else 2 ^ ((prof.getD idx 1 - 1) * Delta)
  let Cfn (idx : Nat) : Nat :=
    if idx = 0 then (len + 1) * W else 2 ^ (len - idx) * (n * ((len + 1) * W))
  have hfiber_bound : ∀ t ∈ tagUniv,
      (mids.filter (fun mid => decide (tagOf mid = t))).length * prodFn Bfn len ≤ prodFn Cfn len := by
    intro ⟨b_end, q⟩ _
    let F := mids.filter (fun mid => decide (tagOf mid = (b_end, q)))
    have hF_nd : F.Nodup := nodup_filter _ (nodup_filter _ (idxSpace_nodup (schD n) j len))
    -- Map `F` injectively to input tuples `S := F.map (fun mid => inputs mid)`
    let getIn (mid : List Nat) : List Nat :=
      if hmid : mid ∈ idxSpace (schD n) j len then (walkOf mid hmid).inputs else []
    let S := F.map getIn
    have hS_nd : S.Nodup := by
      apply nodup_map_on _ hF_nd
      intro m1 hm1 m2 hm2 heq
      have h1 : m1 ∈ idxSpace (schD n) j len := (List.mem_filter.mp (List.mem_filter.mp hm1).1).1
      have h2 : m2 ∈ idxSpace (schD n) j len := (List.mem_filter.mp (List.mem_filter.mp hm2).1).1
      simp only [getIn, h1, h2, ↓reduceDIte] at heq
      exact runWalk_inputs_inj L A n hDegRank hA h2n j len st m1 m2 hj1 hju h1 h2 hbud heq
    have hS_len : ∀ v ∈ S, v.length = len := by
      intro v hv
      obtain ⟨m, hmF, rfl⟩ := List.mem_map.mp hv
      have hm_sp : m ∈ idxSpace (schD n) j len := (List.mem_filter.mp (List.mem_filter.mp hmF).1).1
      simp only [getIn, hm_sp, ↓reduceDIte]
      exact (walkOf m hm_sp).hin_len
    have hF_eq_S : F.length = S.length := by simp [S]
    rw [hF_eq_S]
    apply backward_list_bound len Bfn Cfn S hS_nd hS_len
    intro idx hidx tail
    let ps := dedupList ((S.filter (fun v => decide (v.drop (idx + 1) = tail))).map (fun v => v.getD idx 0))
    have hex_wit : ∀ p ∈ ps, ∃ m ∈ F, ∃ hm : m ∈ idxSpace (schD n) j len,
        (walkOf m hm).inputs.drop (idx + 1) = tail ∧ (walkOf m hm).inputs.getD idx 0 = p := by
      intro p hp
      obtain ⟨v, hvF, hgp⟩ := List.mem_map.mp ((mem_dedupList _ p).mp hp)
      have ⟨hvS, hdrop⟩ := List.mem_filter.mp hvF
      obtain ⟨m, hmF, rfl⟩ := List.mem_map.mp hvS
      have hm_sp : m ∈ idxSpace (schD n) j len := (List.mem_filter.mp (List.mem_filter.mp hmF).1).1
      simp only [getIn, hm_sp, ↓reduceDIte] at hdrop hgp
      exact ⟨m, hmF, hm_sp, of_decide_eq_true hdrop, hgp⟩
    by_cases hidx0 : idx = 0
    · -- Coordinate 0 (`p_j`): determined up to `< (len + 1) * W` by `q * W` and suffix `tail`!
      subst hidx0
      simp only [Bfn, Cfn, ↓reduceIte, Nat.mul_one]
      -- `p + tail.sum + sum_t = q * W + rho`, `0 <= rho < W`, `0 <= sum_t <= len * (W - 1)`
      -- So `q * W <= p + tail.sum + len * W` and `p + tail.sum + len * W < q * W + (len + 1) * W`!
      apply nodup_interval_le ps (tail.sum + len * W) (q * W) ((len + 1) * W) (nodup_dedupList _)
      intro p hp
      obtain ⟨m, hmF, hm_sp, hdrop, hgetp⟩ := hex_wit p hp
      have hm_mids := (List.mem_filter.mp hmF).1
      have htag_m := of_decide_eq_true (List.mem_filter.mp hmF).2
      simp only [tagOf, hm_sp, ↓reduceDIte] at htag_m
      have hq_m : (st.k - (walkOf m hm_sp).endSt.k) / W = q := (Prod.mk.inj htag_m).2
      have hprof_m : (walkOf m hm_sp).bins = prof := by
        have h1 := (List.mem_filter.mp hm_mids).2
        simp only [hm_sp, ↓reduceDIte, decide_eq_true_eq] at h1
        exact h1
      let wk := walkOf m hm_sp
      have hsum_w := wk.chain.sum_wList
      rw [wk.hend_eq] at hsum_w
      have hdiff_eq : st.k - wk.endSt.k = wk.chain.wList.sum := by omega
      have hdiv_mod : st.k - wk.endSt.k = q * W + (st.k - wk.endSt.k) % W := by
        rw [← hq_m, Nat.mul_comm]; exact (Nat.div_add_mod _ W).symm
      have hmod_lt : (st.k - wk.endSt.k) % W < W := Nat.mod_lt _ hW_pos
      -- Bound `wk.inputs.sum <= wk.chain.wList.sum <= wk.inputs.sum + len * W`
      have hin_sum : wk.inputs.sum = p + tail.sum := by
        have hlen_in : wk.inputs.length = len := wk.hin_len
        change wk.inputs.getD 0 0 = p at hgetp
        change wk.inputs.drop 1 = tail at hdrop
        cases hin : wk.inputs with
        | nil => simp [hin] at hlen_in; omega
        | cons a as =>
          rw [hin] at hgetp hdrop
          have ha : a = p := hgetp
          have has : as = tail := hdrop
          simp [ha, has]
      have hw_ge_in : wk.inputs.sum ≤ wk.chain.wList.sum := by
        have hgen : ∀ (l1 l2 : List Nat), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 ≤ l2[i]'h2) →
            l1.sum ≤ l2.sum := by
          intro l1 l2 hl hle
          induction l1 generalizing l2 with
          | nil => cases l2 <;> simp at hl ⊢
          | cons a as ih =>
            cases l2 with
            | nil => simp at hl
            | cons b bs =>
              have h0 : a ≤ b := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              have ht := ih bs (by simp at hl; omega) (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
              simp; omega
        apply hgen _ _ (by rw [wk.chain.wList_length])
        intro i h1 h2
        have hsp := wk.hstep_bounds i (by rw [← wk.hin_len]; exact h1)
        exact hsp.2.2.1
      have hw_le_in : wk.chain.wList.sum ≤ wk.inputs.sum + len * W := by
        have hgen : ∀ (l1 l2 : List Nat), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l2[i]'h2 ≤ l1[i]'h1 + W) →
            l2.sum ≤ l1.sum + l1.length * W := by
          intro l1 l2 hl hle
          induction l1 generalizing l2 with
          | nil => cases l2 <;> simp at hl ⊢
          | cons a as ih =>
            cases l2 with
            | nil => simp at hl
            | cons b bs =>
              have h0 : b ≤ a + W := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              have ht := ih bs (by simp at hl; omega) (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
              simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
        have hle := hgen wk.inputs wk.chain.wList (by rw [wk.chain.wList_length]) (fun i h1 h2 => by
          have hi : i < len := by rw [← wk.hin_len]; exact h1
          have hsp := wk.hstep_bounds i hi
          have hbi_eq : wk.bins[i]'(by rw [wk.hbin_len]; exact hi) = prof.getD i 1 := by
            have hlt : i < prof.length := by omega
            rw [list_getD_eq_getElem prof i 1 hlt]
            exact list_getElem_congr_eq hprof_m i _ hlt
          have hbi_le : wk.bins[i]'(by rw [wk.hbin_len]; exact hi) ≤ bLast := by
            rw [hbi_eq]; exact hprof_le_last i hi
          have hpow_le : 2 ^ (wk.bins[i]'(by rw [wk.hbin_len]; exact hi) * schDelta A) ≤ W :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right Delta hbi_le)
          have hwu := hsp.2.2.2.2.1
          omega)
        rw [wk.hin_len] at hle; exact hle
      rw [hin_sum] at hw_ge_in hw_le_in
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · -- Coordinate `idx >= 1`: apply `RecordsLie.window_count` with `T := (Tb b_end).map (· + W)`!
      simp only [Bfn, Cfn, hidx0, ↓reduceIte]
      let Tshift := (Tb b_end).map (· + W)
      let Dfn (s : Nat) : Nat :=
        bitSumFrom 0 (tail ++ [st.k - q * W - 1]) s
      let deltaFn (p s : Nat) : Nat :=
        if hp : p ∈ ps then
          let h1 := hex_wit p hp
          let m := Classical.choose h1
          let h2 := Classical.choose_spec h1
          let hm_sp := Classical.choose h2.2
          bitSumFrom 0 ((walkOf m hm_sp).chain.wList.drop (idx + 1) ++ [(walkOf m hm_sp).endSt.k - 1]) s + W
        else 0
      have hwin : ∀ p ∈ ps, ∀ r < 2 ^ ((prof.getD idx 1 - 1) * Delta),
          ∃ s < 2 ^ (len - idx),
            p + 1 + r + deltaFn p s ∈ Tshift ∧
            Dfn s ≤ deltaFn p s ∧ r + deltaFn p s < Dfn s + (len + 1) * W := by
        intro p hp r hr
        let h1 := hex_wit p hp
        let m := Classical.choose h1
        have h2 := Classical.choose_spec h1
        have hmF : m ∈ F := h2.1
        let hm_sp := Classical.choose h2.2
        have hm_sp' : m ∈ idxSpace (schD n) j len := hm_sp
        have hm_spec := Classical.choose_spec h2.2
        have hdrop : (walkOf m hm_sp).inputs.drop (idx + 1) = tail := hm_spec.1
        have hgetp : (walkOf m hm_sp).inputs.getD idx 0 = p := hm_spec.2
        have hm_mids := (List.mem_filter.mp hmF).1
        have htag_m := of_decide_eq_true (List.mem_filter.mp hmF).2
        simp only [tagOf, hm_sp', ↓reduceDIte] at htag_m
        have hb_eq : lastLetter (walkOf m hm_sp).endSt (hend_ge2 m hm_sp) = b_end := (Prod.mk.inj htag_m).1
        have hq_m : (st.k - (walkOf m hm_sp).endSt.k) / W = q := (Prod.mk.inj htag_m).2
        have hprof_m : (walkOf m hm_sp).bins = prof := by
          have h1' := (List.mem_filter.mp hm_mids).2
          simp only [hm_sp', ↓reduceDIte, decide_eq_true_eq] at h1'
          exact h1'
        let wk := walkOf m hm_sp
        have hsp_idx := wk.hstep_bounds idx hidx
        have hp_eq : wk.inputs[idx]'(by rw [wk.hin_len]; exact hidx) = p :=
          (list_getD_eq_getElem wk.inputs idx 0 (by rw [wk.hin_len]; exact hidx)).symm.trans hgetp
        have hb_idx_eq : wk.bins[idx]'(by rw [wk.hbin_len]; exact hidx) = prof.getD idx 1 := by
          have hlt : idx < prof.length := by omega
          rw [list_getD_eq_getElem prof idx 1 hlt]
          exact list_getElem_congr_eq hprof_m idx _ hlt
        have hr_le_t : r ≤ wk.chain.wList[idx]'(by rw [wk.chain.wList_length, wk.hin_len]; exact hidx) -
            wk.inputs[idx]'(by rw [wk.hin_len]; exact hidx) := by
          rcases hsp_idx.2.2.2.2.2 with h1' | hge
          · rw [hb_idx_eq] at h1'
            rw [h1'] at hr; simp at hr; omega
          · rw [hb_idx_eq] at hge
            dsimp only [Delta] at hr
            omega
        have hend_k : 2 ≤ wk.chain.endState.k := by rw [wk.hend_eq]; exact hend_ge2 m hm_sp
        obtain ⟨s, hs_lt, hact⟩ := minSplitChain_jacobi wk.chain hend_k idx (by rw [wk.hin_len]; exact hidx) r hr_le_t
        rw [wk.hin_len] at hs_lt
        have hb_end_eq : lastLetter wk.chain.endState hend_k = b_end := by
          have hgen : ∀ (s1 s2 : StageState L) (heq : s1 = s2) (h1 : 2 ≤ s1.k) (h2 : 2 ≤ s2.k),
              lastLetter s1 h1 = lastLetter s2 h2 := by intro s1 s2 heq; subst heq; intros; rfl
          exact (hgen _ _ wk.hend_eq hend_k (hend_ge2 m hm_sp)).trans hb_eq
        rw [hb_end_eq, hp_eq, wk.hend_eq] at hact
        have hdelta_eq : deltaFn p s = bitSumFrom 0 (wk.chain.wList.drop (idx + 1) ++ [wk.endSt.k - 1]) s + W := by
          simp only [deltaFn, hp, ↓reduceDIte]; rfl
        -- Compare `ws1 := tail ++ [st.k - q * W - 1]` vs `ws2 := wk.chain.wList.drop (idx + 1) ++ [wk.endSt.k - 1]`!
        let ws1 := tail ++ [st.k - q * W - 1]
        let ws2 := wk.chain.wList.drop (idx + 1) ++ [wk.endSt.k - 1]
        have htail_len : tail.length = len - (idx + 1) := by
          rw [← hdrop, List.length_drop, wk.hin_len]
        have hws_len : ws1.length = ws2.length := by
          simp [ws1, ws2, htail_len, List.length_drop, wk.chain.wList_length, wk.hin_len]
        have hdiv_mod : st.k - wk.endSt.k = q * W + (st.k - wk.endSt.k) % W := by
          rw [← hq_m, Nat.mul_comm]; exact (Nat.div_add_mod _ W).symm
        have hmod_lt : (st.k - wk.endSt.k) % W < W := Nat.mod_lt _ hW_pos
        have hst_ge : wk.endSt.k ≤ st.k := by
          have := wk.chain.sum_wList; rw [wk.hend_eq] at this; omega
        have hkm_ge2 : 2 ≤ wk.endSt.k := hend_ge2 m hm_sp
        -- Elementwise: for `t < tail.length`, `ws1[t] <= ws2[t] <= ws1[t] + W`;
        -- for `t = tail.length` (last element): `ws2[t] <= ws1[t] <= ws2[t] + W`!
        have hD_le : Dfn s ≤ bitSumFrom 0 ws2 s + W := by
          -- Split `bitSumFrom` on `tail` (where `ws1 <= ws2`) and last element (where `st.k - q*W - 1 <= wk.endSt.k - 1 + W`)!
          have hsplit : ∀ (k : Nat) (l : List Nat) (a : Nat),
              bitSumFrom k (l ++ [a]) s = bitSumFrom k l s + if bit (k + l.length) s then a else 0 := by
            intro k l a
            induction l generalizing k with
            | nil => simp [bitSumFrom]
            | cons x xs ih =>
              simp only [List.cons_append, bitSumFrom, List.length_cons, ih (k + 1)]
              have hadd : k + 1 + xs.length = k + (xs.length + 1) := by omega
              rw [hadd, Nat.add_assoc]
          dsimp only [Dfn]
          rw [hsplit 0 tail _, hsplit 0 (wk.chain.wList.drop (idx + 1)) _]
          have hlen_dr : tail.length = (wk.chain.wList.drop (idx + 1)).length := by
            simp [htail_len, List.length_drop, wk.chain.wList_length, wk.hin_len]
          have htail_le : bitSumFrom 0 tail s ≤ bitSumFrom 0 (wk.chain.wList.drop (idx + 1)) s := by
            apply bitSumFrom_mono 0 _ _ s hlen_dr
            intro t h1 h2
            have ht_lt : idx + 1 + t < len := by omega
            have ht1 : tail[t]'h1 = wk.inputs[idx + 1 + t]'(by rw [wk.hin_len]; exact ht_lt) := by
              have h1' : tail[t]'h1 = (wk.inputs.drop (idx + 1))[t]'(by rw [hdrop]; exact h1) :=
                list_getElem_congr_eq hdrop.symm t h1 _
              rw [h1', List.getElem_drop]
            have ht2 : (wk.chain.wList.drop (idx + 1))[t]'h2 =
                wk.chain.wList[idx + 1 + t]'(by rw [wk.chain.wList_length, wk.hin_len]; exact ht_lt) :=
              List.getElem_drop
            rw [ht1, ht2]
            exact (wk.hstep_bounds (idx + 1 + t) ht_lt).2.2.1
          rw [← hlen_dr]
          cases bit (0 + tail.length) s <;> simp <;> omega
        have hdiff_lt : r + (bitSumFrom 0 ws2 s + W) < Dfn s + (len + 1) * W := by
          have hsplit : ∀ (k : Nat) (l : List Nat) (a : Nat),
              bitSumFrom k (l ++ [a]) s = bitSumFrom k l s + if bit (k + l.length) s then a else 0 := by
            intro k l a
            induction l generalizing k with
            | nil => simp [bitSumFrom]
            | cons x xs ih =>
              simp only [List.cons_append, bitSumFrom, List.length_cons, ih (k + 1)]
              have hadd : k + 1 + xs.length = k + (xs.length + 1) := by omega
              rw [hadd, Nat.add_assoc]
          dsimp only [Dfn]
          rw [hsplit 0 tail _, hsplit 0 (wk.chain.wList.drop (idx + 1)) _]
          have hlen_dr : tail.length = (wk.chain.wList.drop (idx + 1)).length := by
            simp [htail_len, List.length_drop, wk.chain.wList_length, wk.hin_len]
          have htail_diff : bitSumFrom 0 (wk.chain.wList.drop (idx + 1)) s ≤
              bitSumFrom 0 tail s + tail.length * W := by
            apply bitSumFrom_diff_le 0 _ _ s W hlen_dr
            intro t h1 h2
            have ht_lt : idx + 1 + t < len := by omega
            have ht1 : tail[t]'h1 = wk.inputs[idx + 1 + t]'(by rw [wk.hin_len]; exact ht_lt) := by
              have h1' : tail[t]'h1 = (wk.inputs.drop (idx + 1))[t]'(by rw [hdrop]; exact h1) :=
                list_getElem_congr_eq hdrop.symm t h1 _
              rw [h1', List.getElem_drop]
            have ht2 : (wk.chain.wList.drop (idx + 1))[t]'h2 =
                wk.chain.wList[idx + 1 + t]'(by rw [wk.chain.wList_length, wk.hin_len]; exact ht_lt) :=
              List.getElem_drop
            rw [ht1, ht2]
            have hsp := wk.hstep_bounds (idx + 1 + t) ht_lt
            have hbi_le : wk.bins[idx + 1 + t]'(by rw [wk.hbin_len]; exact ht_lt) ≤ bLast := by
              have hlt' : idx + 1 + t < prof.length := by omega
              have h1' : prof.getD (idx + 1 + t) 1 = prof[idx + 1 + t]'hlt' :=
                list_getD_eq_getElem prof (idx + 1 + t) 1 hlt'
              have heq' : wk.bins[idx + 1 + t]'(by rw [wk.hbin_len]; exact ht_lt) = prof[idx + 1 + t]'hlt' :=
                list_getElem_congr_eq hprof_m (idx + 1 + t) _ hlt'
              rw [heq', ← h1']; exact hprof_le_last (idx + 1 + t) ht_lt
            have hpow_le : 2 ^ (wk.bins[idx + 1 + t]'(by rw [wk.hbin_len]; exact ht_lt) * schDelta A) ≤ W :=
              Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right Delta hbi_le)
            have hwu := hsp.2.2.2.2.1
            omega
          have hr_lt_W : r < W := by
            have h1 : (prof.getD idx 1 - 1) * Delta ≤ X :=
              Nat.mul_le_mul_right Delta (Nat.le_trans (Nat.sub_le _ 1) (hprof_le_last idx hidx))
            exact Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) h1)
          have htail_mul : tail.length * W ≤ (len - 1) * W := Nat.mul_le_mul_right W (by omega)
          have hlen_mul : (len + 1) * W = (len - 1) * W + W + W := by
            have : len + 1 = (len - 1) + 1 + 1 := by omega
            rw [this, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          rw [← hlen_dr]
          cases bit (0 + tail.length) s <;> simp <;> omega
        refine ⟨s, hs_lt, ?_, ?_, ?_⟩
        · rw [hdelta_eq]
          refine List.mem_map.mpr ⟨_, hTb_cov b_end _ hact, ?_⟩
          omega
        · rw [hdelta_eq]; exact hD_le
        · rw [hdelta_eq]; exact hdiff_lt
      let codeFn (p r : Nat) : Nat :=
        if hpr : p ∈ ps ∧ r < 2 ^ ((prof.getD idx 1 - 1) * Delta) then
          Classical.choose (hwin p hpr.1 r hpr.2)
        else 0
      have hwc := window_count ps Tshift (2 ^ ((prof.getD idx 1 - 1) * Delta)) (2 ^ (len - idx)) ((len + 1) * W)
        Dfn codeFn deltaFn (nodup_dedupList _) (fun p hp r hr => by
          simp only [codeFn, hp, hr, and_self, ↓reduceDIte]
          exact Classical.choose_spec (hwin p hp r hr))
      have hTshift_len : Tshift.length ≤ n := by simpa [Tshift] using hTb_len b_end
      exact Nat.le_trans hwc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hTshift_len))
  -- Combine all tags: `mids.length * prodFn Bfn len <= (d * numQ) * prodFn Cfn len`
  have hcov_mul : mids.length * prodFn Bfn len ≤ (d * numQ) * prodFn Cfn len := by
    have hsum_tag : ∀ (ts : List (Fin d × Nat)) (xs : List (List Nat)),
        (∀ x ∈ xs, tagOf x ∈ ts) →
        (∀ t ∈ ts, (xs.filter (fun x => decide (tagOf x = t))).length * prodFn Bfn len ≤ prodFn Cfn len) →
        xs.length * prodFn Bfn len ≤ ts.length * prodFn Cfn len := by
      intro ts
      induction ts with
      | nil =>
        intro xs hcov _
        cases xs with
        | nil => simp
        | cons x _ => exact absurd (hcov x (by simp)) (by simp)
      | cons t0 ts ih_ts =>
        intro xs hcov hfb
        let xs1 := xs.filter (fun x => decide (tagOf x = t0))
        let xs2 := xs.filter (fun x => !decide (tagOf x = t0))
        have hsp : xs.length = xs1.length + xs2.length :=
          list_filter_split_len xs (fun x => decide (tagOf x = t0))
        have h1' : xs1.length * prodFn Bfn len ≤ prodFn Cfn len := hfb t0 (by simp)
        have h2' : xs2.length * prodFn Bfn len ≤ ts.length * prodFn Cfn len := by
          apply ih_ts xs2
          · intro x hx
            have ⟨hxxs, hne⟩ := List.mem_filter.mp hx
            rcases List.mem_cons.mp (hcov x hxxs) with heq | hmem
            · simp [heq] at hne
            · exact hmem
          · intro t ht
            have hsub : (xs2.filter (fun x => decide (tagOf x = t))).length ≤
                (xs.filter (fun x => decide (tagOf x = t))).length :=
              list_filter_filter_le xs _ _
            exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) (hfb t (by simp [ht]))
        rw [hsp, Nat.add_mul, List.length_cons, Nat.succ_mul]
        omega
    rw [← htagUniv_len]
    exact hsum_tag tagUniv mids htag_cov hfiber_bound
  -- Cancel `prodFn Bfn len` cleanly!
  -- Express `Cfn idx = Bfn idx * Gfn idx` for every `idx < len`:
  --   idx = 0: Bfn 0 = 1, Cfn 0 = (len + 1) * W
  --   idx >= 1: Bfn idx = 2^((prof[idx] - 1) * Delta), W = Bfn idx * 2^(Delta + (X - prof[idx] * Delta)),
  --             so Cfn idx = Bfn idx * (2^(len - idx) * n * (len + 1) * 2^(Delta + (X - prof[idx] * Delta)))!
  let Gfn (idx : Nat) : Nat :=
    if idx = 0 then (len + 1) * W
    else 2 ^ (len - idx) * (n * ((len + 1) * 2 ^ (Delta + (X - prof.getD idx 1 * Delta))))
  have hC_eq : ∀ idx < len, Cfn idx = Bfn idx * Gfn idx := by
    intro idx hidx
    by_cases h0 : idx = 0
    · simp [Cfn, Bfn, Gfn, h0]
    · simp only [Cfn, Bfn, Gfn, h0, ↓reduceIte]
      have hbi_ge1 : 1 ≤ prof.getD idx 1 := by
        have hlt : idx < prof.length := by omega
        rw [list_getD_eq_getElem prof idx 1 hlt]
        exact (hprof_rng _ (List.getElem_mem hlt)).1
      have hbi_le : prof.getD idx 1 ≤ bLast := hprof_le_last idx hidx
      have hW_split : W = 2 ^ ((prof.getD idx 1 - 1) * Delta) * 2 ^ (Delta + (X - prof.getD idx 1 * Delta)) := by
        dsimp only [W]
        rw [← Nat.pow_add]
        congr 1
        have h1 : (prof.getD idx 1 - 1) * Delta + Delta = prof.getD idx 1 * Delta := by
          have hb1 : prof.getD idx 1 = (prof.getD idx 1 - 1) + 1 := by omega
          calc (prof.getD idx 1 - 1) * Delta + Delta
              = ((prof.getD idx 1 - 1) + 1) * Delta := by rw [Nat.add_mul, Nat.one_mul]
            _ = prof.getD idx 1 * Delta := congrArg (· * Delta) hb1.symm
        have h2 : prof.getD idx 1 * Delta ≤ X := Nat.mul_le_mul_right Delta hbi_le
        omega
      rw [hW_split]; ac_rfl
  have hprodC : prodFn Cfn len = prodFn Bfn len * prodFn Gfn len := by
    rw [prodFn_congr Cfn (fun i => Bfn i * Gfn i) len hC_eq, prodFn_mul]
  rw [hprodC] at hcov_mul
  have hB_pos : 0 < prodFn Bfn len := by
    apply prodFn_pos
    intro i _
    by_cases h0 : i = 0
    · simp [Bfn, h0]
    · simp only [Bfn, h0, ↓reduceIte]; exact Nat.pow_pos (by decide)
  have hmids_le : mids.length ≤ (d * numQ) * prodFn Gfn len := by
    have hre : mids.length * prodFn Bfn len ≤ ((d * numQ) * prodFn Gfn len) * prodFn Bfn len := by
      calc mids.length * prodFn Bfn len
          ≤ (d * numQ) * (prodFn Bfn len * prodFn Gfn len) := hcov_mul
        _ = ((d * numQ) * prodFn Gfn len) * prodFn Bfn len := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hre hB_pos
  -- Evaluate `prodFn Gfn len`!
  cases hlen_eq : len with
  | zero => omega
  | succ len' =>
    have hG_eval : prodFn Gfn (len' + 1) =
        ((len' + 1 + 1) * W) *
        (2 ^ ((len' + 1) * len' / 2) * n ^ len' * (len' + 1 + 1) ^ len' *
          2 ^ (len' * Delta + profGapSum Delta prof)) := by
      simp only [prodFn, Gfn, ↓reduceIte]
      have hlenW : (len + 1) * W = (len' + 1 + 1) * W := by rw [hlen_eq]
      rw [hlenW]
      congr 1
      have hsub : ∀ i < len',
          (if i + 1 = 0 then (len' + 1 + 1) * W
           else 2 ^ (len - (i + 1)) * (n * ((len + 1) * 2 ^ (Delta + (X - prof.getD (i + 1) 1 * Delta))))) =
          (2 ^ (len' - i) * 2 ^ (Delta + (X - prof.getD (i + 1) 1 * Delta))) * (n * (len' + 1 + 1)) := by
        intro i _
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        rw [hlen_eq]
        have : len' + 1 - (i + 1) = len' - i := by omega
        rw [this]; ac_rfl
      rw [prodFn_congr _ _ len' hsub, prodFn_mul, prodFn_mul, prodFn_const, Nat.mul_pow,
          prodFn_pow2, prodFn_pow2]
      have htri : ((List.range len').map (fun i => len' - i)).sum = (len' + 1) * len' / 2 := by
        have hgen : ∀ k, ((List.range k).map (fun i => k - i)).sum = (k + 1) * k / 2 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
            have hcongr : (List.range k).map ((fun i => k + 1 - i) ∘ Nat.succ) =
                (List.range k).map (fun i => k - i) := by
              apply List.map_congr_left; intro i _; simp
            rw [hcongr, ih]
            have hmul : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
              have h2k : k + 1 + 1 = 2 + k := by omega
              rw [h2k, Nat.add_mul, Nat.mul_comm k (k + 1)]
            rw [hmul, Nat.mul_add_div (by decide)]
            omega
        exact hgen len'
      have hgap : ((List.range len').map (fun i => Delta + (X - prof.getD (i + 1) 1 * Delta))).sum =
          len' * Delta + profGapSum Delta prof := by
        unfold profGapSum
        have hlen_p : prof.length - 1 = len' := by rw [hprof_len, hlen_eq]; omega
        rw [hlen_p]
        have hX_eq : prof.getD len' 1 * Delta = X := by
          simp only [X, bLast, hlen_eq]; rfl
        rw [hX_eq]
        have hsum_add : ∀ (l : List Nat) (f : Nat → Nat),
            (l.map (fun i => Delta + f i)).sum = l.length * Delta + (l.map f).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]; omega
        simpa [List.length_range] using hsum_add (List.range len') (fun i => X - prof.getD (i + 1) 1 * Delta)
      rw [htri, hgap]; ac_rfl
    rw [hlen_eq, hG_eval] at hmids_le
    -- Combine `d <= n` and `numQ * W <= (len' + 1) * schH A n`!
    have hfinal : (d * numQ) *
        (((len' + 1 + 1) * W) *
          (2 ^ ((len' + 1) * len' / 2) * n ^ len' * (len' + 1 + 1) ^ len' *
            2 ^ (len' * Delta + profGapSum Delta prof))) ≤
        n ^ (len' + 1) * (len' + 1) * schH A n * (len' + 1 + 1) ^ (len' + 1) *
          2 ^ ((len' + 1) * (len' + 1 - 1) / 2 + (len' + 1 - 1) * Delta + profGapSum Delta prof) := by
      have hd_numQ : d * (numQ * W) ≤ n * ((len' + 1) * schH A n) :=
        Nat.mul_le_mul hdn (by rw [← hlen_eq]; exact hnumQ_mul)
      have hL : (d * numQ) *
          (((len' + 1 + 1) * W) *
            (2 ^ ((len' + 1) * len' / 2) * n ^ len' * (len' + 1 + 1) ^ len' *
              2 ^ (len' * Delta + profGapSum Delta prof))) =
          (d * (numQ * W)) *
            (n ^ len' * ((len' + 1 + 1) * (len' + 1 + 1) ^ len') *
              (2 ^ ((len' + 1) * len' / 2) * 2 ^ (len' * Delta + profGapSum Delta prof))) := by ac_rfl
      have hR : n ^ (len' + 1) * (len' + 1) * schH A n * (len' + 1 + 1) ^ (len' + 1) *
            2 ^ ((len' + 1) * (len' + 1 - 1) / 2 + (len' + 1 - 1) * Delta + profGapSum Delta prof) =
          (n * ((len' + 1) * schH A n)) *
            (n ^ len' * ((len' + 1 + 1) * (len' + 1 + 1) ^ len') *
              (2 ^ ((len' + 1) * len' / 2) * 2 ^ (len' * Delta + profGapSum Delta prof))) := by
        have hsub1 : len' + 1 - 1 = len' := by omega
        rw [hsub1, Nat.pow_succ n, Nat.pow_succ (len' + 1 + 1),
            Nat.pow_add 2 ((len' + 1) * len' / 2 + len' * Delta),
            Nat.pow_add 2 ((len' + 1) * len' / 2),
            Nat.pow_add 2 (len' * Delta)]
        ac_rfl
      rw [hL, hR]
      exact Nat.mul_le_mul_right _ hd_numQ
    exact Nat.le_trans hmids_le hfinal

end MonotoneWalk


/-! ## 5. Overlapping-Window Bound, Pure-Nat `A >= 7` Closure, and Main Theorem -/

/-- Exact telescoping identity on a nondecreasing sequence `x : Nat → Nat`:
    for `a <= b`, `x b - x a = ∑_{e=a}^{b-1} (x (e + 1) - x e)`. -/
theorem mono_diff_eq_sum (x : Nat → Nat) (hmono : ∀ i, x i ≤ x (i + 1)) :
    ∀ a len, x (a + len) - x a = ((List.range len).map fun t => x (a + t + 1) - x (a + t)).sum := by
  intro a len
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← ih]
    have h1 : x a ≤ x (a + len) := by
      have hgen : ∀ k, x a ≤ x (a + k) := by
        intro k; induction k with
        | zero => exact Nat.le_refl _
        | succ k ihk => exact Nat.le_trans ihk (hmono (a + k))
      exact hgen len
    have h2 : x (a + len) ≤ x (a + len + 1) := hmono (a + len)
    have hadd : a + (len + 1) = a + len + 1 := by omega
    rw [hadd]; omega

/-- Overlapping-window bound (pure Nat):
    for any nondecreasing `x : Nat → Nat` and any `s0, M_win, L` with `2 <= L`,
      `2 * ∑_{r=0}^{M_win - 1} ∑_{t=1}^{L - 1} (x (s0 + r + L - 1) - x (s0 + r + t))`
      `<= (L - 1) * (L - 2) * (x (s0 + M_win + L - 2) - x (s0 + 1))`. -/
theorem overlap_sum_le (x : Nat → Nat) (hmono : ∀ i, x i ≤ x (i + 1))
    (s0 M_win L : Nat) (hL2 : 2 ≤ L) (hM1 : 1 ≤ M_win) :
    2 * ((List.range M_win).map fun r =>
      ((List.range (L - 1)).map fun t => x (s0 + r + L - 1) - x (s0 + r + 1 + t)).sum).sum ≤
    (L - 1) * (L - 2) * (x (s0 + M_win + L - 2) - x (s0 + 1)) := by
  -- Express each inner sum in terms of edge increments `d e := x (e + 1) - x e`:
  -- For fixed `r < M_win`, the window `[s0 + r + 1, ..., s0 + r + L - 1]` has `L - 2` edges
  -- `e = s0 + r + 1 + k` (`0 <= k < L - 2`), with edge `k` counted `(k + 1)` times!
  let edge (e : Nat) : Nat := x (e + 1) - x e
  have hinner : ∀ base m : Nat,
      ((List.range (m + 1)).map fun t => x (base + m) - x (base + t)).sum =
      ((List.range m).map fun k => (k + 1) * edge (base + k)).sum := by
    intro base m
    induction m with
    | zero => simp
    | succ m ih =>
      -- Separate the `t = m + 1` term (which is `0`) and rewrite `x(base + m + 1) - x(base + t)`
      -- as `(x(base + m) - x(base + t)) + edge (base + m)`!
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hlast : x (base + (m + 1)) - x (base + (m + 1)) = 0 := Nat.sub_self _
      rw [hlast, Nat.add_zero]
      have hsplit : ((List.range (m + 1)).map fun t => x (base + (m + 1)) - x (base + t)).sum =
          ((List.range (m + 1)).map fun t => (x (base + m) - x (base + t)) + edge (base + m)).sum := by
        congr 1
        apply List.map_congr_left
        intro t ht
        have htm : t ≤ m := by have := List.mem_range.mp ht; omega
        have h1 : x (base + t) ≤ x (base + m) := by
          have hgen : ∀ k, x (base + t) ≤ x (base + t + k) := by
            intro k; induction k with
            | zero => exact Nat.le_refl _
            | succ k ihk => exact Nat.le_trans ihk (hmono _)
          have heq : base + t + (m - t) = base + m := by omega
          rw [← heq]; exact hgen (m - t)
        have h2 : x (base + m) ≤ x (base + m + 1) := hmono _
        have hadd : base + (m + 1) = base + m + 1 := by omega
        dsimp only [edge]; rw [hadd]; omega
      rw [hsplit]
      have hsum_add : ∀ (l : List Nat) (f : Nat → Nat) (c : Nat),
          (l.map fun t => f t + c).sum = (l.map f).sum + l.length * c := by
        intro l f c
        induction l with
        | nil => simp
        | cons a as ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ihl]; omega
      rw [hsum_add, List.length_range, ih]
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  -- Apply `hinner` with `base = s0 + r + 1` and `m = L - 2`!
  let m := L - 2
  have hm_eq : L - 1 = m + 1 := by omega
  have houter_eq :
      ((List.range M_win).map fun r =>
        ((List.range (L - 1)).map fun t => x (s0 + r + L - 1) - x (s0 + r + 1 + t)).sum).sum =
      ((List.range M_win).map fun r =>
        ((List.range m).map fun k => (k + 1) * edge (s0 + 1 + r + k)).sum).sum := by
    congr 1
    apply List.map_congr_left
    intro r _
    have hcongr : (List.range (L - 1)).map (fun t => x (s0 + r + L - 1) - x (s0 + r + 1 + t)) =
        (List.range (m + 1)).map (fun t => x ((s0 + r + 1) + m) - x ((s0 + r + 1) + t)) := by
      rw [hm_eq]
      apply List.map_congr_left
      intro t _
      have h1 : s0 + r + L - 1 = s0 + r + 1 + m := by omega
      rw [h1]
    rw [hcongr, hinner (s0 + r + 1) m]
    congr 1
    apply List.map_congr_left
    intro k _
    have h2 : s0 + r + 1 + k = s0 + 1 + r + k := by omega
    rw [h2]
  rw [houter_eq]
  -- Swap sums: `∑_{r=0}^{M_win-1} ∑_{k=0}^{m-1} (k+1) * edge(s0+1+r+k)`
  -- `= ∑_{k=0}^{m-1} (k+1) * ∑_{r=0}^{M_win-1} edge(s0+1+k+r)`!
  have hswap : ∀ (a b : Nat) (f : Nat → Nat → Nat),
      ((List.range a).map fun r => ((List.range b).map fun k => f r k).sum).sum =
      ((List.range b).map fun k => ((List.range a).map fun r => f r k).sum).sum := by
    intro a b f
    induction a with
    | zero =>
      simp
      have h0 : ∀ l : List Nat, (l.map fun _ => 0).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
      exact (h0 (List.range b)).symm
    | succ a iha =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, iha]
      have hadd : ∀ (l : List Nat) (g1 g2 : Nat → Nat),
          (l.map g1).sum + (l.map g2).sum = (l.map fun k => g1 k + g2 k).sum := by
        intro l g1 g2
        induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega
      rw [hadd]
      congr 1
      apply List.map_congr_left
      intro k _
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [hswap]
  -- Each inner sum `∑_{r=0}^{M_win-1} (k+1) * edge(s0+1+r+k) <= (k+1) * (x(s0 + M_win + L - 2) - x(s0 + 1))`!
  let totalDiff := x (s0 + M_win + L - 2) - x (s0 + 1)
  have hrow_le : ∀ k ∈ List.range m,
      ((List.range M_win).map fun r => (k + 1) * edge (s0 + 1 + r + k)).sum ≤ (k + 1) * totalDiff := by
    intro k hk
    have hkm : k < m := List.mem_range.mp hk
    have hmul_out : ∀ (l : List Nat) (c : Nat) (f : Nat → Nat),
        (l.map fun r => c * f r).sum = c * (l.map f).sum := by
      intro l c f
      induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [hmul_out]
    apply Nat.mul_le_mul_left
    have hcongr : (List.range M_win).map (fun r => edge (s0 + 1 + r + k)) =
        (List.range M_win).map (fun r => x ((s0 + 1 + k) + r + 1) - x ((s0 + 1 + k) + r)) := by
      apply List.map_congr_left
      intro r _
      dsimp only [edge]
      have h1 : s0 + 1 + r + k = s0 + 1 + k + r := by omega
      rw [h1]
    rw [hcongr, ← mono_diff_eq_sum x hmono (s0 + 1 + k) M_win]
    -- `x(s0 + 1 + k + M_win) - x(s0 + 1 + k) <= x(s0 + M_win + L - 2) - x(s0 + 1)`
    have hmono_le : ∀ a b, a ≤ b → x a ≤ x b := by
      intro a b hab
      have hgen : ∀ d, x a ≤ x (a + d) := by
        intro d; induction d with | zero => exact Nat.le_refl _ | succ d ihd => exact Nat.le_trans ihd (hmono _)
      have : a + (b - a) = b := by omega
      rw [← this]; exact hgen (b - a)
    have h1 : x (s0 + 1) ≤ x (s0 + 1 + k) := hmono_le _ _ (by omega)
    have h2 : x (s0 + 1 + k + M_win) ≤ x (s0 + M_win + L - 2) := hmono_le _ _ (by omega)
    dsimp only [totalDiff]; omega
  have hsum_rows :
      ((List.range m).map fun k => ((List.range M_win).map fun r => (k + 1) * edge (s0 + 1 + r + k)).sum).sum ≤
      ((List.range m).map fun k => (k + 1) * totalDiff).sum := by
    have hgen : ∀ (l : List Nat) (f g : Nat → Nat), (∀ k ∈ l, f k ≤ g k) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons a as ih =>
        have h1 := hfg a (by simp)
        have h2 := ih (fun k hk => hfg k (by simp [hk]))
        simp; omega
    exact hgen (List.range m) _ _ hrow_le
  have htri2 : 2 * ((List.range m).map fun k => (k + 1) * totalDiff).sum = (m + 1) * m * totalDiff := by
    have hgen : ∀ k, 2 * ((List.range k).map fun j => (j + 1) * totalDiff).sum = (k + 1) * k * totalDiff := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Nat.mul_add, ih]
        have h1 : (k + 1) * k + 2 * (k + 1) = (k + 1 + 1) * (k + 1) := by
          rw [Nat.mul_comm (k + 1) k, ← Nat.add_mul, Nat.add_comm k 2]
        calc (k + 1) * k * totalDiff + 2 * ((k + 1) * totalDiff)
            = ((k + 1) * k + 2 * (k + 1)) * totalDiff := by rw [← Nat.mul_assoc 2 (k + 1) totalDiff, ← Nat.add_mul]
          _ = (k + 1 + 1) * (k + 1) * totalDiff := by rw [h1]
    exact hgen m
  have hmul2 := Nat.mul_le_mul_left 2 hsum_rows
  rw [htri2, ← hm_eq] at hmul2
  exact hmul2

/-! ### Pure-Nat `A >= 7` Power-of-2 and Polynomial Closure Lemmas -/

theorem four_A2_plus1_le (A : Nat) (hA : 7 ≤ A) : 4 * A * A + 1 ≤ 2 ^ (A + 1) := by
  have hquad : ∀ m, 7 ≤ m → 4 * (m + 1) * (m + 1) + 1 ≤ 2 * (4 * m * m + 1) := by
    intro m hm
    have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h2 : 7 * m ≤ m * m := Nat.mul_le_mul_right m hm
    rw [Nat.mul_assoc 4 (m + 1), h1, Nat.mul_assoc 4 m, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  have hgen : ∀ k, 4 * (k + 7) * (k + 7) + 1 ≤ 2 ^ (k + 7 + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hpow : 2 ^ (k + 1 + 7 + 1) = 2 * 2 ^ (k + 7 + 1) := by
        have : k + 1 + 7 + 1 = (k + 7 + 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have hq := hquad (k + 7) (by omega)
      have hadd : k + 1 + 7 = (k + 7) + 1 := by omega
      rw [hpow, hadd]
      omega
  have hAk : A = (A - 7) + 7 := by omega
  rw [hAk]; exact hgen (A - 7)

theorem A_le_pow2_half (A : Nat) (hA : 7 ≤ A) : A ≤ 2 ^ ((A - 1) / 2) := by
  -- Strong induction on A
  have hgen : ∀ m, ∀ A, A ≤ m → 7 ≤ A → A ≤ 2 ^ ((A - 1) / 2) := by
    intro m
    induction m with
    | zero => intro A h1 h2; omega
    | succ m ih =>
      intro A hAm hA7
      by_cases h7 : A = 7
      · subst h7; decide
      · by_cases h8 : A = 8
        · subst h8; decide
        · have hprev := ih (A - 2) (by omega) (by omega)
          have hdiv : (A - 1) / 2 = (A - 2 - 1) / 2 + 1 := by omega
          rw [hdiv, Nat.pow_succ]
          omega
  exact hgen A A (Nat.le_refl _) hA

theorem twoA_plus1_le_pow2 (A : Nat) (hA : 7 ≤ A) : 2 * A + 1 ≤ 2 ^ ((A + 2) / 2) := by
  have hgen : ∀ m, ∀ A, A ≤ m → 7 ≤ A → 2 * A + 1 ≤ 2 ^ ((A + 2) / 2) := by
    intro m
    induction m with
    | zero => intro A h1 h2; omega
    | succ m ih =>
      intro A hAm hA7
      by_cases h7 : A = 7
      · subst h7; decide
      · by_cases h8 : A = 8
        · subst h8; decide
        · have hprev := ih (A - 2) (by omega) (by omega)
          have hdiv : (A + 2) / 2 = (A - 2 + 2) / 2 + 1 := by omega
          rw [hdiv, Nat.pow_succ]
          omega
  exact hgen A A (Nat.le_refl _) hA

theorem Mwin_le_pow2 (A : Nat) (hA : 7 ≤ A) : schMwin A ≤ 2 ^ A := by
  have h1 := four_A2_plus1_le A hA
  rw [Nat.pow_succ 2 A, Nat.mul_comm (2 ^ A) 2, Nat.mul_assoc 4 A A] at h1
  unfold schMwin
  have h2A : 2 * A ≤ A * A := by
    have : 7 * A ≤ A * A := Nat.mul_le_mul_right A hA
    omega
  omega

/-- Slot fit for all `A >= 7`, `n >= 2`:
    `schU A * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 <= n * 2 ^ (6 * A ^ 2)`. -/
theorem slot_fit_A_ge_7 (A n : Nat) (hA : 7 ≤ A) (hn : 2 ≤ n) :
    schU A * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ n * 2 ^ (6 * A ^ 2) := by
  let u := schU A
  have hu_ge : 4 ≤ u := by
    dsimp only [u, schU]
    have hsq : 7 * 7 ≤ A * A := Nat.mul_le_mul hA hA
    have hmul4 : 4 * A * A = 4 * (A * A) := Nat.mul_assoc 4 A A
    omega
  have hu1_le : u + 1 ≤ 2 ^ (A + 1) := four_A2_plus1_le A hA
  have hA_le : A ≤ 2 ^ ((A - 1) / 2) := A_le_pow2_half A hA
  -- First show `2 * u * n + 2 <= (u + 1) * schP A n 1 1`
  have hP11_ge : 2 * n ≤ schP A n 1 1 := by
    unfold schP
    have h1 : 1 ≤ u + 1 - 1 := by omega
    have h2 : 1 ≤ (u + 1) ^ (A - 1) := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 ≤ 2 ^ (u - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have h4 : 1 * 1 * 1 * 2 ≤ (u + 1 - 1) * (u + 1) ^ (A - 1) * A * 2 ^ (u - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (by omega)) h3
    simpa [u] using Nat.mul_le_mul_right n h4
  have htail_le : 2 * u * n + 2 ≤ (u + 1) * schP A n 1 1 := by
    have h1 : u * (2 * n) ≤ u * schP A n 1 1 := Nat.mul_le_mul_left u hP11_ge
    have h2 : 2 ≤ schP A n 1 1 := by omega
    have h3 : 2 * u * n = u * (2 * n) := by ac_rfl
    rw [Nat.add_mul, Nat.one_mul, h3]; omega
  have hlhs_le : u * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ 2 * ((u + 1) * schP A n 1 1) := by
    have h1 : u * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 =
        (u + 1) * schP A n 1 1 + (2 * u * n + 2) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have : u * (2 * n) = 2 * u * n := by ac_rfl
      rw [this]; omega
    rw [h1]; omega
  -- Bound `2 * ((u + 1) * schP A n 1 1) <= n * 2^((A + 1)*(A + 1) + (A - 1)/2 + u)`
  have hP_ub : 2 * ((u + 1) * schP A n 1 1) ≤ n * 2 ^ ((A + 1) * (A + 1) + (A - 1) / 2 + u) := by
    have hstep1 : (u + 1) * schP A n 1 1 ≤ (u + 1) ^ (A + 1) * A * 2 ^ (u - 1) * n := by
      unfold schP
      have hsub : u + 1 - 1 = u := by omega
      have hpow : (u + 1) ^ (A + 1) = (u + 1) * ((u + 1) * (u + 1) ^ (A - 1)) := by
        have h1 : A + 1 = (A - 1) + 1 + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.pow_succ]; ac_rfl
      have hle1 : (u + 1) * (u * (u + 1) ^ (A - 1)) ≤ (u + 1) * ((u + 1) * (u + 1) ^ (A - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      rw [← hpow] at hle1
      have hmul := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2 ^ (u - 1)) (Nat.mul_le_mul_right A hle1))
      have heqL : (u + 1) * ((schU A + 1 - 1) * (schU A + 1) ^ (A - 1) * A * 2 ^ (schU A - 1) * n) =
          (u + 1) * (u * (u + 1) ^ (A - 1)) * A * 2 ^ (u - 1) * n := by
        dsimp only [u]; rw [hsub]; ac_rfl
      rw [heqL]; exact hmul
    have hpow_u1 : (u + 1) ^ (A + 1) ≤ 2 ^ ((A + 1) * (A + 1)) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hu1_le (A + 1)
    have hstep2 : (u + 1) ^ (A + 1) * A * 2 ^ (u - 1) * n ≤
        2 ^ ((A + 1) * (A + 1)) * 2 ^ ((A - 1) / 2) * 2 ^ (u - 1) * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow_u1 hA_le))
    have hstep3 := Nat.mul_le_mul_left 2 (Nat.le_trans hstep1 hstep2)
    have heqR : 2 * (2 ^ ((A + 1) * (A + 1)) * 2 ^ ((A - 1) / 2) * 2 ^ (u - 1) * n) =
        n * 2 ^ ((A + 1) * (A + 1) + (A - 1) / 2 + u) := by
      have hu_eq : 2 * 2 ^ (u - 1) = 2 ^ u := by
        have h1 : u = (u - 1) + 1 := by omega
        calc 2 * 2 ^ (u - 1) = 2 ^ ((u - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = 2 ^ u := congrArg (2 ^ ·) h1.symm
      rw [Nat.pow_add, Nat.pow_add, ← hu_eq]; ac_rfl
    rw [heqR] at hstep3; exact hstep3
  have hexp_le : (A + 1) * (A + 1) + (A - 1) / 2 + u ≤ 6 * A ^ 2 := by
    have hsq : A ^ 2 = A * A := by simp [Nat.pow_succ]
    have h1 : (A + 1) * (A + 1) = A * A + 2 * A + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h2 : 7 * A ≤ A * A := Nat.mul_le_mul_right A hA
    have hmul4 : 4 * A * A = 4 * (A * A) := Nat.mul_assoc 4 A A
    dsimp only [u, schU]; rw [hsq, h1, hmul4]; omega
  exact Nat.le_trans hlhs_le (Nat.le_trans hP_ub (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) hexp_le)))

/-- Upper bound on `schH A n` as a pure power of 2 (valid for all `A >= 7`, `2 * n <= 2 ^ (A ^ 3)`). -/
theorem schH_le_pow2 (A n : Nat) (hA : 7 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3)) :
    schH A n ≤ 2 ^ (A ^ 3 + 5 * A * A + A + (A - 1) / 2 - 1) := by
  let u := schU A
  let EH := A ^ 3 + 5 * A * A + A + (A - 1) / 2 - 1
  have hu1_le : u + 1 ≤ 2 ^ (A + 1) := four_A2_plus1_le A hA
  have hA_le : A ≤ 2 ^ ((A - 1) / 2) := A_le_pow2_half A hA
  have hA3_ge : 1 ≤ A ^ 3 := Nat.one_le_pow 3 A (by omega)
  have hn_le : n ≤ 2 ^ (A ^ 3 - 1) := by
    have h1 : 2 ^ (A ^ 3) = 2 * 2 ^ (A ^ 3 - 1) := by
      have hsub : A ^ 3 = (A ^ 3 - 1) + 1 := by omega
      calc 2 ^ (A ^ 3) = 2 ^ ((A ^ 3 - 1) + 1) := congrArg (2 ^ ·) hsub
        _ = 2 * 2 ^ (A ^ 3 - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1] at h2n; omega
  have hP11_le : schP A n 1 1 ≤ 2 ^ (EH - 1) := by
    unfold schP
    have hsub : u + 1 - 1 = u := by omega
    have hpow : (u + 1) ^ A = (u + 1) * (u + 1) ^ (A - 1) := by
      have hA1 : A = (A - 1) + 1 := by omega
      calc (u + 1) ^ A = (u + 1) ^ ((A - 1) + 1) := congrArg ((u + 1) ^ ·) hA1
        _ = (u + 1) * (u + 1) ^ (A - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : u * (u + 1) ^ (A - 1) ≤ (u + 1) ^ A := by
      rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : (u + 1) ^ A ≤ 2 ^ ((A + 1) * A) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hu1_le A
    have h3 : (schU A + 1 - 1) * (schU A + 1) ^ (A - 1) * A * 2 ^ (schU A - 1) * n ≤
        2 ^ ((A + 1) * A) * 2 ^ ((A - 1) / 2) * 2 ^ (u - 1) * 2 ^ (A ^ 3 - 1) := by
      have heq : (schU A + 1 - 1) * (schU A + 1) ^ (A - 1) = u * (u + 1) ^ (A - 1) := by
        dsimp only [u]; rw [hsub]
      rw [heq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_trans h1 h2) hA_le)) hn_le
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h3
    have hexp : (A + 1) * A + (A - 1) / 2 + (u - 1) + (A ^ 3 - 1) ≤ EH - 1 := by
      have hmul : (A + 1) * A = A * A + A := by rw [Nat.add_mul, Nat.one_mul]
      have hmul4 : 4 * A * A = 4 * (A * A) := Nat.mul_assoc 4 A A
      have hmul5 : 5 * A * A = 5 * (A * A) := Nat.mul_assoc 5 A A
      have hA2_ge : 49 ≤ A * A := Nat.mul_le_mul hA hA
      dsimp only [EH, u, schU]; rw [hmul, hmul4, hmul5]; omega
    exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) hexp)
  have hrest_le : 2 * n + 2 ^ (A ^ 3) ≤ 2 ^ (EH - 1) := by
    have h1 : 2 * n + 2 ^ (A ^ 3) ≤ 2 ^ (A ^ 3 + 1) := by
      rw [Nat.pow_succ 2 (A ^ 3)]; omega
    have hexp : A ^ 3 + 1 ≤ EH - 1 := by
      have : 7 * 7 ≤ A * A := Nat.mul_le_mul hA hA
      have hmul5 : 5 * A * A = 5 * (A * A) := Nat.mul_assoc 5 A A
      dsimp only [EH]; rw [hmul5]; omega
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) hexp)
  have hEH_ge : 1 ≤ EH := by
    have : 7 * 7 ≤ A * A := Nat.mul_le_mul hA hA
    have hmul5 : 5 * A * A = 5 * (A * A) := Nat.mul_assoc 5 A A
    dsimp only [EH]; rw [hmul5]; omega
  have hpow2 : 2 ^ EH = 2 ^ (EH - 1) + 2 ^ (EH - 1) := by
    have hsub : EH = (EH - 1) + 1 := by omega
    calc 2 ^ EH = 2 ^ ((EH - 1) + 1) := congrArg (2 ^ ·) hsub
      _ = 2 ^ (EH - 1) * 2 := Nat.pow_succ 2 (EH - 1)
      _ = 2 ^ (EH - 1) + 2 ^ (EH - 1) := by omega
  unfold schH
  rw [hpow2]; omega

/-- Combined pure-Nat error exponent `E_tot` covering `2 * M_win * A^L * L * H * (L + 1)^L * 2^((L - 1)*Delta)`. -/
def schEtot (A : Nat) : Nat :=
  1 + A + 2 * A * ((A - 1) / 2) + (A + 2) / 2 +
  (A ^ 3 + 5 * A * A + A + (A - 1) / 2 - 1) +
  2 * A * ((A + 2) / 2) + (2 * A - 1) * (A * A)

theorem window_coeff_le_pow2 (A n : Nat) (hA : 7 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3)) :
    2 * schMwin A * A ^ schL A * schL A * schH A n * (schL A + 1) ^ schL A *
      2 ^ ((schL A - 1) * schDelta A) ≤ 2 ^ schEtot A := by
  have hM := Mwin_le_pow2 A hA
  have hA_p := A_le_pow2_half A hA
  have hL1_p := twoA_plus1_le_pow2 A hA
  have hL_p : schL A ≤ 2 ^ ((A + 2) / 2) := by unfold schL; omega
  have hH_p := schH_le_pow2 A n hA h2n
  have hAL : A ^ schL A ≤ 2 ^ (2 * A * ((A - 1) / 2)) := by
    unfold schL
    rw [Nat.mul_comm (2 * A) ((A - 1) / 2), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left hA_p (2 * A)
  have hL1L : (schL A + 1) ^ schL A ≤ 2 ^ (2 * A * ((A + 2) / 2)) := by
    unfold schL
    rw [Nat.mul_comm (2 * A) ((A + 2) / 2), Nat.pow_mul 2]
    exact Nat.pow_le_pow_left hL1_p (2 * A)
  have hprod :
      2 * schMwin A * A ^ schL A * schL A * schH A n * (schL A + 1) ^ schL A *
        2 ^ ((schL A - 1) * schDelta A) ≤
      2 ^ 1 * 2 ^ A * 2 ^ (2 * A * ((A - 1) / 2)) * 2 ^ ((A + 2) / 2) *
        2 ^ (A ^ 3 + 5 * A * A + A + (A - 1) / 2 - 1) *
        2 ^ (2 * A * ((A + 2) / 2)) * 2 ^ ((2 * A - 1) * (A * A)) := by
    have h1 : 2 * schMwin A ≤ 2 ^ 1 * 2 ^ A := Nat.mul_le_mul_left 2 hM
    have h2 := Nat.mul_le_mul h1 hAL
    have h3 := Nat.mul_le_mul h2 hL_p
    have h4 := Nat.mul_le_mul h3 hH_p
    have h5 := Nat.mul_le_mul h4 hL1L
    exact Nat.mul_le_mul_right _ h5
  have hpow_eq :
      2 ^ 1 * 2 ^ A * 2 ^ (2 * A * ((A - 1) / 2)) * 2 ^ ((A + 2) / 2) *
        2 ^ (A ^ 3 + 5 * A * A + A + (A - 1) / 2 - 1) *
        2 ^ (2 * A * ((A + 2) / 2)) * 2 ^ ((2 * A - 1) * (A * A)) = 2 ^ schEtot A := by
    unfold schEtot
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  rw [← hpow_eq]; exact hprod

/-- Strict pure-Nat polynomial contradiction for every `A >= 7`:
    `2 * schMwin A * (schL A * (schS0 A - 1) - schEtot A) > (schL A - 1) * (schL A - 2) * (A - 1) * schDelta A`! -/
theorem final_contradiction_A_ge_7 (A : Nat) (hA : 7 ≤ A) :
    (schL A - 1) * (schL A - 2) * (A - 1) * schDelta A <
    2 * schMwin A * (schL A * (schS0 A - 1) - schEtot A) := by
  let k := A - 7
  have hAk : A = k + 7 := by omega
  -- First lower bound `F := schL A * (schS0 A - 1) - schEtot A` by `3 * A^3 - 6 * A^2 - 6 * A - 1`
  have hF_lb : 3 * A * A * A - 6 * A * A - 6 * A - 1 ≤ schL A * (schS0 A - 1) - schEtot A := by
    have hA3 : A ^ 3 = A * A * A := by simp [Nat.pow_succ, Nat.mul_assoc]
    have h1 : 2 * ((A - 1) / 2) ≤ A - 1 := by omega
    have h2 : 2 * ((A + 2) / 2) ≤ A + 2 := by omega
    have hm1 : 2 * A * ((A - 1) / 2) ≤ A * (A - 1) := by
      calc 2 * A * ((A - 1) / 2) = A * (2 * ((A - 1) / 2)) := by ac_rfl
        _ ≤ A * (A - 1) := Nat.mul_le_mul_left A h1
    have hm2 : 2 * A * ((A + 2) / 2) ≤ A * (A + 2) := by
      calc 2 * A * ((A + 2) / 2) = A * (2 * ((A + 2) / 2)) := by ac_rfl
        _ ≤ A * (A + 2) := Nat.mul_le_mul_left A h2
    have hm3 : (2 * A - 1) * (A * A) = 2 * (A * A * A) - A * A := by
      have h2A : 2 * A = (2 * A - 1) + 1 := by omega
      have hstep : 2 * A * (A * A) = (2 * A - 1) * (A * A) + A * A := by
        calc 2 * A * (A * A) = ((2 * A - 1) + 1) * (A * A) := congrArg (· * (A * A)) h2A
          _ = (2 * A - 1) * (A * A) + A * A := by rw [Nat.add_mul, Nat.one_mul]
      have hmul : 2 * A * (A * A) = 2 * (A * A * A) := by ac_rfl
      omega
    have hm4 : A * (A - 1) = A * A - A := by
      have hA1 : A = (A - 1) + 1 := by omega
      have hstep : A * A = A * (A - 1) + A := by
        calc A * A = A * ((A - 1) + 1) := congrArg (A * ·) hA1
          _ = A * (A - 1) + A := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hm5 : A * (A + 2) = A * A + 2 * A := by rw [Nat.mul_add, Nat.mul_comm A 2]
    have hA2_ge : 7 * A ≤ A * A := Nat.mul_le_mul_right A hA
    have hA3_ge : 7 * (A * A) ≤ A * A * A := by
      rw [Nat.mul_comm (A * A) A]; exact Nat.mul_le_mul_right (A * A) hA
    have h5A2 : 5 * A * A = 5 * (A * A) := Nat.mul_assoc 5 A A
    have h3A3 : 3 * A * A * A = 3 * (A * A * A) := by ac_rfl
    have h6A2 : 6 * A * A = 6 * (A * A) := Nat.mul_assoc 6 A A
    have hEtot_ub : schEtot A ≤ 3 * (A * A * A) + 6 * (A * A) + 4 * A + 1 := by
      unfold schEtot
      rw [hA3, hm3, h5A2]
      omega
    have hLs0 : schL A * (schS0 A - 1) = 6 * (A * A * A) - 2 * A := by
      unfold schL schS0
      have h3A2 : 3 * A * A = 3 * (A * A) := Nat.mul_assoc 3 A A
      have h1' : 3 * A * A = (3 * A * A - 1) + 1 := by rw [h3A2]; omega
      have h2' : 2 * A * (3 * A * A) = 2 * A * (3 * A * A - 1) + 2 * A := by
        calc 2 * A * (3 * A * A) = 2 * A * ((3 * A * A - 1) + 1) := congrArg ((2 * A) * ·) h1'
          _ = 2 * A * (3 * A * A - 1) + 2 * A := by rw [Nat.mul_add, Nat.mul_one]
      have h3' : 2 * A * (3 * A * A) = 6 * (A * A * A) := by
        rw [show (6 : Nat) = 2 * 3 by decide]; ac_rfl
      omega
    rw [hLs0, h3A3, h6A2]; omega
  -- Now prove the strict polynomial inequality in `k = A - 7` (all 6 coefficients strictly positive!)
  have hpoly :
      (schL A - 1) * (schL A - 2) * (A - 1) * schDelta A <
      2 * schMwin A * (3 * A * A * A - 6 * A * A - 6 * A - 1) := by
    -- Express every factor in terms of `k` where `A = k + 7`!
    have hM_k : schMwin A = k * k + 12 * k + 37 := by
      unfold schMwin; rw [hAk]
      have : (k + 7) * (k + 7) = k * k + 14 * k + 49 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    have hF_k : 3 * A * A * A - 6 * A * A - 6 * A - 1 = 3 * (k * k * k) + 57 * (k * k) + 351 * k + 692 := by
      rw [hAk]
      have h2 : (k + 7) * (k + 7) = k * k + 14 * k + 49 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3 : (k + 7) * (k + 7) * (k + 7) = k * k * k + 21 * (k * k) + 147 * k + 343 := by
        rw [h2, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have ha : k * k * 7 = 7 * (k * k) := Nat.mul_comm _ _
        have hb : 14 * k * k = 14 * (k * k) := Nat.mul_assoc 14 k k
        have hc : 14 * k * 7 = 98 * k := by ac_rfl
        have hd : 49 * k = 49 * k := rfl
        rw [ha, hb, hc]; omega
      have h3a : 3 * (k + 7) * (k + 7) * (k + 7) = 3 * ((k + 7) * (k + 7) * (k + 7)) := by ac_rfl
      have h2a : 6 * (k + 7) * (k + 7) = 6 * ((k + 7) * (k + 7)) := by ac_rfl
      rw [h3a, h2a, h3, h2]; omega
    have hpoly23 : ∀ a2 a1 a0 b3 b2 b1 b0 : Nat,
        (a2 * k ^ 2 + a1 * k + a0) * (b3 * k ^ 3 + b2 * k ^ 2 + b1 * k + b0) =
        (a2 * b3) * k ^ 5 + (a2 * b2 + a1 * b3) * k ^ 4 + (a2 * b1 + a1 * b2 + a0 * b3) * k ^ 3 +
        (a2 * b0 + a1 * b1 + a0 * b2) * k ^ 2 + (a1 * b0 + a0 * b1) * k + a0 * b0 := by
      intro a2 a1 a0 b3 b2 b1 b0
      have hk2 : k ^ 2 = k * k := by simp [Nat.pow_succ]
      have hk3 : k ^ 3 = k ^ 2 * k := Nat.pow_succ k 2
      have hk4 : k ^ 4 = k ^ 2 * k ^ 2 := by rw [← Nat.pow_add]
      have hk5 : k ^ 5 = k ^ 2 * k ^ 3 := by rw [← Nat.pow_add]
      have h1 : (a2 * k ^ 2) * (b3 * k ^ 3) = (a2 * b3) * k ^ 5 := by rw [hk5]; ac_rfl
      have h2 : (a2 * k ^ 2) * (b2 * k ^ 2) = (a2 * b2) * k ^ 4 := by rw [hk4]; ac_rfl
      have h3 : (a2 * k ^ 2) * (b1 * k) = (a2 * b1) * k ^ 3 := by rw [hk3]; ac_rfl
      have h4 : (a2 * k ^ 2) * b0 = (a2 * b0) * k ^ 2 := by ac_rfl
      have h5 : (a1 * k) * (b3 * k ^ 3) = (a1 * b3) * k ^ 4 := by
        have : k ^ 4 = k * k ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [this]; ac_rfl
      have h6 : (a1 * k) * (b2 * k ^ 2) = (a1 * b2) * k ^ 3 := by
        have : k ^ 3 = k * k ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [this]; ac_rfl
      have h7 : (a1 * k) * (b1 * k) = (a1 * b1) * k ^ 2 := by rw [hk2]; ac_rfl
      have h8 : (a1 * k) * b0 = (a1 * b0) * k := by ac_rfl
      have h9 : a0 * (b3 * k ^ 3) = (a0 * b3) * k ^ 3 := by ac_rfl
      have h10 : a0 * (b2 * k ^ 2) = (a0 * b2) * k ^ 2 := by ac_rfl
      have h11 : a0 * (b1 * k) = (a0 * b1) * k := by ac_rfl
      simp only [Nat.add_mul, Nat.mul_add, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      omega
    have hk2 : k * k = k ^ 2 := by simp [Nat.pow_succ]
    have hk3 : k * k * k = k ^ 3 := by simp [Nat.pow_succ]
    have hL_eq : 2 * schMwin A * (3 * A * A * A - 6 * A * A - 6 * A - 1) =
        (2 * k ^ 2 + 24 * k + 74) * (3 * k ^ 3 + 57 * k ^ 2 + 351 * k + 692) := by
      rw [hM_k, hF_k]
      have h1 : 2 * (k * k + 12 * k + 37) = 2 * k ^ 2 + 24 * k + 74 := by rw [hk2]; omega
      have h2 : 3 * (k * k * k) + 57 * (k * k) + 351 * k + 692 = 3 * k ^ 3 + 57 * k ^ 2 + 351 * k + 692 := by
        rw [hk3, hk2]
      rw [h1, h2]
    have hR_eq : (schL A - 1) * (schL A - 2) * (A - 1) * schDelta A =
        (4 * k ^ 2 + 50 * k + 156) * (1 * k ^ 3 + 20 * k ^ 2 + 133 * k + 294) := by
      unfold schL schDelta; rw [hAk]
      have h1 : (2 * (k + 7) - 1) * (2 * (k + 7) - 2) = 4 * k ^ 2 + 50 * k + 156 := by
        have ha : 2 * (k + 7) - 1 = 2 * k + 13 := by omega
        have hb : 2 * (k + 7) - 2 = 2 * k + 12 := by omega
        rw [ha, hb, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
        rw [this, hk2]; omega
      have h2 : (k + 7 - 1) * ((k + 7) * (k + 7)) = 1 * k ^ 3 + 20 * k ^ 2 + 133 * k + 294 := by
        have ha : k + 7 - 1 = k + 6 := by omega
        have hb : (k + 7) * (k + 7) = k * k + 14 * k + 49 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [ha, hb, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have hc : k * (k * k) = k ^ 3 := by rw [← hk3]; ac_rfl
        have hd : k * (14 * k) = 14 * k ^ 2 := by rw [← hk2]; ac_rfl
        rw [hc, hd, hk2]; omega
      calc (2 * (k + 7) - 1) * (2 * (k + 7) - 2) * (k + 7 - 1) * ((k + 7) * (k + 7))
          = ((2 * (k + 7) - 1) * (2 * (k + 7) - 2)) * ((k + 7 - 1) * ((k + 7) * (k + 7))) := by ac_rfl
        _ = (4 * k ^ 2 + 50 * k + 156) * (1 * k ^ 3 + 20 * k ^ 2 + 133 * k + 294) := by rw [h1, h2]
    rw [hL_eq, hR_eq, hpoly23, hpoly23]
    omega
  exact Nat.lt_of_lt_of_le hpoly (Nat.mul_le_mul_left _ hF_lb)

/-- End-to-end pure-kernel Lean 4 theorem (`c < n * 2 ^ (6 * A ^ 2)` for ALL `n >= 2`):
    For every integer `n >= 2`, every `A >= 1` with `2 * n <= 2 ^ (A ^ 3)`, and every
    characteristic-free content-graded alternating Lie ring `L : GradedLieRing d` with
    per-generator active output budgets `|H_b| <= n`, every nonzero full-support left-normed
    word satisfies
      `word.length < n * 2 ^ (6 * A ^ 2)`. -/
theorem subexp_two_thirds_lie {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hn : 2 ≤ n) (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    word.length < n * 2 ^ (6 * A ^ 2) := by
  by_cases hlt : word.length < n * 2 ^ (6 * A ^ 2)
  · exact hlt
  · exfalso
    have hbig : n * 2 ^ (6 * A ^ 2) ≤ word.length := by omega
    have hquad : word.length ≤ n * n := quad_lie_bound L n hn hRank word hall hnz
    have hA7 : 7 ≤ A := force_A_ge_7 hn h2n hquad hbig
    -- Deduce `d < n` (since `2 * n < n * 2^(6 * A^2) <= word.length`)
    have hlong : 2 * n < word.length := by
      have hpow : 4 ≤ 2 ^ (6 * A ^ 2) := by
        have h1 : 2 ^ 2 ≤ 2 ^ (6 * A ^ 2) := Nat.pow_le_pow_right (by decide) (by
          have : 7 * 7 ≤ A * A := Nat.mul_le_mul hA7 hA7
          have hsq : A ^ 2 = A * A := by simp [Nat.pow_succ]
          omega)
        simpa using h1
      have : 4 * n ≤ n * 2 ^ (6 * A ^ 2) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left n hpow
      omega
    have ⟨_, hdn_lt⟩ := content_gives_d_lt_n L n (by omega) hRank word hall hnz hlong
    have hdn : d ≤ n := Nat.le_of_lt hdn_lt
    have hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb := by
      intro b
      obtain ⟨Hb, hlen, hcov⟩ := hRank b
      refine ⟨Hb.map cDeg, by simpa using hlen, ?_⟩
      intro deg ⟨α, hact, hdeg⟩
      exact List.mem_map.mpr ⟨α, hcov α hact, hdeg⟩
    -- Build initial `StageState` `st0` of weight `c = word.length`
    cases hword : word with
    | nil => rw [hword] at hnz; exact absurd rfl hnz
    | cons a0 as0 =>
      let st0 : StageState L :=
        ⟨LinearCtx.id L, a0, as0, by rw [evalWord_combFrom, ← hword]; exact hnz⟩
      have hst0_k : st0.k = word.length := by simp [st0, StageState.k, hword]; omega
      let u := schU A
      let s0 := schS0 A
      let Lw := schL A
      let Mwin := schMwin A
      let Delta := schDelta A
      let Etot := schEtot A
      let F := Lw * (s0 - 1) - Etot
      have hbud0 : u * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st0.k := by
        rw [hst0_k]
        exact Nat.le_trans (slot_fit_A_ge_7 A n hA7 hn) hbig
      have hA2_ge : 49 ≤ A * A := Nat.mul_le_mul hA7 hA7
      have h2A_le_A2 : 2 * A ≤ A * A := by
        have : 7 * A ≤ A * A := Nat.mul_le_mul_right A hA7; omega
      have h3A2 : 3 * A * A = 3 * (A * A) := Nat.mul_assoc 3 A A
      have h4A2 : 4 * A * A = 4 * (A * A) := Nat.mul_assoc 4 A A
      have hMwin_pos : 1 ≤ Mwin := by dsimp only [Mwin, schMwin]; omega
      have hLw_ge2 : 2 ≤ Lw := by dsimp only [Lw, schL]; omega
      have hs0_ge1 : 1 ≤ s0 := by dsimp only [s0, schS0]; rw [h3A2]; omega
      -- Full path space `allPaths := idxSpace (schD n) 1 u`
      let allPaths := idxSpace (schD n) 1 u
      let pathWalk (v : List Nat) (hv : v ∈ allPaths) :=
        runWalk L A n hDegRank hA h2n 1 u st0 v (by omega) (by omega) hv hbud0
      -- Define `badAt r v`: window `r < Mwin` (starting at `j = s0 + r`, length `Lw`) has `profGapSum < F`!
      let winBins (r : Nat) (v : List Nat) : List Nat :=
        if hv : v ∈ allPaths then ((pathWalk v hv).bins.drop (s0 + r - 1)).take Lw else []
      let badAt (r : Nat) (v : List Nat) : Bool :=
        decide (profGapSum Delta (winBins r v) < F)
      -- For every fixed window `r < Mwin`, prove `2 * Mwin * (allPaths.filter (badAt r)).length < allPaths.length`!
      have hbad_win : ∀ r < Mwin,
          2 * Mwin * (allPaths.filter (badAt r)).length < allPaths.length := by
        intro r hr
        let j := s0 + r
        let l1 := j - 1
        let l2 := Lw
        let l3 := u - (l1 + l2)
        have hsum_len : l1 + l2 + l3 = u := by
          dsimp only [l1, l2, l3, j, s0, Lw, u, schS0, schL, schU, Mwin, schMwin] at hr ⊢
          rw [h3A2, h4A2]; omega
        have hj1 : 1 ≤ j := by dsimp only [j]; omega
        have hju : j + l2 ≤ u + 1 := by
          dsimp only [j, l2, s0, Lw, u, schS0, schL, schU, Mwin, schMwin] at hr ⊢
          rw [h3A2, h4A2]; omega
        -- Define prefix-window predicate `pred12 (p12)` on `l1 + l2` steps
        have hbud12 : (l1 + l2) * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st0.k := by
          have : l1 + l2 ≤ u := by omega
          have := Nat.mul_le_mul_right (schP A n 1 1 + 2 * n) this
          omega
        let pred12 (p12 : List Nat) : Bool :=
          if hp12 : p12 ∈ idxSpace (schD n) 1 (l1 + l2) then
            let wk12 := runWalk L A n hDegRank hA h2n 1 (l1 + l2) st0 p12 (by omega) (by omega) hp12 hbud12
            decide (profGapSum Delta (wk12.bins.drop l1) < F)
          else false
        -- `badAt r v = pred12 (v.take (l1 + l2))` for every `v ∈ allPaths`!
        have hbad_eq : ∀ v ∈ allPaths, badAt r v = pred12 (v.take (l1 + l2)) := by
          intro v hv
          have hv_sp := (idxSpace_spec (schD n) 1 u v).mp hv
          have htk_mem : v.take (l1 + l2) ∈ idxSpace (schD n) 1 (l1 + l2) := by
            rw [idxSpace_spec]
            refine ⟨by simp [List.length_take, hv_sp.1]; omega, fun t ht => ?_⟩
            rw [List.getElem_take]; exact hv_sp.2 t (by simp [List.length_take] at ht; omega)
          have hdr_mem : v.drop (l1 + l2) ∈ idxSpace (schD n) (1 + (l1 + l2)) l3 := by
            rw [idxSpace_spec]
            refine ⟨by simp [List.length_drop, hv_sp.1]; omega, fun t ht => ?_⟩
            rw [List.getElem_drop]
            have hadd : 1 + (l1 + l2) + t = 1 + ((l1 + l2) + t) := by omega
            rw [hadd]; exact hv_sp.2 ((l1 + l2) + t) (by simp [List.length_drop] at ht; omega)
          have hcat : v.take (l1 + l2) ++ v.drop (l1 + l2) = v := List.take_append_drop _ v
          have hv_cast : v.take (l1 + l2) ++ v.drop (l1 + l2) ∈ idxSpace (schD n) 1 (l1 + l2 + l3) := by
            rw [hcat, hsum_len]; exact hv
          have hbud_cast : (l1 + l2 + l3) * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st0.k := by
            rw [hsum_len]; exact hbud0
          obtain ⟨hbud1', _, hbins_cat, _⟩ :=
            runWalk_append L A n hDegRank hA h2n 1 (l1 + l2) l3 st0
              (v.take (l1 + l2)) (v.drop (l1 + l2)) (by omega) (by omega) htk_mem hdr_mem hv_cast hbud_cast
          -- `winBins r v = wk12.bins.drop l1`!
          have hbins_eq : winBins r v =
              (runWalk L A n hDegRank hA h2n 1 (l1 + l2) st0 (v.take (l1 + l2)) (by omega) (by omega) htk_mem hbud12).bins.drop l1 := by
            simp only [winBins, hv, ↓reduceDIte]
            have hcast_bins : (pathWalk v hv).bins =
                (runWalk L A n hDegRank hA h2n 1 (l1 + l2 + l3) st0 (v.take (l1 + l2) ++ v.drop (l1 + l2))
                  (by omega) (by omega) hv_cast hbud_cast).bins := by
              have hgen : ∀ (k : Nat) (hk : k = u) (w : List Nat) (hw : w = v)
                  (hu : 1 + k ≤ schU A + 1) (hm : w ∈ idxSpace (schD n) 1 k)
                  (hb : k * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st0.k),
                  (pathWalk v hv).bins = (runWalk L A n hDegRank hA h2n 1 k st0 w (by omega) hu hm hb).bins := by
                intro k hk w hw; subst hk; subst hw; intros; rfl
              exact hgen (l1 + l2 + l3) hsum_len _ hcat (by omega) hv_cast hbud_cast
            rw [hcast_bins, hbins_cat]
            have hlen12 : (runWalk L A n hDegRank hA h2n 1 (l1 + l2) st0 (v.take (l1 + l2))
                (by omega) (by omega) htk_mem hbud1').bins.length = l1 + l2 :=
              (runWalk L A n hDegRank hA h2n 1 (l1 + l2) st0 (v.take (l1 + l2))
                (by omega) (by omega) htk_mem hbud1').hbin_len
            have hl1_eq : s0 + r - 1 = l1 := rfl
            rw [hl1_eq, List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp [List.length_drop, hlen12]; exact Nat.le_refl _),
                list_take_eq_self _ l2 (by simp [List.length_drop, hlen12])]
          simp only [badAt, pred12, htk_mem, ↓reduceDIte, hbins_eq]
        -- Bound middle fibers for every prefix `p1 ∈ idxSpace (schD n) 1 l1`!
        let Bmid := A ^ l2 * (n ^ l2 * l2 * schH A n * (l2 + 1) ^ l2 *
          2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + (F - 1)))
        -- Actually even cleaner: use `F` strictly: if `profGapSum < F` then `2^profGapSum * 2 <= 2^F`, so
        -- `2 * Mwin * B_each < prodD (schD n) j l2`!
        -- Prove `2 * Mwin * ((idxSpace (schD n) j l2).filter (fun p2 => pred12 (p1 ++ p2))).length < prodD (schD n) j l2`!
        have hmid_strict : ∀ p1 ∈ idxSpace (schD n) 1 l1,
            2 * Mwin * ((idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)).length <
            prodD (schD n) (1 + l1) l2 := by
          intro p1 hp1
          have h1l1 : 1 + l1 = j := by dsimp only [l1]; omega
          have hbud1 : l1 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ st0.k := by
            have : l1 ≤ u := by omega
            have := Nat.mul_le_mul_right (schP A n 1 1 + 2 * n) this
            omega
          let r1 := runWalk L A n hDegRank hA h2n 1 l1 st0 p1 (by omega) (by omega) hp1 hbud1
          have hbud2 : l2 * (schP A n 1 1 + 2 * n) + schP A n 1 1 + 2 ≤ r1.endSt.k := by
            have hsum1 := r1.chain.sum_wList
            rw [r1.hend_eq] at hsum1
            have hw_sum : r1.chain.wList.sum ≤ l1 * (schP A n 1 1 + 2 * n) := by
              have hgen : ∀ (l : List Nat) (B : Nat), (∀ i (hi : i < l.length), l[i]'hi ≤ B) → l.sum ≤ l.length * B := by
                intro l B hB
                induction l with
                | nil => simp
                | cons a as ih =>
                  have h0 : a ≤ B := hB 0 (Nat.zero_lt_succ _)
                  have ht := ih (fun i hi => hB (i + 1) (Nat.succ_lt_succ hi))
                  simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
              have hlw : r1.chain.wList.length = l1 := by rw [r1.chain.wList_length, r1.hin_len]
              calc r1.chain.wList.sum
                  ≤ r1.chain.wList.length * (schP A n 1 1 + 2 * n) :=
                    hgen _ _ (fun idx hidx => by have := r1.hstep_bounds idx (by omega); omega)
                _ = l1 * (schP A n 1 1 + 2 * n) := by rw [hlw]
            rw [Nat.add_mul] at hbud12; omega
          let badMids := (idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)
          -- Tag each `p2 ∈ badMids` by its profile `prof ∈ allTuples A l2`!
          let profOf (p2 : List Nat) : List Nat :=
            if hp2 : p2 ∈ idxSpace (schD n) (1 + l1) l2 then
              (runWalk L A n hDegRank hA h2n j l2 r1.endSt p2 hj1 hju (by rw [← h1l1]; exact hp2) hbud2).bins
            else []
          have hprof_cov : ∀ p2 ∈ badMids, profOf p2 ∈ allTuples A l2 := by
            intro p2 hp2
            have hp2_sp := (List.mem_filter.mp hp2).1
            simp only [profOf, hp2_sp, ↓reduceDIte]
            let r2 := runWalk L A n hDegRank hA h2n j l2 r1.endSt p2 hj1 hju (by rw [← h1l1]; exact hp2_sp) hbud2
            exact mem_allTuples A l2 r2.bins r2.hbin_len r2.hbins_rng
          -- Every `p2 ∈ badMids` has `profGapSum Delta (profOf p2) < F`!
          have hbad_gap : ∀ p2 ∈ badMids, profGapSum Delta (profOf p2) < F := by
            intro p2 hp2
            have ⟨hp2_sp, hpr⟩ := List.mem_filter.mp hp2
            have hp12_sp : p1 ++ p2 ∈ idxSpace (schD n) 1 (l1 + l2) := by
              rw [idxSpace_spec]
              have h1 := (idxSpace_spec _ _ _ _).mp hp1
              have h2 := (idxSpace_spec _ _ _ _).mp hp2_sp
              refine ⟨by simp [h1.1, h2.1], fun t ht => ?_⟩
              by_cases htl : t < l1
              · rw [List.getElem_append_left (by omega)]; exact h1.2 t (by omega)
              · rw [List.getElem_append_right (by omega)]
                have hsub : t - p1.length < p2.length := by simp at ht; omega
                have hadd : 1 + t = 1 + l1 + (t - p1.length) := by omega
                rw [hadd]; exact h2.2 (t - p1.length) hsub
            obtain ⟨_, _, hbins_cat, _⟩ :=
              runWalk_append L A n hDegRank hA h2n 1 l1 l2 st0 p1 p2 (by omega) (by omega) hp1 hp2_sp hp12_sp hbud12
            simp only [pred12, hp12_sp, ↓reduceDIte, decide_eq_true_eq] at hpr
            rw [hbins_cat, list_drop_append_eq _ _ l1 r1.hbin_len] at hpr
            have heq_bins : profOf p2 =
                (runWalk L A n hDegRank hA h2n (1 + l1) l2 r1.endSt p2 (by omega) (by omega) hp2_sp hbud2).bins := by
              simp only [profOf, hp2_sp, ↓reduceDIte]
              have hgen : ∀ (j' : Nat) (hj' : j' = 1 + l1) (hj'1 : 1 ≤ j') (hj'u : j' + l2 ≤ schU A + 1)
                  (hp2' : p2 ∈ idxSpace (schD n) j' l2),
                  (runWalk L A n hDegRank hA h2n j' l2 r1.endSt p2 hj'1 hj'u hp2' hbud2).bins =
                  (runWalk L A n hDegRank hA h2n (1 + l1) l2 r1.endSt p2 (by omega) (by omega) hp2_sp hbud2).bins := by
                intro j' hj'; subst hj'; intros; rfl
              exact hgen j h1l1.symm hj1 hju (by rw [← h1l1]; exact hp2_sp)
            rw [heq_bins]; exact hpr
          -- Bound each profile fiber `badMids.filter (fun p2 => profOf p2 = prof)`!
          let Bprof := n ^ l2 * l2 * schH A n * (l2 + 1) ^ l2 *
            2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + F)
          have hprof_fib : ∀ prof ∈ allTuples A l2,
              2 * (badMids.filter (fun p2 => decide (profOf p2 = prof))).length ≤ Bprof := by
            intro prof _
            cases hfib : badMids.filter (fun p2 => decide (profOf p2 = prof)) with
            | nil => simp
            | cons p0 ps0 =>
              have hp0_fib : p0 ∈ badMids.filter (fun p2 => decide (profOf p2 = prof)) := by rw [hfib]; simp
              have ⟨hp0_bad, hp0_prof⟩ := List.mem_filter.mp hp0_fib
              have hp0_sp := (List.mem_filter.mp hp0_bad).1
              have hprof_eq : profOf p0 = prof := of_decide_eq_true hp0_prof
              have hgap_lt : profGapSum Delta prof < F := by rw [← hprof_eq]; exact hbad_gap p0 hp0_bad
              let r2_0 := runWalk L A n hDegRank hA h2n j l2 r1.endSt p0 hj1 hju (by rw [← h1l1]; exact hp0_sp) hbud2
              have hprof_r2 : r2_0.bins = prof := by simpa [profOf, hp0_sp] using hprof_eq
              have hprof_len : prof.length = l2 := by rw [← hprof_r2]; exact r2_0.hbin_len
              have hprof_rng : ∀ b ∈ prof, 1 ≤ b ∧ b ≤ A := by rw [← hprof_r2]; exact r2_0.hbins_rng
              have hprof_mono : ∀ idx (h1 : idx + 1 < prof.length), prof[idx]'(by omega) ≤ prof[idx + 1]'h1 := by
                rw [← hprof_r2]; exact r2_0.hbins_mono
              have hdec := decode_window_profile L A n hDegRank hA h2n hdn (by omega) j l2 hj1 (by omega) hju
                r1.endSt hbud2 prof hprof_len hprof_rng hprof_mono
              -- Our fiber is a subset of `mids` from `decode_window_profile`!
              have hsub : (badMids.filter (fun p2 => decide (profOf p2 = prof))).length ≤
                  ((idxSpace (schD n) j l2).filter fun mid =>
                    if hmid : mid ∈ idxSpace (schD n) j l2 then
                      decide ((runWalk L A n hDegRank hA h2n j l2 r1.endSt mid hj1 hju hmid hbud2).bins = prof)
                    else false).length := by
                apply nodup_le_of_subset _ _ (nodup_filter _ (nodup_filter _ (idxSpace_nodup _ _ _)))
                intro m hm
                have ⟨hm_bad, hm_pr⟩ := List.mem_filter.mp hm
                have hm_sp := (List.mem_filter.mp hm_bad).1
                have hm_j : m ∈ idxSpace (schD n) j l2 := by rw [← h1l1]; exact hm_sp
                refine List.mem_filter.mpr ⟨hm_j, ?_⟩
                simp only [hm_j, ↓reduceDIte]
                have h1 := of_decide_eq_true hm_pr
                simp only [profOf, hm_sp, ↓reduceDIte] at h1
                exact decide_eq_true h1
              have hle1 : (badMids.filter (fun p2 => decide (profOf p2 = prof))).length ≤
                  n ^ l2 * l2 * schH A n * (l2 + 1) ^ l2 *
                  2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + profGapSum Delta prof) :=
                Nat.le_trans hsub hdec
              have hpow_step : 2 * 2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + profGapSum Delta prof) ≤
                  2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + F) := by
                rw [← Nat.mul_comm (2 ^ _), ← Nat.pow_succ]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              rw [← hfib]
              calc 2 * (badMids.filter (fun p2 => decide (profOf p2 = prof))).length
                  ≤ 2 * (n ^ l2 * l2 * schH A n * (l2 + 1) ^ l2 *
                      2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + profGapSum Delta prof)) :=
                    Nat.mul_le_mul_left 2 hle1
                _ = (n ^ l2 * l2 * schH A n * (l2 + 1) ^ l2) *
                      (2 * 2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + profGapSum Delta prof)) := by ac_rfl
                _ ≤ Bprof := Nat.mul_le_mul_left _ hpow_step
          -- Sum over all `prof ∈ allTuples A l2` (length `A^l2`): `2 * badMids.length <= A^l2 * Bprof`!
          have hsum_bad : 2 * badMids.length ≤ (allTuples A l2).length * Bprof := by
            have hsum_tag : ∀ (ts : List (List Nat)) (xs : List (List Nat)),
                (∀ x ∈ xs, profOf x ∈ ts) →
                (∀ t ∈ ts, 2 * (xs.filter (fun x => decide (profOf x = t))).length ≤ Bprof) →
                2 * xs.length ≤ ts.length * Bprof := by
              intro ts
              induction ts with
              | nil =>
                intro xs hcov _
                cases xs with
                | nil => simp
                | cons x _ => exact absurd (hcov x (by simp)) (by simp)
              | cons t0 ts ih_ts =>
                intro xs hcov hfb
                let xs1 := xs.filter (fun x => decide (profOf x = t0))
                let xs2 := xs.filter (fun x => !decide (profOf x = t0))
                have hsp : xs.length = xs1.length + xs2.length :=
                  list_filter_split_len xs (fun x => decide (profOf x = t0))
                have h1 : 2 * xs1.length ≤ Bprof := hfb t0 (by simp)
                have h2 : 2 * xs2.length ≤ ts.length * Bprof := by
                  apply ih_ts xs2
                  · intro x hx
                    have ⟨hxxs, hne⟩ := List.mem_filter.mp hx
                    rcases List.mem_cons.mp (hcov x hxxs) with heq | hmem
                    · simp [heq] at hne
                    · exact hmem
                  · intro t ht
                    have hsub : (xs2.filter (fun x => decide (profOf x = t))).length ≤
                        (xs.filter (fun x => decide (profOf x = t))).length :=
                      list_filter_filter_le xs _ _
                    exact Nat.le_trans (Nat.mul_le_mul_left 2 hsub) (hfb t (by simp [ht]))
                rw [hsp, Nat.mul_add, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
            exact hsum_tag (allTuples A l2) badMids hprof_cov hprof_fib
          rw [allTuples_length] at hsum_bad
          -- Compare `Mwin * (2 * badMids.length)` against `prodD (schD n) (1 + l1) l2`!
          -- Wait: we actually want `2 * Mwin * badMids.length < prodD (schD n) j l2`!
          -- Notice `2 * badMids.length <= A^l2 * Bprof` gives `2 * Mwin * badMids.length <= Mwin * A^l2 * Bprof`
          -- AND `2 * Mwin * A^l2 * l2 * H * (l2+1)^l2 * 2^((l2-1)*Delta) <= 2^Etot`!
          -- So `2 * (2 * Mwin * badMids.length) <= 2 * Mwin * A^l2 * Bprof <= n^l2 * 2^(l2*(l2-1)/2 + Etot + F) <= prodD`!
          -- Therefore `2 * Mwin * badMids.length < prodD` since `prodD > 0`!!
          have hcoeff := window_coeff_le_pow2 A n hA7 h2n
          have h2_le_prod : 2 * (2 * Mwin * badMids.length) ≤ prodD (schD n) (1 + l1) l2 := by
            rw [h1l1, prodD_schD n j l2 hj1]
            have hF_add : Etot + F ≤ l2 * (j - 1) := by
              have hcontr := final_contradiction_A_ge_7 A hA7
              have hF_pos : 0 < Lw * (s0 - 1) - Etot := by
                by_cases h0 : Lw * (s0 - 1) - Etot = 0
                · rw [h0, Nat.mul_zero] at hcontr; omega
                · omega
              have hEtot_le : Etot ≤ Lw * (s0 - 1) := by omega
              have hjs : s0 - 1 ≤ j - 1 := by dsimp only [j]; omega
              have hjmul : Lw * (s0 - 1) ≤ Lw * (j - 1) := Nat.mul_le_mul_left Lw hjs
              dsimp only [F, l2]; omega
            calc 2 * (2 * Mwin * badMids.length)
                = 2 * Mwin * (2 * badMids.length) := by ac_rfl
              _ ≤ 2 * Mwin * (A ^ l2 * Bprof) := Nat.mul_le_mul_left _ hsum_bad
              _ = (2 * Mwin * A ^ l2 * l2 * schH A n * (l2 + 1) ^ l2 * 2 ^ ((l2 - 1) * Delta)) *
                    (n ^ l2 * 2 ^ (l2 * (l2 - 1) / 2) * 2 ^ F) := by
                    dsimp only [Bprof]; rw [Nat.pow_add, Nat.pow_add]; ac_rfl
              _ ≤ 2 ^ Etot * (n ^ l2 * 2 ^ (l2 * (l2 - 1) / 2) * 2 ^ F) :=
                    Nat.mul_le_mul_right _ hcoeff
              _ = n ^ l2 * 2 ^ ((Etot + F) + l2 * (l2 - 1) / 2) := by
                    rw [Nat.pow_add, Nat.pow_add]; ac_rfl
              _ ≤ n ^ l2 * 2 ^ (l2 * (j - 1) + l2 * (l2 - 1) / 2) :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          have hprod_pos : 0 < prodD (schD n) (1 + l1) l2 := by
            rw [h1l1, prodD_schD n j l2 hj1]
            exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
          change 2 * Mwin * badMids.length < prodD (schD n) (1 + l1) l2
          omega
        -- Lift `hmid_strict` from `l2` to full `allPaths` (`l1 + l2 + l3 = u`)!
        have hlift : 2 * Mwin * ((idxSpace (schD n) 1 (l1 + l2 + l3)).filter fun v => pred12 (v.take (l1 + l2))).length <
            prodD (schD n) 1 (l1 + l2 + l3) := by
          -- Use `filter_idxSpace_split` twice so strictness is preserved cleanly!
          have hsp1 := filter_idxSpace_split (schD n) 1 (l1 + l2) l3 (fun v => pred12 (v.take (l1 + l2)))
          have hsp2 := filter_idxSpace_split (schD n) 1 l1 l2 pred12
          -- Express LHS as `((idxSpace 1 l1).map (fun p1 => ((idxSpace (1+l1) l2).filter ...).length)).sum * prodD ... l3`
          have hmul_l3 :
              ((idxSpace (schD n) 1 (l1 + l2 + l3)).filter fun v => pred12 (v.take (l1 + l2))).length =
              ((idxSpace (schD n) 1 (l1 + l2)).filter pred12).length * prodD (schD n) (1 + l1 + l2) l3 := by
            rw [hsp1]
            have htake : ∀ p12 ∈ idxSpace (schD n) 1 (l1 + l2),
                ((idxSpace (schD n) (1 + (l1 + l2)) l3).filter fun p3 => pred12 ((p12 ++ p3).take (l1 + l2))).length =
                if pred12 p12 then prodD (schD n) (1 + l1 + l2) l3 else 0 := by
              intro p12 hp12
              have hlen : p12.length = l1 + l2 := ((idxSpace_spec _ _ _ _).mp hp12).1
              have htk : ∀ p3, (p12 ++ p3).take (l1 + l2) = p12 := fun p3 => by
                rw [List.take_append_of_le_length (by omega), list_take_eq_self p12 (l1 + l2) hlen]
              have hadd : 1 + (l1 + l2) = 1 + l1 + l2 := by omega
              cases hpr : pred12 p12
              · simp [htk, hpr]
              · simp only [htk, hpr, hadd, ↓reduceIte]
                rw [List.filter_eq_self.mpr (fun _ _ => rfl), idxSpace_length]
            rw [List.map_congr_left htake]
            have hgen : ∀ (l : List (List Nat)),
                (l.map fun p12 => if pred12 p12 then prodD (schD n) (1 + l1 + l2) l3 else 0).sum =
                (l.filter pred12).length * prodD (schD n) (1 + l1 + l2) l3 := by
              intro l; induction l with
              | nil => simp
              | cons a as ih =>
                cases h : pred12 a
                · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
                · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ↓reduceIte, List.length_cons, Nat.succ_mul, ih]
                  omega
            exact hgen _
          rw [hmul_l3, hsp2, prodD_add, prodD_add]
          have hl1_pos : 0 < prodD (schD n) 1 l1 := by
            rw [prodD_schD n 1 l1 (by omega)]
            exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
          have hl3_pos : 0 < prodD (schD n) (1 + l1 + l2) l3 := by
            rw [prodD_schD n (1 + l1 + l2) l3 (by omega)]
            exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
          have hsum_strict :
              2 * Mwin * ((idxSpace (schD n) 1 l1).map fun p1 =>
                ((idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)).length).sum <
              prodD (schD n) 1 l1 * prodD (schD n) (1 + l1) l2 := by
            rw [← idxSpace_length (schD n) 1 l1]
            have hgen : ∀ (l : List (List Nat)) (f : List Nat → Nat) (B : Nat),
                l ≠ [] → (∀ a ∈ l, 2 * Mwin * f a < B) → 2 * Mwin * (l.map f).sum < l.length * B := by
              intro l f B hne hf
              induction l with
              | nil => exact absurd rfl hne
              | cons a as ih =>
                have ha := hf a (by simp)
                cases as with
                | nil => simp; exact ha
                | cons a2 as2 =>
                  have hrest := ih (by simp) (fun x hx => hf x (by simp [hx]))
                  rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.add_mul, Nat.one_mul]
                  omega
            apply hgen _ _ _ (by intro h; have := congrArg List.length h; rw [idxSpace_length] at this; simp at this; omega) hmid_strict
          have hmul_lt : (2 * Mwin * ((idxSpace (schD n) 1 l1).map fun p1 =>
              ((idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)).length).sum) *
              prodD (schD n) (1 + l1 + l2) l3 <
              (prodD (schD n) 1 l1 * prodD (schD n) (1 + l1) l2) * prodD (schD n) (1 + l1 + l2) l3 :=
            Nat.mul_lt_mul_of_pos_right hsum_strict hl3_pos
          have hadd : 1 + (l1 + l2) = 1 + l1 + l2 := by omega
          rw [hadd]
          simpa [Nat.mul_assoc] using hmul_lt
        -- Transfer `hlift` across `hsum_len : l1 + l2 + l3 = u` and `hbad_eq`!
        have hflt_eq : (allPaths.filter (badAt r)).length =
            ((idxSpace (schD n) 1 (l1 + l2 + l3)).filter fun v => pred12 (v.take (l1 + l2))).length := by
          have h1 : allPaths.filter (badAt r) = allPaths.filter (fun v => pred12 (v.take (l1 + l2))) := by
            have hgen : ∀ (l : List (List Nat)) (p q : List Nat → Bool),
                (∀ x ∈ l, p x = q x) → l.filter p = l.filter q := by
              intro l p q hpq
              induction l with
              | nil => simp
              | cons a as ih =>
                have h0 := hpq a (by simp)
                have ht := ih (fun x hx => hpq x (by simp [hx]))
                simp only [List.filter_cons, h0, ht]
            exact hgen allPaths _ _ hbad_eq
          rw [h1]; dsimp only [allPaths]; rw [hsum_len]
        rw [hflt_eq, show allPaths.length = prodD (schD n) 1 (l1 + l2 + l3) by
          dsimp only [allPaths]; rw [idxSpace_length, hsum_len]]
        exact hlift
      -- Union bound over all `r < Mwin`: there exists a path `v* ∈ allPaths` with `badAt r v* = false` for ALL `r < Mwin`!
      have hex_good : ∃ v ∈ allPaths, ∀ r < Mwin, badAt r v = false := by
        let badAny (v : List Nat) : Bool := (List.range Mwin).any (fun r => badAt r v)
        have hbadAny_le : (allPaths.filter badAny).length ≤
            ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum := by
          have hgen : ∀ (rs : List Nat),
              (allPaths.filter fun v => rs.any (fun r => badAt r v)).length ≤
              (rs.map fun r => (allPaths.filter (badAt r)).length).sum := by
            intro rs
            induction rs with
            | nil => simp
            | cons r rs ih =>
              simp only [List.any_cons, List.map_cons, List.sum_cons]
              exact Nat.le_trans (list_filter_or_le allPaths _ _) (Nat.add_le_add_left ih _)
          exact hgen (List.range Mwin)
        have hsum_lt : 2 * ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum < allPaths.length := by
          have hmul_sum : 2 * Mwin * ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum <
              Mwin * allPaths.length := by
            have hgen : ∀ (rs : List Nat), rs ≠ [] → (∀ r ∈ rs, 2 * Mwin * (allPaths.filter (badAt r)).length < allPaths.length) →
                2 * Mwin * (rs.map fun r => (allPaths.filter (badAt r)).length).sum < rs.length * allPaths.length := by
              intro rs hne hrs
              induction rs with
              | nil => exact absurd rfl hne
              | cons r rs ih =>
                have hr0 := hrs r (by simp)
                cases rs with
                | nil => simp; exact hr0
                | cons r2 rs2 =>
                  have ht := ih (by simp) (fun x hx => hrs x (by simp [hx]))
                  rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.add_mul, Nat.one_mul]
                  omega
            have hres := hgen (List.range Mwin)
              (by intro h; have := congrArg List.length h; simp at this; omega)
              (fun r hr => hbad_win r (List.mem_range.mp hr))
            simpa [List.length_range] using hres
          have h1 : Mwin * (2 * ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum) <
              Mwin * allPaths.length := by
            have heq : Mwin * (2 * ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum) =
                2 * Mwin * ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum := by ac_rfl
            rw [heq]; exact hmul_sum
          exact Nat.lt_of_mul_lt_mul_left h1
        have hlt_all : (allPaths.filter badAny).length < allPaths.length := by omega
        by_cases hex : ∃ v ∈ allPaths, badAny v = false
        · obtain ⟨v, hv, hgood⟩ := hex
          refine ⟨v, hv, fun r hr => ?_⟩
          by_cases hb : badAt r v = true
          · exfalso
            have : badAny v = true := List.any_eq_true.mpr ⟨r, List.mem_range.mpr hr, hb⟩
            rw [this] at hgood; exact Bool.noConfusion hgood
          · cases h : badAt r v
            · rfl
            · exact absurd h hb
        · exfalso
          have hall_true : allPaths.filter badAny = allPaths := by
            rw [List.filter_eq_self]
            intro v hv
            cases h : badAny v
            · exact absurd ⟨v, hv, h⟩ hex
            · rfl
          rw [hall_true] at hlt_all
          exact Nat.lt_irrefl _ hlt_all
      -- Extract the good path `v*` and apply `overlap_sum_le` + `final_contradiction_A_ge_7`!
      obtain ⟨vstar, hvstar, hgood_all⟩ := hex_good
      let wk := pathWalk vstar hvstar
      -- Extend `wk.bins` to a monotone function `x : Nat → Nat` (1-indexed via `wk.bins.getD (i - 1) A * Delta`)
      let x (i : Nat) : Nat :=
        if h : 1 ≤ i ∧ i ≤ u then wk.bins.getD (i - 1) 1 * Delta
        else if i = 0 then 0 else A * Delta
      have hx_mono : ∀ i, x i ≤ x (i + 1) := by
        intro i
        by_cases h0 : i = 0
        · subst h0; simp [x]
        · by_cases hiu : i + 1 ≤ u
          · have hi1 : 1 ≤ i := by omega
            have hiu1 : i ≤ u := by omega
            simp only [x, hi1, hiu1, hiu, Nat.le_add_left, and_self, ↓reduceDIte]
            have hlt1 : i - 1 < wk.bins.length := by rw [wk.hbin_len]; omega
            have hlt2 : i < wk.bins.length := by rw [wk.hbin_len]; omega
            have hg1 : wk.bins.getD (i - 1) 1 = wk.bins[i - 1]'hlt1 :=
              list_getD_eq_getElem wk.bins (i - 1) 1 hlt1
            have hg2 : wk.bins.getD i 1 = wk.bins[i]'hlt2 :=
              list_getD_eq_getElem wk.bins i 1 hlt2
            have hsub : i + 1 - 1 = i := by omega
            rw [hsub, hg1, hg2]
            have hmono_b := wk.hbins_mono (i - 1) (by rw [wk.hbin_len]; omega)
            have heq_idx : i - 1 + 1 = i := by omega
            have hle_b : wk.bins[i - 1]'hlt1 ≤ wk.bins[i]'hlt2 := by
              simpa [heq_idx] using hmono_b
            exact Nat.mul_le_mul_right Delta hle_b
          · by_cases hiu1 : i ≤ u
            · have hi1 : 1 ≤ i := by omega
              have hnot : ¬ (1 ≤ i + 1 ∧ i + 1 ≤ u) := by omega
              simp only [x, hi1, hiu1, hnot, and_self, ↓reduceDIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
              have hlt1 : i - 1 < wk.bins.length := by rw [wk.hbin_len]; omega
              have hg1 : wk.bins.getD (i - 1) 1 = wk.bins[i - 1]'hlt1 :=
                list_getD_eq_getElem wk.bins (i - 1) 1 hlt1
              rw [hg1]
              exact Nat.mul_le_mul_right Delta (wk.hbins_rng _ (List.getElem_mem hlt1)).2
            · have hnot1 : ¬ (1 ≤ i ∧ i ≤ u) := by omega
              simp [x, hnot1, h0, hiu]
      -- Each window `r < Mwin` has gap sum `>= F`!
      have hwin_ge_F : ∀ r < Mwin,
          F ≤ ((List.range (Lw - 1)).map fun t => x (s0 + r + Lw - 1) - x (s0 + r + 1 + t)).sum := by
        intro r hr
        have hfalse := hgood_all r hr
        simp only [badAt, decide_eq_false_iff_not, Nat.not_lt] at hfalse
        -- Match `profGapSum Delta (winBins r vstar)` with the `x`-sum!
        have hwb_len : (winBins r vstar).length = Lw := by
          have hlen_u : (pathWalk vstar hvstar).bins.length = u := wk.hbin_len
          simp only [winBins, hvstar, ↓reduceDIte, List.length_take, List.length_drop, hlen_u]
          dsimp only [s0, Lw, u, Mwin, schS0, schL, schU, schMwin] at hr ⊢
          rw [h3A2, h4A2]; omega
        have hmatch : profGapSum Delta (winBins r vstar) =
            ((List.range (Lw - 1)).map fun t => x (s0 + r + Lw - 1) - x (s0 + r + 1 + t)).sum := by
          unfold profGapSum
          rw [hwb_len]
          dsimp only
          congr 1
          apply List.map_congr_left
          intro t ht
          have ht_lt : t < Lw - 1 := List.mem_range.mp ht
          have hget_wb : ∀ idx < Lw, (winBins r vstar).getD idx 1 = wk.bins.getD (s0 + r - 1 + idx) 1 := by
            intro idx hidx
            simp only [winBins, hvstar, ↓reduceDIte]
            have hlt_tk : idx < ((wk.bins.drop (s0 + r - 1)).take Lw).length := by
              simp [List.length_take, List.length_drop, wk.hbin_len]
              dsimp only [s0, Lw, u, Mwin, schS0, schL, schU, schMwin] at hr hidx ⊢
              rw [h3A2, h4A2]; omega
            have hlt_all : s0 + r - 1 + idx < wk.bins.length := by
              rw [wk.hbin_len]; dsimp only [s0, Lw, u, Mwin, schS0, schL, schU, schMwin] at hr hidx ⊢
              rw [h3A2, h4A2]; omega
            rw [list_getD_eq_getElem _ idx 1 hlt_tk, list_getD_eq_getElem _ (s0 + r - 1 + idx) 1 hlt_all]
            simp [List.getElem_take, List.getElem_drop]
          have h1 : (winBins r vstar).getD (Lw - 1) 1 * Delta = x (s0 + r + Lw - 1) := by
            rw [hget_wb (Lw - 1) (by omega)]
            have hcond : 1 ≤ s0 + r + Lw - 1 ∧ s0 + r + Lw - 1 ≤ u := by
              dsimp only [s0, Lw, u, Mwin, schS0, schL, schU, schMwin] at hr ⊢
              rw [h3A2, h4A2]; omega
            have hidx_eq : s0 + r + Lw - 1 - 1 = s0 + r - 1 + (Lw - 1) := by omega
            simp only [x, hcond.1, hcond.2, and_self, ↓reduceDIte, hidx_eq]
          have h2 : (winBins r vstar).getD (t + 1) 1 * Delta = x (s0 + r + 1 + t) := by
            rw [hget_wb (t + 1) (by omega)]
            have hcond : 1 ≤ s0 + r + 1 + t ∧ s0 + r + 1 + t ≤ u := by
              dsimp only [s0, Lw, u, Mwin, schS0, schL, schU, schMwin] at hr ht_lt ⊢
              rw [h3A2, h4A2]; omega
            have hidx_eq : s0 + r + 1 + t - 1 = s0 + r - 1 + (t + 1) := by omega
            simp only [x, hcond.1, hcond.2, and_self, ↓reduceDIte, hidx_eq]
          rw [h1, h2]
        rw [← hmatch]; exact hfalse
      -- Sum `hwin_ge_F` over `r < Mwin` and apply `overlap_sum_le`!
      have hsum_ge : Mwin * F ≤
          ((List.range Mwin).map fun r =>
            ((List.range (Lw - 1)).map fun t => x (s0 + r + Lw - 1) - x (s0 + r + 1 + t)).sum).sum := by
        have hgen : ∀ (rs : List Nat) (f : Nat → Nat), (∀ r ∈ rs, F ≤ f r) → rs.length * F ≤ (rs.map f).sum := by
          intro rs f hf
          induction rs with
          | nil => simp
          | cons r rs ih =>
            have h0 := hf r (by simp)
            have ht := ih (fun x hx => hf x (by simp [hx]))
            simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]; omega
        simpa [List.length_range] using hgen (List.range Mwin) _ (fun r hr => hwin_ge_F r (List.mem_range.mp hr))
      have hover := overlap_sum_le x hx_mono s0 Mwin Lw hLw_ge2 hMwin_pos
      -- Bound `x (s0 + Mwin + Lw - 2) - x (s0 + 1) <= (A - 1) * Delta`!
      have hdiff_ub : x (s0 + Mwin + Lw - 2) - x (s0 + 1) ≤ (A - 1) * Delta := by
        have h1 : Delta ≤ x (s0 + 1) := by
          have hcond : 1 ≤ s0 + 1 ∧ s0 + 1 ≤ u := by dsimp only [s0, u, schS0, schU]; rw [h3A2, h4A2]; omega
          simp only [x, hcond]
          have hlt : s0 + 1 - 1 < wk.bins.length := by rw [wk.hbin_len]; dsimp only [s0, u, schS0, schU]; rw [h3A2, h4A2]; omega
          have hg : wk.bins.getD (s0 + 1 - 1) 1 = wk.bins[s0 + 1 - 1]'hlt :=
            list_getD_eq_getElem wk.bins (s0 + 1 - 1) 1 hlt
          rw [hg]
          have hge1 := (wk.hbins_rng _ (List.getElem_mem hlt)).1
          calc Delta = 1 * Delta := (Nat.one_mul Delta).symm
            _ ≤ wk.bins[s0 + 1 - 1]'hlt * Delta := Nat.mul_le_mul_right Delta hge1
        have h2 : x (s0 + Mwin + Lw - 2) ≤ A * Delta := by
          have hcond : 1 ≤ s0 + Mwin + Lw - 2 ∧ s0 + Mwin + Lw - 2 ≤ u := by
            dsimp only [s0, Mwin, Lw, u, schS0, schMwin, schL, schU]; rw [h3A2, h4A2]; omega
          simp only [x, hcond]
          have hlt : s0 + Mwin + Lw - 2 - 1 < wk.bins.length := by
            rw [wk.hbin_len]; dsimp only [s0, Mwin, Lw, u, schS0, schMwin, schL, schU]; rw [h3A2, h4A2]; omega
          have hg : wk.bins.getD (s0 + Mwin + Lw - 2 - 1) 1 = wk.bins[s0 + Mwin + Lw - 2 - 1]'hlt :=
            list_getD_eq_getElem wk.bins (s0 + Mwin + Lw - 2 - 1) 1 hlt
          rw [hg]
          exact Nat.mul_le_mul_right Delta (wk.hbins_rng _ (List.getElem_mem hlt)).2
        have hsub : A * Delta = (A - 1) * Delta + Delta := by
          have hA1 : A = (A - 1) + 1 := by omega
          calc A * Delta = ((A - 1) + 1) * Delta := congrArg (· * Delta) hA1
            _ = (A - 1) * Delta + Delta := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hupper : 2 * Mwin * F ≤ (Lw - 1) * (Lw - 2) * (A - 1) * Delta := by
        calc 2 * Mwin * F
            = 2 * (Mwin * F) := by rw [Nat.mul_assoc]
          _ ≤ 2 * ((List.range Mwin).map fun r =>
                ((List.range (Lw - 1)).map fun t => x (s0 + r + Lw - 1) - x (s0 + r + 1 + t)).sum).sum :=
              Nat.mul_le_mul_left 2 hsum_ge
          _ ≤ (Lw - 1) * (Lw - 2) * (x (s0 + Mwin + Lw - 2) - x (s0 + 1)) := hover
          _ ≤ (Lw - 1) * (Lw - 2) * ((A - 1) * Delta) := Nat.mul_le_mul_left _ hdiff_ub
          _ = (Lw - 1) * (Lw - 2) * (A - 1) * Delta := by rw [← Nat.mul_assoc]
      have hcontr := final_contradiction_A_ge_7 A hA7
      dsimp only [F, Lw, s0, Etot, Mwin, Delta] at hupper
      omega


end Kourovka1531AUniformLinearBoundForClass.SubexpLie
