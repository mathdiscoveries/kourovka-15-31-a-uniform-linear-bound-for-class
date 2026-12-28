/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogEvents
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogCount
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogForest

/-!
# Terminal count

If the leaf `c` is not closed at some stage `i ∈ [6A, 8A]`, every slide degree
`dd ∈ [p_i, w_i]` puts `dd + 1` or `dd + k_i` into the degree list `T` of `c`
(`term_hit`).  By pigeonhole one of two intervals is `T`-dense (`term_pigeon`):
either `1 + p_i` is a left endpoint, or, using the slack at stage `i - 1`, the
point `k_{i-2} - p_{i-1}` is a right endpoint (`term_channels`).  With the
earlier coordinates fixed, the left point is injective in index coordinate `i` and the
right point in coordinate `i - 1`, so the sparse endpoint bounds of `SqrtLogCount`
count each channel (`term_left_count`, `term_right_count`), and a
union over the `2A + 1` stages gives `term_count`.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## List and arithmetic helpers -/

theorem term_filter_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have ih' := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    have ha := h a (List.mem_cons.mpr (Or.inl rfl))
    cases hp : p a
    · cases hq : q a
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]
        exact ih'
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    · have hq := ha hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega

theorem term_cnt_mono (T : List Nat) (a a' b b' : Nat) (ha : a' ≤ a) (hb : b ≤ b') :
    cnt T a b ≤ cnt T a' b' := by
  unfold cnt
  apply term_filter_mono
  intro t _ ht
  have h := of_decide_eq_true ht
  exact decide_eq_true (by omega)

/-- Shifting a duplicate-free list of degrees by `s` lands in the count window. -/
theorem term_shift_count (T R : List Nat) (hR : R.Nodup) (s a b : Nat)
    (hmem : ∀ dd ∈ R, a ≤ dd + s ∧ dd + s ≤ b) :
    (R.filter fun dd => decide (dd + s ∈ T)).length ≤ cnt T a b := by
  have hnd : ((R.filter fun dd => decide (dd + s ∈ T)).map (· + s)).Nodup :=
    nodup_map_on (fun x _ y _ hxy => Nat.add_right_cancel hxy) (hR.filter _)
  have hsub : (R.filter fun dd => decide (dd + s ∈ T)).map (· + s) ⊆
      T.filter fun t => decide (a ≤ t ∧ t ≤ b) := by
    intro t ht
    obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp ht
    have h1 := List.mem_filter.mp hdd
    exact List.mem_filter.mpr ⟨of_decide_eq_true h1.2, decide_eq_true (hmem dd h1.1)⟩
  have h := hnd.length_le_of_subset hsub
  rw [List.length_map] at h
  exact h

/-- Pigeonhole over the slide window `[p, w]`. -/
theorem term_pigeon (T : List Nat) (p w k : Nat) (hpw : p ≤ w)
    (h : ∀ dd, p ≤ dd → dd ≤ w → dd + 1 ∈ T ∨ dd + k ∈ T) :
    w - p + 1 ≤ 2 * cnt T (1 + p) (1 + w) ∨ w - p + 1 ≤ 2 * cnt T (p + k) (w + k) := by
  have hnd : (List.range' p (w - p + 1)).Nodup := List.nodup_range'
  have hall : ((List.range' p (w - p + 1)).filter fun dd =>
      decide (dd + 1 ∈ T) || decide (dd + k ∈ T)) = List.range' p (w - p + 1) := by
    rw [List.filter_eq_self]
    intro dd hdd
    have hb := List.mem_range'_1.mp hdd
    rcases h dd hb.1 (by omega) with h1 | h1
    · simp [h1]
    · simp [h1]
  have hor : ((List.range' p (w - p + 1)).filter fun dd =>
      decide (dd + 1 ∈ T) || decide (dd + k ∈ T)).length ≤
      ((List.range' p (w - p + 1)).filter fun dd => decide (dd + 1 ∈ T)).length +
      ((List.range' p (w - p + 1)).filter fun dd => decide (dd + k ∈ T)).length :=
    filter_or_le _ _ _
  rw [hall, List.length_range'] at hor
  have h1 := term_shift_count T _ hnd 1 (1 + p) (1 + w) fun dd hdd => by
    have hb := List.mem_range'_1.mp hdd
    omega
  have h2 := term_shift_count T _ hnd k (p + k) (w + k) fun dd hdd => by
    have hb := List.mem_range'_1.mp hdd
    omega
  omega

theorem term_left_end (T : List Nat) (p w : Nat) (hpw : p ≤ w)
    (h : w - p + 1 ≤ 2 * cnt T (1 + p) (1 + w)) : isLeftEnd 2 T (1 + p) :=
  ⟨1 + w, by omega, by omega⟩

/-- Right channel: the window `[p + k, K0 - p']` absorbs the slack of the previous stage. -/
theorem term_right_end (T : List Nat) (X p w k p' w' K0 : Nat) (hpw : p ≤ w) (hpw' : p' ≤ w')
    (hK : K0 = k + w + w') (hsl : w' - p' ≤ X * (w - p + 1))
    (h : w - p + 1 ≤ 2 * cnt T (p + k) (w + k)) :
    isRightEnd (2 * (1 + X)) T (K0 - p') := by
  refine ⟨p + k, by omega, ?_⟩
  have hC := term_cnt_mono T (p + k) (p + k) (w + k) (K0 - p') (Nat.le_refl _) (by omega)
  have h1 := Nat.mul_le_mul_left X (show w - p + 1 ≤ 2 * cnt T (p + k) (K0 - p') by omega)
  have hid : 2 * (1 + X) * cnt T (p + k) (K0 - p') =
      2 * cnt T (p + k) (K0 - p') + X * (2 * cnt T (p + k) (K0 - p')) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc 2 X, Nat.mul_left_comm X 2]
  rw [hid]
  omega

theorem term_prodD_one (D : Nat → Nat) (s : Nat) : SubexpLie.prodD D s 1 = D s := by
  show D s * 1 = D s
  exact Nat.mul_one _

theorem term_prodD_split (n j l3 : Nat) :
    SubexpLie.prodD (dD n) 1 (j + 1 + l3) =
      SubexpLie.prodD (dD n) 1 j * dD n (j + 1) * SubexpLie.prodD (dD n) (j + 2) l3 := by
  rw [SubexpLie.prodD_add, SubexpLie.prodD_add, term_prodD_one, show 1 + j = j + 1 by omega,
    show 1 + (j + 1) = j + 2 by omega]

theorem term_dD_succ (n j : Nat) : dD n (j + 1) = 2 ^ j * n := by
  show 2 ^ (j + 1 - 1) * n = 2 ^ j * n
  rw [Nat.add_sub_cancel]

/-- Cancel the branching factor `2^j n` of the counted coordinate. -/
theorem term_cancel (c a b t X n M : Nat) (hn : 1 ≤ n) (ht : t ≤ n)
    (key : c ≤ a * (M * t) * b) : c * X ≤ M * (a * (X * n) * b) := by
  have h4 : c * X * n ≤ M * (a * (X * n) * b) * n :=
    calc c * X * n = c * (X * n) := Nat.mul_assoc c X n
      _ ≤ a * (M * t) * b * (X * n) := Nat.mul_le_mul_right _ key
      _ ≤ a * (M * n) * b * (X * n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)))
      _ = M * (a * (X * n) * b) * n := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

theorem term_pow_le (c a b X : Nat) (hab : a ≤ b) (h : c * 2 ^ b ≤ X) : c * 2 ^ a ≤ X :=
  Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by decide : 2 > 0) hab)) h

theorem term_left_arith (c P i A : Nat) (hA : 8 ≤ A) (hi : 6 * A ≤ i)
    (h : c * 2 ^ (i - 1) ≤ 2 * P) : c * 2 ^ (5 * A - 4) ≤ P := by
  have h1 := term_pow_le c (5 * A - 4 + 1) (i - 1) (2 * P) (by omega) h
  rw [Nat.pow_succ, ← Nat.mul_assoc c] at h1
  omega

theorem term_right_arith (c P i A : Nat) (hA : 8 ≤ A) (hi : 6 * A ≤ i)
    (h : c * 2 ^ (i - 1 - 1) ≤ 2 * (1 + 2 ^ A) * P) : c * 2 ^ (5 * A - 4) ≤ P := by
  have h1 := term_pow_le c (5 * A - 4 + (A + 2)) (i - 1 - 1) _ (by omega) h
  rw [Nat.pow_add, ← Nat.mul_assoc c] at h1
  have h0 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have h2 : 2 * (1 + 2 ^ A) ≤ 2 ^ (A + 2) := by
    rw [show A + 2 = A + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    omega
  have h3 : c * 2 ^ (5 * A - 4) * 2 ^ (A + 2) ≤ P * 2 ^ (A + 2) := by
    rw [Nat.mul_comm P]
    exact Nat.le_trans h1 (Nat.mul_le_mul_right P h2)
  have h5 : 1 ≤ 2 ^ (A + 2) := Nat.one_le_two_pow
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

theorem term_four_le (m : Nat) : 4 * (m + 3) + 2 ≤ 2 ^ (m + 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 4 = m + 4 + 1 by omega, Nat.pow_succ]
    omega

theorem term_final_arith (E P A : Nat) (hA : 8 ≤ A)
    (hE : E * 2 ^ (5 * A - 4) ≤ (2 * A + 1) * (2 * P)) : E * 2 ^ (4 * A - 5) ≤ P := by
  rw [show 5 * A - 4 = 4 * A - 5 + (A + 1) by omega, Nat.pow_add, ← Nat.mul_assoc E] at hE
  have h4 := term_four_le (A - 3)
  rw [show A - 3 + 4 = A + 1 by omega] at h4
  have h5 : (2 * A + 1) * (2 * P) ≤ 2 ^ (A + 1) * P := by
    rw [← Nat.mul_assoc (2 * A + 1)]
    exact Nat.mul_le_mul_right P (by omega)
  have h6 : E * 2 ^ (4 * A - 5) * 2 ^ (A + 1) ≤ P * 2 ^ (A + 1) := by
    rw [Nat.mul_comm P]
    exact Nat.le_trans hE h5
  have h7 : 1 ≤ 2 ^ (A + 1) := Nat.one_le_two_pow
  exact Nat.le_of_mul_le_mul_right h6 (by omega)

theorem term_sum_le (is : List Nat) (f : Nat → Nat) (c M : Nat)
    (h : ∀ i ∈ is, f i * c ≤ M) : (is.map f).sum * c ≤ is.length * M := by
  induction is with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have h1 := h a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih fun i hi => h i (List.mem_cons.mpr (Or.inr hi))
    omega

section Term

variable {d : Nat} (L : GradedLieRing d) (n A : Nat)
  (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)

/-! ## Prefix lemmas for the walk coordinates -/

theorem term_pAt_take (st0 : StageState L) (v : List Nat) (i j : Nat) (hi : 1 ≤ i)
    (hij : i ≤ j) :
    pAt L n A hDegRank st0 (v.take j) i = pAt L n A hDegRank st0 v i := by
  unfold pAt stAt
  rw [List.take_take, Nat.min_eq_left (by omega : i - 1 ≤ j)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega : i - 1 < j)]

theorem term_stAt_take (st0 : StageState L) (v : List Nat) (r j : Nat) (h : r ≤ j) :
    stAt L n A hDegRank st0 (v.take j) r = stAt L n A hDegRank st0 v r := by
  unfold stAt
  rw [List.take_take, Nat.min_eq_left h]

theorem term_stAt_append (st0 : StageState L) (u w : List Nat) (r : Nat) (h : u.length = r) :
    stAt L n A hDegRank st0 (u ++ w) r = runFrom L n A hDegRank st0 1 u := by
  unfold stAt
  rw [List.take_left' h]

theorem term_pAt_append (st0 : StageState L) (u : List Nat) (x i : Nat)
    (hi : u.length + 1 = i) :
    pAt L n A hDegRank st0 (u ++ [x]) i =
      nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) i x := by
  subst hi
  unfold pAt stAt
  rw [Nat.add_sub_cancel, List.take_left' rfl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]

/-! ## Step 1: the hit -/

theorem term_hit (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (c : Fin d) (v : List Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 (8 * A)) (i : Nat) (hi1 : 1 ≤ i) (hi : i ≤ 8 * A)
    (hnot : ¬ InC (stAt L n A hDegRank st0 v i).ctx (stAt L n A hDegRank st0 v i).U.content
      (Tree.leaf c))
    (T : List Nat) (hT : ∀ deg, L.ActiveDeg c deg → deg ∈ T) :
    ∀ dd, pAt L n A hDegRank st0 v i ≤ dd → dd ≤ wAt L n A hDegRank st0 v i →
      dd + 1 ∈ T ∨ dd + (stAt L n A hDegRank st0 v i).k ∈ T := by
  intro dd h1 h2
  have hex : ∃ X : Tree d,
      cAdd X.content (Tree.leaf c).content = (stAt L n A hDegRank st0 v i).U.content ∧
      (stAt L n A hDegRank st0 v i).ctx.fn (L.br (X.eval L) ((Tree.leaf c).eval L)) ≠
        L.zero :=
    Classical.byContradiction fun hne =>
      hnot fun X hX => Classical.byContradiction fun hz => hne ⟨X, hX, hz⟩
  obtain ⟨X, hX, hz⟩ := hex
  obtain ⟨α, q, hq, hα, hbr⟩ := run_slide L n A hDegRank hA h2n st0 hk0 v (8 * A) hv
    (Nat.le_refl _) i hi1 hi (Tree.node X (Tree.leaf c)) hX hz dd h1 h2
  have hw : X.weight + 1 = (stAt L n A hDegRank st0 v i).k := by
    have h3 := congrArg cDeg hX
    simp only [cDeg_add, Tree.cDeg_content, StageState.U_weight] at h3
    exact h3
  rcases hit_terminal L hq X c hbr with h | h
  · left
    rw [hα] at h
    exact hT _ h
  · right
    rw [hα, Nat.add_assoc, hw] at h
    exact hT _ h

/-! ## Steps 2-3: pigeonhole and the two channels -/

theorem term_channels (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (c : Fin d) (T : List Nat)
    (hT : ∀ deg, L.ActiveDeg c deg → deg ∈ T) (v : List Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 (8 * A)) (i : Nat) (hi2 : 2 ≤ i) (hi : i ≤ 8 * A)
    (hnot : ¬ InC (stAt L n A hDegRank st0 v i).ctx (stAt L n A hDegRank st0 v i).U.content
      (Tree.leaf c)) :
    isLeftEnd 2 T (1 + pAt L n A hDegRank st0 v i) ∨
      isRightEnd (2 * (1 + 2 ^ A)) T
        ((stAt L n A hDegRank st0 v (i - 1 - 1)).k - pAt L n A hDegRank st0 v (i - 1)) := by
  have hs := run_step L n A hDegRank hA h2n st0 hk0 v (8 * A) hv (Nat.le_refl _) i
    (by omega) hi
  have hs' := run_step L n A hDegRank hA h2n st0 hk0 v (8 * A) hv (Nat.le_refl _) (i - 1)
    (by omega) (by omega)
  have hsl := run_slack L n A hDegRank hA h2n st0 hk0 v (8 * A) hv (Nat.le_refl _) (i - 1) i
    (by omega) (by omega) hi
  have hh := term_hit L n A hDegRank hA h2n st0 hk0 c v hv i (by omega) hi hnot T hT
  rcases term_pigeon T _ _ _ hs.2.2.1 hh with h | h
  · exact Or.inl (term_left_end T _ _ hs.2.2.1 h)
  · exact Or.inr (term_right_end T (2 ^ A) _ _ _ _ _ _ hs.2.2.1 hs'.2.2.1 (by omega) hsl h)

/-! ## Step 4: counting each channel -/

/-- Left channel at stage `i`, read on the prefix `w`. -/
noncomputable def term_predL (st0 : StageState L) (T : List Nat) (i : Nat) (w : List Nat) :
    Bool :=
  SubexpLie.propBool (isLeftEnd 2 T (1 + pAt L n A hDegRank st0 w i))

/-- Right channel at stage `j = i - 1`, read on the prefix `w`. -/
noncomputable def term_predR (st0 : StageState L) (T : List Nat) (j : Nat) (w : List Nat) :
    Bool :=
  SubexpLie.propBool (isRightEnd (2 * (1 + 2 ^ A)) T
    ((stAt L n A hDegRank st0 w (j - 1)).k - pAt L n A hDegRank st0 w j))

/-- Either channel at stage `i`. -/
noncomputable def term_predLR (st0 : StageState L) (T : List Nat) (i : Nat) (v : List Nat) :
    Bool :=
  term_predL L n A hDegRank st0 T i (v.take i) ||
    term_predR L n A hDegRank st0 T (i - 1) (v.take (i - 1))

theorem term_left_count (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (T : List Nat) (hn : 1 ≤ n) (hTn : T.length ≤ n) (i : Nat)
    (hi1 : 1 ≤ i) (hi : i ≤ 8 * A) :
    ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        term_predL L n A hDegRank st0 T i (v.take i)).length * 2 ^ (i - 1) ≤
      2 * SubexpLie.prodD (dD n) 1 (8 * A) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have key := filter_idxSpace_last_bound (dD n) 1 j (8 * A - (j + 1))
    (term_predL L n A hDegRank st0 T (j + 1)) (2 * T.length) (by
      intro u hu
      have hlen : u.length = j := ((SubexpLie.idxSpace_spec _ _ _ u).mp hu).1
      have hfun : ∀ x, term_predL L n A hDegRank st0 T (j + 1) (u ++ [x]) =
          SubexpLie.propBool (isLeftEnd 2 T
            (1 + nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (j + 1) x)) := by
        intro x
        unfold term_predL
        rw [term_pAt_append L n A hDegRank st0 u x (j + 1) (by omega)]
      simp only [hfun]
      rw [Nat.add_comm 1 j]
      exact count_range_inj_sparse (dD n (j + 1)) (2 * T.length)
        (fun y => 1 + nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (j + 1) y)
        (isLeftEnd 2 T) (leftEnd_sparse 2 (by omega) T)
        (fun x y hx hy hxy => by
          have hxy' : 1 + nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (j + 1) x =
              1 + nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (j + 1) y := hxy
          exact run_inj L n A hDegRank hA h2n st0 hk0 u j hu (by omega) x y hx hy
            (Nat.add_left_cancel hxy')))
  rw [show j + 1 + (8 * A - (j + 1)) = 8 * A by omega, show 1 + j + 1 = j + 2 by omega] at key
  have hP := term_prodD_split n j (8 * A - (j + 1))
  rw [show j + 1 + (8 * A - (j + 1)) = 8 * A by omega, term_dD_succ n j] at hP
  rw [hP]
  exact term_cancel _ _ _ _ _ _ _ hn hTn key

theorem term_right_count (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (T : List Nat) (hn : 1 ≤ n) (hTn : T.length ≤ n) (j : Nat)
    (hj1 : 1 ≤ j) (hj : j + 1 ≤ 8 * A) :
    ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        term_predR L n A hDegRank st0 T j (v.take j)).length * 2 ^ (j - 1) ≤
      2 * (1 + 2 ^ A) * SubexpLie.prodD (dD n) 1 (8 * A) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have key := filter_idxSpace_last_bound (dD n) 1 m (8 * A - (m + 1))
    (term_predR L n A hDegRank st0 T (m + 1)) (2 * (1 + 2 ^ A) * T.length) (by
      intro u hu
      have hlen : u.length = m := ((SubexpLie.idxSpace_spec _ _ _ u).mp hu).1
      have hk := (run_budget_prefix L n A hDegRank hA h2n st0 hk0 u m hu (by omega)).2.2
      have hfun : ∀ x, term_predR L n A hDegRank st0 T (m + 1) (u ++ [x]) =
          SubexpLie.propBool (isRightEnd (2 * (1 + 2 ^ A)) T
            ((runFrom L n A hDegRank st0 1 u).k -
              nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (m + 1) x)) := by
        intro x
        unfold term_predR
        rw [Nat.add_sub_cancel, term_stAt_append L n A hDegRank st0 u [x] m hlen,
          term_pAt_append L n A hDegRank st0 u x (m + 1) (by omega)]
      simp only [hfun]
      rw [Nat.add_comm 1 m]
      exact count_range_inj_sparse (dD n (m + 1)) (2 * (1 + 2 ^ A) * T.length)
        (fun y => (runFrom L n A hDegRank st0 1 u).k -
          nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (m + 1) y)
        (isRightEnd (2 * (1 + 2 ^ A)) T) (rightEnd_sparse (2 * (1 + 2 ^ A))
          (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 (2 ^ A)))) T)
        (fun x y hx hy hxy => by
          have hxk := (walk_node_input L n A hDegRank (runFrom L n A hDegRank st0 1 u) (m + 1)
            x hA h2n (by omega) (by omega) hk hx).2.2.1
          have hyk := (walk_node_input L n A hDegRank (runFrom L n A hDegRank st0 1 u) (m + 1)
            y hA h2n (by omega) (by omega) hk hy).2.2.1
          have hxy' : (runFrom L n A hDegRank st0 1 u).k -
                nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (m + 1) x =
              (runFrom L n A hDegRank st0 1 u).k -
                nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (m + 1) y := hxy
          exact run_inj L n A hDegRank hA h2n st0 hk0 u m hu (by omega) x y hx hy
            (by omega)))
  rw [show m + 1 + (8 * A - (m + 1)) = 8 * A by omega, show 1 + m + 1 = m + 2 by omega] at key
  have hP := term_prodD_split n m (8 * A - (m + 1))
  rw [show m + 1 + (8 * A - (m + 1)) = 8 * A by omega, term_dD_succ n m] at hP
  rw [hP]
  exact term_cancel _ _ _ _ _ _ _ hn hTn key

end Term

/-! ## The terminal count -/

theorem term_count {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (hn : 1 ≤ n) (hA : 8 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A))
    (st0 : StageState L) (hk0 : c0 n A ≤ st0.k) (c : Fin d) :
    ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        SubexpLie.propBool (termEv L n A hDegRank st0 c v)).length * 2 ^ (4 * A - 5) ≤
      SubexpLie.prodD (dD n) 1 (8 * A) := by
  obtain ⟨T, hTlen, hT⟩ := hDegRank c
  have hA1 : 1 ≤ A := by omega
  have hmono : ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        SubexpLie.propBool (termEv L n A hDegRank st0 c v)).length ≤
      ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        (List.range' (6 * A) (2 * A + 1)).any fun i =>
          term_predLR L n A hDegRank st0 T i v).length := by
    apply term_filter_mono
    intro v hv hev
    obtain ⟨i, hi6, hi8, hnot⟩ := (SubexpLie.propBool_eq_true _).mp hev
    show ((List.range' (6 * A) (2 * A + 1)).any fun i =>
      term_predLR L n A hDegRank st0 T i v) = true
    rw [List.any_eq_true]
    refine ⟨i, List.mem_range'_1.mpr ⟨hi6, by omega⟩, ?_⟩
    unfold term_predLR term_predL term_predR
    rw [term_pAt_take L n A hDegRank st0 v i i (by omega) (Nat.le_refl _),
      term_stAt_take L n A hDegRank st0 v (i - 1 - 1) (i - 1) (by omega),
      term_pAt_take L n A hDegRank st0 v (i - 1) (i - 1) (by omega) (Nat.le_refl _)]
    rcases term_channels L n A hDegRank hA1 h2n st0 hk0 c T hT v hv i (by omega) hi8 hnot
      with h | h
    · rw [(SubexpLie.propBool_eq_true _).mpr h]
      rfl
    · rw [(SubexpLie.propBool_eq_true _).mpr h, Bool.or_true]
  have hany := filter_any_le (SubexpLie.idxSpace (dD n) 1 (8 * A))
    (List.range' (6 * A) (2 * A + 1)) (term_predLR L n A hDegRank st0 T)
  have hper : ∀ i ∈ List.range' (6 * A) (2 * A + 1),
      ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter
          (term_predLR L n A hDegRank st0 T i)).length * 2 ^ (5 * A - 4) ≤
        2 * SubexpLie.prodD (dD n) 1 (8 * A) := by
    intro i hi
    have hib := List.mem_range'_1.mp hi
    have hor := filter_or_le (SubexpLie.idxSpace (dD n) 1 (8 * A))
      (fun v => term_predL L n A hDegRank st0 T i (v.take i))
      (fun v => term_predR L n A hDegRank st0 T (i - 1) (v.take (i - 1)))
    have hL := term_left_arith _ _ i A hA hib.1
      (term_left_count L n A hDegRank hA1 h2n st0 hk0 T hn hTlen i (by omega) (by omega))
    have hR := term_right_arith _ _ i A hA hib.1
      (term_right_count L n A hDegRank hA1 h2n st0 hk0 T hn hTlen (i - 1) (by omega)
        (by omega))
    have hm := Nat.mul_le_mul_right (2 ^ (5 * A - 4)) hor
    rw [Nat.add_mul] at hm
    exact Nat.le_trans hm (by omega)
  have hsum := term_sum_le (List.range' (6 * A) (2 * A + 1))
    (fun i => ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter
      (term_predLR L n A hDegRank st0 T i)).length)
    (2 ^ (5 * A - 4)) (2 * SubexpLie.prodD (dD n) 1 (8 * A)) hper
  rw [List.length_range'] at hsum
  apply term_final_arith _ _ A hA
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hmono hany)) hsum

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
