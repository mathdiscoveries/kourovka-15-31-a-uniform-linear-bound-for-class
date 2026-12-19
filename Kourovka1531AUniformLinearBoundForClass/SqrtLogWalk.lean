/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogArith

/-!
# The monotone walk for the TRANSPORT bound

A port of `SubexpLie`'s monotone walk with the cutoffs `sP n A i e`, the bin widths
`2^(e*A)` and the branching `dD n i`.  At each node `(st, i)` the least qualifying bin
`nodeBin st i ∈ [1, A]` is fixed, the first `dD n i` exact-bin inputs are listed, and a
child index `x` selects the input `nodeP st i x` and the deterministic minimal split
`detMinStep` at it.  The run layer iterates the node along an index list.

Core-only (no Mathlib).
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

theorem walk_least (Q : Nat → Prop) (A : Nat) (hA : 1 ≤ A) (hQ : Q A) :
    ∃ e, 1 ≤ e ∧ e ≤ A ∧ Q e ∧ ∀ a, 1 ≤ a → a < e → ¬ Q a := by
  classical
  have key : ∀ k, (∃ e, 1 ≤ e ∧ e ≤ k ∧ Q e) →
      ∃ e, 1 ≤ e ∧ e ≤ k ∧ Q e ∧ ∀ a, 1 ≤ a → a < e → ¬ Q a := by
    intro k
    induction k with
    | zero => intro ⟨e, he1, he0, _⟩; omega
    | succ k ih =>
      intro ⟨e, he1, hek, hq⟩
      by_cases hlt : ∃ e', 1 ≤ e' ∧ e' ≤ k ∧ Q e'
      · obtain ⟨e', h1, h2, h3, h4⟩ := ih hlt
        exact ⟨e', h1, by omega, h3, h4⟩
      · have hbeq : e = k + 1 := by
          by_cases hle : e ≤ k
          · exact absurd ⟨e, he1, hle, hq⟩ hlt
          · omega
        subst hbeq
        exact ⟨k + 1, he1, Nat.le_refl _, hq,
          fun a ha1 ha_lt hqa => hlt ⟨a, ha1, by omega, hqa⟩⟩
  exact key A ⟨A, hA, Nat.le_refl _, hQ⟩

theorem walk_exists_min_bin {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st : StageState L) (i : Nat)
    (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k) :
    ∃ e, 1 ≤ e ∧ e ≤ A ∧
      e * dD n i ≤ SubexpLie.Fcount st (2 ^ (e * A)) (sP n A i e) ∧
      ∀ a, 1 ≤ a → a < e →
        SubexpLie.Fcount st (2 ^ (a * A)) (sP n A i a) < a * dD n i := by
  have hP_lt : sP n A i A < st.k := by
    have h1 := hH_le_sP n A 1 1 (by omega) hA
    rw [sP_top]
    omega
  have htop : A * dD n i ≤ SubexpLie.Fcount st (2 ^ (A * A)) (sP n A i A) := by
    rw [SubexpLie.Fcount_eq_X_of_two_n L n hDegRank st (2 ^ (A * A)) (sP n A i A) h2n hP_lt,
      sP_top]
    exact A_dD_le_hH n A i hi1 hiu
  obtain ⟨e, he1, heA, hq, hmin⟩ := walk_least
    (fun e => e * dD n i ≤ SubexpLie.Fcount st (2 ^ (e * A)) (sP n A i e)) A hA htop
  exact ⟨e, he1, heA, hq, fun a ha1 hae => Nat.not_le.mp (hmin a ha1 hae)⟩

theorem walk_exact_bin_inputs {d : Nat} {L : GradedLieRing d} (n A : Nat)
    (st : StageState L) (i e : Nat) (hiu : i ≤ 8 * A) (he1 : 1 ≤ e) (heA : e ≤ A)
    (hqual : e * dD n i ≤ SubexpLie.Fcount st (2 ^ (e * A)) (sP n A i e))
    (hmin : ∀ a, 1 ≤ a → a < e →
      SubexpLie.Fcount st (2 ^ (a * A)) (sP n A i a) < a * dD n i) :
    let P_in (idx : Nat) : Bool := SubexpLie.propBool
      (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ (e * A) ∧ SubexpLie.isAdmissible st w)
    let P_prev (idx : Nat) : Bool :=
      if e = 1 then false
      else SubexpLie.propBool
        (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ ((e - 1) * A) ∧ SubexpLie.isAdmissible st w)
    let good := ((List.range (sP n A i e)).filter
      (fun idx => P_in idx && !P_prev idx)).map (· + 1)
    dD n i ≤ good.length ∧ good.Nodup ∧
    (∀ p ∈ good, 1 ≤ p ∧ p ≤ sP n A i e ∧
      (∃ w, p ≤ w ∧ w < p + 2 ^ (e * A) ∧ SubexpLie.isAdmissible st w) ∧
      (e = 1 ∨ ¬ ∃ w, p ≤ w ∧ w < p + 2 ^ ((e - 1) * A) ∧ SubexpLie.isAdmissible st w)) := by
  intro P_in P_prev good
  let S_all := (List.range (sP n A i e)).filter P_in
  let S_good := (List.range (sP n A i e)).filter (fun idx => P_in idx && !P_prev idx)
  let S_bad := (List.range (sP n A i e)).filter (fun idx => P_in idx && P_prev idx)
  have hsplit : S_all.length = S_good.length + S_bad.length := by
    have hgen : ∀ (l : List Nat),
        (l.filter P_in).length =
        (l.filter (fun x => P_in x && !P_prev x)).length +
          (l.filter (fun x => P_in x && P_prev x)).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases h1 : P_in x <;> cases h2 : P_prev x <;> simp [h1, h2, ih] <;> omega
    exact hgen (List.range (sP n A i e))
  have hbad_lt : S_bad.length ≤ (e - 1) * dD n i := by
    by_cases hb : e = 1
    · have h0 : S_bad = [] := by
        rw [List.filter_eq_nil_iff]
        intro idx _; simp [P_prev, hb]
      rw [h0]; simp
    · have hprev_lt : SubexpLie.Fcount st (2 ^ ((e - 1) * A)) (sP n A i (e - 1)) <
          (e - 1) * dD n i :=
        hmin (e - 1) (by omega) (by omega)
      have hP_mono : sP n A i e ≤ sP n A i (e - 1) := sP_anti_e n A i (e - 1) e hiu (by omega) heA
      have hmono := SubexpLie.Fcount_mono_X st (2 ^ ((e - 1) * A)) (sP n A i e)
        (sP n A i (e - 1)) hP_mono
      have hsub : S_bad.length ≤ SubexpLie.Fcount st (2 ^ ((e - 1) * A)) (sP n A i e) := by
        unfold SubexpLie.Fcount
        apply nodup_le_of_subset _ _ (nodup_filter _ List.nodup_range)
        intro idx hidx
        have ⟨hR, hcond⟩ := List.mem_filter.mp hidx
        have hP2 : P_prev idx = true := (Bool.and_eq_true _ _).mp hcond |>.2
        simp only [P_prev, hb, ↓reduceIte] at hP2
        exact List.mem_filter.mpr ⟨hR, hP2⟩
      omega
  have hgood_ge : dD n i ≤ good.length := by
    have hmap : good.length = S_good.length := by simp [good, S_good]
    have hSall : S_all.length = SubexpLie.Fcount st (2 ^ (e * A)) (sP n A i e) := rfl
    have hmul : e * dD n i = (e - 1) * dD n i + dD n i := by
      have h1 : e = (e - 1) + 1 := by omega
      calc e * dD n i = ((e - 1) + 1) * dD n i := congrArg (· * dD n i) h1
        _ = (e - 1) * dD n i + dD n i := by rw [Nat.add_mul, Nat.one_mul]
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
  refine ⟨by omega, by omega, (SubexpLie.propBool_eq_true _).mp h1, ?_⟩
  by_cases hb : e = 1
  · left; exact hb
  · right
    simp only [P_prev, hb, ↓reduceIte, Bool.not_eq_true'] at h2
    exact (SubexpLie.propBool_eq_false _).mp h2

theorem walk_step_facts {d : Nat} {L : GradedLieRing d} {st : StageState L} {p : Nat}
    (step : SubexpLie.MinSplitStep L st p) :
    step.next.k + step.w = st.k ∧ SubexpLie.isAdmissible st step.w ∧
      ∀ w', p ≤ w' → SubexpLie.isAdmissible st w' → step.w ≤ w' := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : step.next.k = step.U.length :=
      SubexpLie.childOfSplit_k st step.P step.U step.hU_ne step.hnz
    have h2 := step.hUlen
    have h3 := step.hw_lt_k
    omega
  · unfold SubexpLie.isAdmissible
    have h1 := step.hp1
    have h2 := step.hw_ge
    exact ⟨by omega, step.hw_lt_k, step.P, step.U, step.hPlen, step.hUlen, step.hct, step.hnz⟩
  · intro w' hp hadm
    exact Nat.le_of_not_lt fun hlt => step.hmin w' hp hlt hadm

theorem walk_take_succ (v : List Nat) (r : Nat) (h : r < v.length) :
    v.take (r + 1) = v.take r ++ [v.getD r 0] := by
  induction v generalizing r with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a as ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [List.take_succ_cons, List.take_succ_cons, ih r (Nat.lt_of_succ_lt_succ h),
        List.getD_cons_succ, List.cons_append]

/-- The tree, context and content facts of one minimal split. -/
theorem walk_step_tree {d : Nat} {L : GradedLieRing d} {st : StageState L} {p : Nat}
    (step : SubexpLie.MinSplitStep L st p) :
    ∃ Pt : Tree d, Pt.weight = step.w ∧
      (∀ z, step.next.ctx.fn z = st.ctx.fn (L.br (Pt.eval L) z)) ∧
      st.U.content = cAdd Pt.content step.next.U.content := by
  have hPne : step.P ≠ [] := by
    intro h
    have h1 := step.hPlen
    rw [h, List.length_nil] at h1
    have h2 := step.hw_ge
    have h3 := step.hp1
    omega
  refine ⟨SubexpLie.wordTree step.P hPne, ?_, ?_, ?_⟩
  · rw [SubexpLie.wordTree_weight, step.hPlen]
  · intro z
    rw [SubexpLie.wordTree_eval]
    exact SubexpLie.childOfSplit_ctx st step.P step.U step.hU_ne step.hnz z
  · have hc : step.next.U.content = wordContent step.U :=
      SubexpLie.childOfSplit_content st step.P step.U step.hU_ne step.hnz
    rw [SubexpLie.wordTree_content, hc, ← wordContent_append, step.hct]

/-- The slide of one minimal split: every degree in `[p, w]` survives against the child. -/
theorem walk_step_slide {d : Nat} {L : GradedLieRing d} {st : StageState L} {p : Nat}
    (step : SubexpLie.MinSplitStep L st p) :
    ∀ T : Tree d, T.content = step.next.U.content →
      step.next.ctx.fn (T.eval L) ≠ L.zero →
      ∀ dd, p ≤ dd → dd ≤ step.w →
        ∃ (α : Content d) (q : L.A), L.hasContent α q ∧ cDeg α = dd ∧
          L.br q (T.eval L) ≠ L.zero := by
  intro T hT hnzT dd hpd hdw
  have hTc : T.content = wordContent step.U := by
    rw [hT]
    exact SubexpLie.childOfSplit_content st step.P step.U step.hU_ne step.hnz
  have hctx := SubexpLie.childOfSplit_ctx st step.P step.U step.hU_ne step.hnz (T.eval L)
  have hnz : st.ctx.fn (L.br (evalWord L step.P) (T.eval L)) ≠ L.zero :=
    fun h0 => hnzT (hctx.trans h0)
  obtain ⟨E, hE⟩ := SubexpLie.min_split_slide st p step.w step.hp1 step.hw_ge step.hw_lt_k
    step.hmin step.P step.U step.hPlen step.hct T hTc hnz (dd - p) (by omega)
  refine ⟨wordContent (step.P.take (p + (dd - p))), evalWord L (step.P.take (p + (dd - p))),
    evalWord_hasContent L _, ?_, E.ne_zero_arg hE⟩
  rw [cDeg_wordContent, List.length_take, step.hPlen]
  omega

/-- Bin monotonicity across one minimal split, in counting form. -/
theorem walk_bin_step_mono {d : Nat} {L : GradedLieRing d} (n A : Nat) {st : StageState L}
    {p : Nat} (step : SubexpLie.MinSplitStep L st p) (i e e' : Nat) (hi1 : 1 ≤ i)
    (hi : i < 8 * A) (heA : e ≤ A) (he'1 : 1 ≤ e') (hpe : p ≤ sP n A i e)
    (hw : step.w < p + 2 * n)
    (hpar : ∀ a, 1 ≤ a → a < e →
      SubexpLie.Fcount st (2 ^ (a * A)) (sP n A i a) < a * dD n i)
    (hchild : e' * dD n (i + 1) ≤
      SubexpLie.Fcount step.next (2 ^ (e' * A)) (sP n A (i + 1) e')) :
    e ≤ e' := by
  apply Nat.le_of_not_lt
  intro hlt
  have hpas := sP_pascal n A i e' hi (by omega)
  have hanti := sP_anti_e n A i (e' + 1) e (by omega) (by omega) heA
  have hX_le : sP n A (i + 1) e' + step.w ≤ sP n A i e' := by omega
  have hq := SubexpLie.quantile_doubling step (2 ^ (e' * A)) (sP n A (i + 1) e')
  have hmono := SubexpLie.Fcount_mono_X st (2 ^ (e' * A)) _ _ hX_le
  have hpar_lt := hpar e' he'1 hlt
  rw [dD_succ n i hi1] at hchild
  have hmul_eq : e' * (2 * dD n i) = 2 * (e' * dD n i) := by ac_rfl
  omega

/-- The slack comparison between two nodes with monotone bins. -/
theorem walk_slack_arith (A er es wr pr ws ps : Nat) (her : 1 ≤ er) (hle : er ≤ es)
    (hwr : wr < pr + 2 ^ (er * A))
    (hgap : es = 1 ∨ ps + 2 ^ ((es - 1) * A) ≤ ws) :
    wr - pr ≤ 2 ^ A * (ws - ps + 1) := by
  have hpow : 2 ^ (er * A) ≤ 2 ^ (es * A) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right A hle)
  obtain ⟨e, rfl⟩ : ∃ e, es = e + 1 := ⟨es - 1, by omega⟩
  have hsplit : 2 ^ ((e + 1) * A) = 2 ^ A * 2 ^ (e * A) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (e * A))]
  rw [show e + 1 - 1 = e by omega] at hgap
  rcases hgap with h1 | h1
  · have he0 : e = 0 := by omega
    subst he0
    rw [Nat.zero_mul, Nat.pow_zero, Nat.mul_one] at hsplit
    have h2 : 2 ^ A * 1 ≤ 2 ^ A * (ws - ps + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h2 : 2 ^ A * 2 ^ (e * A) ≤ 2 ^ A * (ws - ps + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

section Walk

variable {d : Nat} (L : GradedLieRing d) (n A : Nat)
  (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)

/-- Least qualifying bin `e ∈ [1, A]` at `(st, i)`; `1` outside the valid range. -/
noncomputable def nodeBin (st : StageState L) (i : Nat) : Nat :=
  if h : 1 ≤ A ∧ 2 * n ≤ 2 ^ (A * A) ∧ 1 ≤ i ∧ i ≤ 8 * A ∧ sP n A 1 1 < st.k then
    Classical.choose (walk_exists_min_bin L n A hDegRank h.1 h.2.1 st i h.2.2.1 h.2.2.2.1
      h.2.2.2.2)
  else 1

/-- The first `dD n i` exact-bin inputs `p ∈ [1, sP n A i e]` at bin `e = nodeBin st i`. -/
noncomputable def nodeInputs (st : StageState L) (i : Nat) : List Nat :=
  let e := nodeBin L n A hDegRank st i
  let P_in (idx : Nat) : Bool := SubexpLie.propBool
    (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ (e * A) ∧ SubexpLie.isAdmissible st w)
  let P_prev (idx : Nat) : Bool :=
    if e = 1 then false
    else SubexpLie.propBool
      (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ ((e - 1) * A) ∧ SubexpLie.isAdmissible st w)
  (((List.range (sP n A i e)).filter (fun idx => P_in idx && !P_prev idx)).map
    (· + 1)).take (dD n i)

noncomputable def nodeP (st : StageState L) (i x : Nat) : Nat :=
  (nodeInputs L n A hDegRank st i).getD x 0

noncomputable def nodeNext (st : StageState L) (i x : Nat) : StageState L :=
  if h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k then
    (SubexpLie.detMinStep L n hDegRank st (nodeP L n A hDegRank st i x) h.1 h.2).next
  else st

noncomputable def nodeW (st : StageState L) (i x : Nat) : Nat :=
  if h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k then
    (SubexpLie.detMinStep L n hDegRank st (nodeP L n A hDegRank st i x) h.1 h.2).w
  else 0

noncomputable def runFrom : StageState L → Nat → List Nat → StageState L
  | st, _, [] => st
  | st, i, x :: xs => runFrom (nodeNext L n A hDegRank st i x) (i + 1) xs

noncomputable def stAt (st0 : StageState L) (v : List Nat) (r : Nat) : StageState L :=
  runFrom L n A hDegRank st0 1 (v.take r)

noncomputable def pAt (st0 : StageState L) (v : List Nat) (r : Nat) : Nat :=
  nodeP L n A hDegRank (stAt L n A hDegRank st0 v (r - 1)) r (v.getD (r - 1) 0)

noncomputable def wAt (st0 : StageState L) (v : List Nat) (r : Nat) : Nat :=
  nodeW L n A hDegRank (stAt L n A hDegRank st0 v (r - 1)) r (v.getD (r - 1) 0)

noncomputable def binAt (st0 : StageState L) (v : List Nat) (r : Nat) : Nat :=
  nodeBin L n A hDegRank (stAt L n A hDegRank st0 v (r - 1)) r

/-! ## Node layer -/

theorem walk_nodeBin_full (st : StageState L) (i : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k) :
    1 ≤ nodeBin L n A hDegRank st i ∧ nodeBin L n A hDegRank st i ≤ A ∧
      nodeBin L n A hDegRank st i * dD n i ≤
        SubexpLie.Fcount st (2 ^ (nodeBin L n A hDegRank st i * A))
          (sP n A i (nodeBin L n A hDegRank st i)) ∧
      ∀ a, 1 ≤ a → a < nodeBin L n A hDegRank st i →
        SubexpLie.Fcount st (2 ^ (a * A)) (sP n A i a) < a * dD n i := by
  have h : 1 ≤ A ∧ 2 * n ≤ 2 ^ (A * A) ∧ 1 ≤ i ∧ i ≤ 8 * A ∧ sP n A 1 1 < st.k :=
    ⟨hA, h2n, hi1, hiu, hk⟩
  unfold nodeBin
  rw [dite_eq_left h]
  exact Classical.choose_spec (walk_exists_min_bin L n A hDegRank hA h2n st i hi1 hiu hk)

theorem nodeBin_spec (st : StageState L) (i : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k) :
    1 ≤ nodeBin L n A hDegRank st i ∧ nodeBin L n A hDegRank st i ≤ A := by
  have h := walk_nodeBin_full L n A hDegRank st i hA h2n hi1 hiu hk
  exact ⟨h.1, h.2.1⟩

theorem walk_nodeInputs_full (st : StageState L) (i : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k) :
    (nodeInputs L n A hDegRank st i).length = dD n i ∧
      (nodeInputs L n A hDegRank st i).Nodup ∧
      ∀ p ∈ nodeInputs L n A hDegRank st i, 1 ≤ p ∧
        p ≤ sP n A i (nodeBin L n A hDegRank st i) ∧
        (∃ w, p ≤ w ∧ w < p + 2 ^ (nodeBin L n A hDegRank st i * A) ∧
          SubexpLie.isAdmissible st w) ∧
        (nodeBin L n A hDegRank st i = 1 ∨ ¬ ∃ w, p ≤ w ∧
          w < p + 2 ^ ((nodeBin L n A hDegRank st i - 1) * A) ∧
          SubexpLie.isAdmissible st w) := by
  have hbin := walk_nodeBin_full L n A hDegRank st i hA h2n hi1 hiu hk
  have hex := walk_exact_bin_inputs n A st i (nodeBin L n A hDegRank st i) hiu hbin.1
    hbin.2.1 hbin.2.2.1 hbin.2.2.2
  have hlen : (nodeInputs L n A hDegRank st i).length = dD n i := by
    simp only [nodeInputs, List.length_take]
    exact Nat.min_eq_left hex.1
  have hnd : (nodeInputs L n A hDegRank st i).Nodup :=
    SubexpLie.list_nodup_take _ _ hex.2.1
  exact ⟨hlen, hnd, fun p hp => hex.2.2 p (SubexpLie.list_mem_of_mem_take _ _ p hp)⟩

theorem nodeInputs_spec (st : StageState L) (i : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k) :
    (nodeInputs L n A hDegRank st i).length = dD n i ∧
      (nodeInputs L n A hDegRank st i).Nodup ∧
      ∀ p ∈ nodeInputs L n A hDegRank st i,
        1 ≤ p ∧ p ≤ sP n A i (nodeBin L n A hDegRank st i) := by
  have h := walk_nodeInputs_full L n A hDegRank st i hA h2n hi1 hiu hk
  exact ⟨h.1, h.2.1, fun p hp => ⟨(h.2.2 p hp).1, (h.2.2 p hp).2.1⟩⟩

theorem walk_nodeP_mem (st : StageState L) (i x : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k)
    (hx : x < dD n i) :
    nodeP L n A hDegRank st i x ∈ nodeInputs L n A hDegRank st i := by
  have hfull := walk_nodeInputs_full L n A hDegRank st i hA h2n hi1 hiu hk
  have hx' : x < (nodeInputs L n A hDegRank st i).length := by rw [hfull.1]; exact hx
  unfold nodeP
  rw [SubexpLie.list_getD_eq_getElem _ x 0 hx']
  exact List.getElem_mem hx'

theorem nodeP_inj (st : StageState L) (i : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k)
    (x y : Nat) (hx : x < dD n i) (hy : y < dD n i)
    (hxy : nodeP L n A hDegRank st i x = nodeP L n A hDegRank st i y) : x = y := by
  have hfull := walk_nodeInputs_full L n A hDegRank st i hA h2n hi1 hiu hk
  have hx' : x < (nodeInputs L n A hDegRank st i).length := by rw [hfull.1]; exact hx
  have hy' : y < (nodeInputs L n A hDegRank st i).length := by rw [hfull.1]; exact hy
  unfold nodeP at hxy
  rw [SubexpLie.list_getD_eq_getElem _ x 0 hx', SubexpLie.list_getD_eq_getElem _ y 0 hy'] at hxy
  exact SubexpLie.list_nodup_getElem_inj _ hfull.2.1 x y hx' hy' hxy

theorem walk_node_input (st : StageState L) (i x : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k)
    (hx : x < dD n i) :
    1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x ≤ sP n A 1 1 ∧
      nodeP L n A hDegRank st i x < st.k ∧
      (∃ w, nodeP L n A hDegRank st i x ≤ w ∧
        w < nodeP L n A hDegRank st i x + 2 ^ (nodeBin L n A hDegRank st i * A) ∧
        SubexpLie.isAdmissible st w) ∧
      (nodeBin L n A hDegRank st i = 1 ∨ ¬ ∃ w, nodeP L n A hDegRank st i x ≤ w ∧
        w < nodeP L n A hDegRank st i x + 2 ^ ((nodeBin L n A hDegRank st i - 1) * A) ∧
        SubexpLie.isAdmissible st w) := by
  have hfull := walk_nodeInputs_full L n A hDegRank st i hA h2n hi1 hiu hk
  have hbin := nodeBin_spec L n A hDegRank st i hA h2n hi1 hiu hk
  have hmem := walk_nodeP_mem L n A hDegRank st i x hA h2n hi1 hiu hk hx
  obtain ⟨h1, h2, h3, h4⟩ := hfull.2.2 _ hmem
  have h5 := sP_le_one_one n A i (nodeBin L n A hDegRank st i) hi1 hiu hbin.1 hbin.2
  exact ⟨h1, by omega, by omega, h3, h4⟩

theorem walk_nodeNext_eq (st : StageState L) (i x : Nat)
    (h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k) :
    nodeNext L n A hDegRank st i x =
      (SubexpLie.detMinStep L n hDegRank st (nodeP L n A hDegRank st i x) h.1 h.2).next := by
  unfold nodeNext
  exact dite_eq_left h

theorem walk_nodeW_eq (st : StageState L) (i x : Nat)
    (h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k) :
    nodeW L n A hDegRank st i x =
      (SubexpLie.detMinStep L n hDegRank st (nodeP L n A hDegRank st i x) h.1 h.2).w := by
  unfold nodeW
  exact dite_eq_left h

theorem node_step (st : StageState L) (i x : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k)
    (hx : x < dD n i) :
    1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x ≤ sP n A 1 1 ∧
      nodeP L n A hDegRank st i x ≤ nodeW L n A hDegRank st i x ∧
      nodeW L n A hDegRank st i x < nodeP L n A hDegRank st i x + 2 * n ∧
      (nodeNext L n A hDegRank st i x).k + nodeW L n A hDegRank st i x = st.k ∧
      nodeW L n A hDegRank st i x <
        nodeP L n A hDegRank st i x + 2 ^ (nodeBin L n A hDegRank st i * A) ∧
      (nodeBin L n A hDegRank st i = 1 ∨
        nodeP L n A hDegRank st i x + 2 ^ ((nodeBin L n A hDegRank st i - 1) * A) ≤
          nodeW L n A hDegRank st i x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := walk_node_input L n A hDegRank st i x hA h2n hi1 hiu hk hx
  have h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k := ⟨h1, h3⟩
  rw [walk_nodeNext_eq L n A hDegRank st i x h, walk_nodeW_eq L n A hDegRank st i x h]
  have hw2n := SubexpLie.detMinStep_w_le_2n L n hDegRank st _ h.1 h.2
  obtain ⟨hkw, hadm, hminw⟩ :=
    walk_step_facts (SubexpLie.detMinStep L n hDegRank st _ h.1 h.2)
  have hpw := (SubexpLie.detMinStep L n hDegRank st _ h.1 h.2).hw_ge
  obtain ⟨w0, hw0p, hw0lt, hw0adm⟩ := h4
  have hww0 := hminw w0 hw0p hw0adm
  refine ⟨h1, h2, hpw, hw2n, hkw, by omega, ?_⟩
  rcases h5 with h5 | h5
  · exact Or.inl h5
  · exact Or.inr (Nat.le_of_not_lt fun hlt => h5 ⟨_, hpw, hlt, hadm⟩)

theorem node_tree (st : StageState L) (i x : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k)
    (hx : x < dD n i) :
    ∃ Pt : Tree d, Pt.weight = nodeW L n A hDegRank st i x ∧
      (∀ z, (nodeNext L n A hDegRank st i x).ctx.fn z = st.ctx.fn (L.br (Pt.eval L) z)) ∧
      st.U.content = cAdd Pt.content (nodeNext L n A hDegRank st i x).U.content := by
  obtain ⟨h1, -, h3, -⟩ := walk_node_input L n A hDegRank st i x hA h2n hi1 hiu hk hx
  have h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k := ⟨h1, h3⟩
  rw [walk_nodeNext_eq L n A hDegRank st i x h, walk_nodeW_eq L n A hDegRank st i x h]
  exact walk_step_tree _

theorem node_slide (st : StageState L) (i x : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k)
    (hx : x < dD n i) :
    ∀ T : Tree d, T.content = (nodeNext L n A hDegRank st i x).U.content →
      (nodeNext L n A hDegRank st i x).ctx.fn (T.eval L) ≠ L.zero →
      ∀ dd, nodeP L n A hDegRank st i x ≤ dd → dd ≤ nodeW L n A hDegRank st i x →
        ∃ (α : Content d) (q : L.A), L.hasContent α q ∧ cDeg α = dd ∧
          L.br q (T.eval L) ≠ L.zero := by
  obtain ⟨h1, -, h3, -⟩ := walk_node_input L n A hDegRank st i x hA h2n hi1 hiu hk hx
  have h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k := ⟨h1, h3⟩
  rw [walk_nodeNext_eq L n A hDegRank st i x h, walk_nodeW_eq L n A hDegRank st i x h]
  exact walk_step_slide _

theorem nodeBin_mono (st : StageState L) (i x : Nat) (hA : 1 ≤ A)
    (h2n : 2 * n ≤ 2 ^ (A * A)) (hi1 : 1 ≤ i) (hiu : i ≤ 8 * A) (hk : sP n A 1 1 < st.k)
    (hx : x < dD n i) (hi : i < 8 * A)
    (hk' : sP n A 1 1 < (nodeNext L n A hDegRank st i x).k) :
    nodeBin L n A hDegRank st i ≤
      nodeBin L n A hDegRank (nodeNext L n A hDegRank st i x) (i + 1) := by
  obtain ⟨h1, -, h3, -⟩ := walk_node_input L n A hDegRank st i x hA h2n hi1 hiu hk hx
  have h : 1 ≤ nodeP L n A hDegRank st i x ∧ nodeP L n A hDegRank st i x < st.k := ⟨h1, h3⟩
  have hb := walk_nodeBin_full L n A hDegRank st i hA h2n hi1 hiu hk
  have hb' := walk_nodeBin_full L n A hDegRank (nodeNext L n A hDegRank st i x) (i + 1) hA
    h2n (by omega) (by omega) hk'
  have hpe := ((walk_nodeInputs_full L n A hDegRank st i hA h2n hi1 hiu hk).2.2 _
    (walk_nodeP_mem L n A hDegRank st i x hA h2n hi1 hiu hk hx)).2.1
  rw [walk_nodeNext_eq L n A hDegRank st i x h] at hb' ⊢
  exact walk_bin_step_mono n A (SubexpLie.detMinStep L n hDegRank st _ h.1 h.2) i _ _ hi1 hi
    hb.2.1 hb'.1 hpe (SubexpLie.detMinStep_w_le_2n L n hDegRank st _ h.1 h.2) hb.2.2.2
    hb'.2.2.1

/-! ## Run layer -/

theorem runFrom_append_one (st : StageState L) (i : Nat) (xs : List Nat) (x : Nat) :
    runFrom L n A hDegRank st i (xs ++ [x]) =
      nodeNext L n A hDegRank (runFrom L n A hDegRank st i xs) (i + xs.length) x := by
  induction xs generalizing st i with
  | nil => simp only [List.nil_append, runFrom, List.length_nil, Nat.add_zero]
  | cons y ys ih =>
    simp only [List.cons_append, runFrom, List.length_cons]
    rw [ih, show i + 1 + ys.length = i + (ys.length + 1) by omega]

theorem walk_stAt_succ_len (st0 : StageState L) (v : List Nat) (r : Nat) (hr : r < v.length) :
    stAt L n A hDegRank st0 v (r + 1) =
      nodeNext L n A hDegRank (stAt L n A hDegRank st0 v r) (r + 1) (v.getD r 0) := by
  unfold stAt
  rw [walk_take_succ v r hr, runFrom_append_one, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hr), Nat.add_comm 1 r]

theorem stAt_succ (st0 : StageState L) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (r : Nat) (hr : r < l) :
    stAt L n A hDegRank st0 v (r + 1) =
      nodeNext L n A hDegRank (stAt L n A hDegRank st0 v r) (r + 1) (v.getD r 0) := by
  have hlen := ((SubexpLie.idxSpace_spec (dD n) 1 l v).mp hv).1
  exact walk_stAt_succ_len L n A hDegRank st0 v r (by omega)

theorem stAt_prefix (st0 : StageState L) (u w : List Nat) (r : Nat) (hr : r ≤ u.length) :
    stAt L n A hDegRank st0 (u ++ w) r = stAt L n A hDegRank st0 u r := by
  unfold stAt
  rw [List.take_append_of_le_length hr]

theorem walk_budget (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat)
    (hvb : ∀ t (ht : t < v.length), v[t]'ht < dD n (1 + t)) (hl : v.length ≤ 8 * A)
    (r : Nat) (hr : r ≤ v.length) :
    st0.k ≤ (stAt L n A hDegRank st0 v r).k + r * (sP n A 1 1 + 2 * n) ∧
      st0.k ≤ 4 * (stAt L n A hDegRank st0 v r).k ∧
      sP n A 1 1 < (stAt L n A hDegRank st0 v r).k := by
  have h4n : 4 * n ≤ sP n A 1 1 := by
    have h1 := four_n_le_hH n A hA
    have h2 := hH_le_sP n A 1 1 (by omega) hA
    omega
  have hb := budget n A h4n
  have hb_assoc := Nat.mul_assoc 4 (8 * A) (sP n A 1 1 + 2 * n)
  have hc0eq : c0 n A = 2 * (8 * A * sP n A 1 1) := Nat.mul_assoc 2 (8 * A) (sP n A 1 1)
  have h8 : 8 * sP n A 1 1 ≤ 8 * A * sP n A 1 1 :=
    Nat.mul_le_mul_right (sP n A 1 1) (by omega)
  induction r with
  | zero =>
    have h0 : stAt L n A hDegRank st0 v 0 = st0 := rfl
    have hk1 : 1 ≤ st0.k := by unfold StageState.k; omega
    rw [h0]
    omega
  | succ r ih =>
    obtain ⟨ih1, -, ih3⟩ := ih (by omega)
    have hrv : r < v.length := by omega
    have hx : v.getD r 0 < dD n (r + 1) := by
      rw [SubexpLie.list_getD_eq_getElem v r 0 hrv, Nat.add_comm r 1]
      exact hvb r hrv
    rw [walk_stAt_succ_len L n A hDegRank st0 v r hrv]
    obtain ⟨-, hp11, -, hw2n, hkw, -, -⟩ := node_step L n A hDegRank
      (stAt L n A hDegRank st0 v r) (r + 1) (v.getD r 0) hA h2n (by omega) (by omega) ih3 hx
    have hM : (r + 1) * (sP n A 1 1 + 2 * n) =
        r * (sP n A 1 1 + 2 * n) + (sP n A 1 1 + 2 * n) := Nat.succ_mul _ _
    have hle : (r + 1) * (sP n A 1 1 + 2 * n) ≤ 8 * A * (sP n A 1 1 + 2 * n) :=
      Nat.mul_le_mul_right _ (by omega)
    have hk1 : 1 ≤ (nodeNext L n A hDegRank (stAt L n A hDegRank st0 v r) (r + 1)
        (v.getD r 0)).k := by
      unfold StageState.k; omega
    omega

theorem run_budget (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (r : Nat) (hr : r ≤ l) :
    st0.k ≤ (stAt L n A hDegRank st0 v r).k + r * (sP n A 1 1 + 2 * n) ∧
      st0.k ≤ 4 * (stAt L n A hDegRank st0 v r).k ∧
      sP n A 1 1 < (stAt L n A hDegRank st0 v r).k := by
  obtain ⟨hlen, hvb⟩ := (SubexpLie.idxSpace_spec (dD n) 1 l v).mp hv
  exact walk_budget L n A hDegRank hA h2n st0 hk0 v hvb (by omega) r (by omega)

theorem run_budget_prefix (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (u : List Nat) (l' : Nat)
    (hu : u ∈ SubexpLie.idxSpace (dD n) 1 l') (hl' : l' ≤ 8 * A) :
    st0.k ≤ (runFrom L n A hDegRank st0 1 u).k + l' * (sP n A 1 1 + 2 * n) ∧
      st0.k ≤ 4 * (runFrom L n A hDegRank st0 1 u).k ∧
      sP n A 1 1 < (runFrom L n A hDegRank st0 1 u).k := by
  obtain ⟨hlen, hvb⟩ := (SubexpLie.idxSpace_spec (dD n) 1 l' u).mp hu
  have h := walk_budget L n A hDegRank hA h2n st0 hk0 u hvb (by omega) u.length (Nat.le_refl _)
  have heq : stAt L n A hDegRank st0 u u.length = runFrom L n A hDegRank st0 1 u := by
    unfold stAt
    rw [List.take_length]
  rw [heq, hlen] at h
  exact h

/-- The node facts at run position `r + 1`, read off the run prefix of length `r`. -/
theorem walk_run_pre (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (r : Nat) (hrl : r + 1 ≤ l) :
    sP n A 1 1 < (stAt L n A hDegRank st0 v r).k ∧ v.getD r 0 < dD n (r + 1) ∧
      stAt L n A hDegRank st0 v (r + 1) =
        nodeNext L n A hDegRank (stAt L n A hDegRank st0 v r) (r + 1) (v.getD r 0) := by
  obtain ⟨hlen, hvb⟩ := (SubexpLie.idxSpace_spec (dD n) 1 l v).mp hv
  have hrv : r < v.length := by omega
  refine ⟨(walk_budget L n A hDegRank hA h2n st0 hk0 v hvb (by omega) r (by omega)).2.2, ?_,
    walk_stAt_succ_len L n A hDegRank st0 v r hrv⟩
  rw [SubexpLie.list_getD_eq_getElem v r 0 hrv, Nat.add_comm r 1]
  exact hvb r hrv

theorem run_step (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (r : Nat)
    (hr1 : 1 ≤ r) (hrl : r ≤ l) :
    1 ≤ pAt L n A hDegRank st0 v r ∧ pAt L n A hDegRank st0 v r ≤ sP n A 1 1 ∧
      pAt L n A hDegRank st0 v r ≤ wAt L n A hDegRank st0 v r ∧
      wAt L n A hDegRank st0 v r < pAt L n A hDegRank st0 v r + 2 * n ∧
      (stAt L n A hDegRank st0 v r).k + wAt L n A hDegRank st0 v r =
        (stAt L n A hDegRank st0 v (r - 1)).k ∧
      wAt L n A hDegRank st0 v r <
        pAt L n A hDegRank st0 v r + 2 ^ (binAt L n A hDegRank st0 v r * A) ∧
      (binAt L n A hDegRank st0 v r = 1 ∨
        pAt L n A hDegRank st0 v r + 2 ^ ((binAt L n A hDegRank st0 v r - 1) * A) ≤
          wAt L n A hDegRank st0 v r) ∧
      1 ≤ binAt L n A hDegRank st0 v r ∧ binAt L n A hDegRank st0 v r ≤ A := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hk, hx, heq⟩ := walk_run_pre L n A hDegRank hA h2n st0 hk0 v l hv hl r' hrl
  have hbin := nodeBin_spec L n A hDegRank (stAt L n A hDegRank st0 v r') (r' + 1) hA h2n
    (by omega) (by omega) hk
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := node_step L n A hDegRank
    (stAt L n A hDegRank st0 v r') (r' + 1) (v.getD r' 0) hA h2n (by omega) (by omega) hk hx
  unfold pAt wAt binAt
  rw [show r' + 1 - 1 = r' by omega, heq]
  exact ⟨a1, a2, a3, a4, a5, a6, a7, hbin.1, hbin.2⟩

theorem run_tree (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (r : Nat)
    (hr1 : 1 ≤ r) (hrl : r ≤ l) :
    ∃ Pt : Tree d, Pt.weight = wAt L n A hDegRank st0 v r ∧
      (∀ z, (stAt L n A hDegRank st0 v r).ctx.fn z =
        (stAt L n A hDegRank st0 v (r - 1)).ctx.fn (L.br (Pt.eval L) z)) ∧
      (stAt L n A hDegRank st0 v (r - 1)).U.content =
        cAdd Pt.content (stAt L n A hDegRank st0 v r).U.content := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hk, hx, heq⟩ := walk_run_pre L n A hDegRank hA h2n st0 hk0 v l hv hl r' hrl
  unfold wAt
  rw [show r' + 1 - 1 = r' by omega, heq]
  exact node_tree L n A hDegRank _ (r' + 1) _ hA h2n (by omega) (by omega) hk hx

theorem run_slide (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (r : Nat)
    (hr1 : 1 ≤ r) (hrl : r ≤ l) :
    ∀ T : Tree d, T.content = (stAt L n A hDegRank st0 v r).U.content →
      (stAt L n A hDegRank st0 v r).ctx.fn (T.eval L) ≠ L.zero →
      ∀ dd, pAt L n A hDegRank st0 v r ≤ dd → dd ≤ wAt L n A hDegRank st0 v r →
        ∃ (α : Content d) (q : L.A), L.hasContent α q ∧ cDeg α = dd ∧
          L.br q (T.eval L) ≠ L.zero := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hk, hx, heq⟩ := walk_run_pre L n A hDegRank hA h2n st0 hk0 v l hv hl r' hrl
  unfold pAt wAt
  rw [show r' + 1 - 1 = r' by omega, heq]
  exact node_slide L n A hDegRank _ (r' + 1) _ hA h2n (by omega) (by omega) hk hx

/-- One run step does not lower the bin. -/
theorem walk_bin_succ (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (j : Nat) (hj : j + 1 + 1 ≤ l) :
    binAt L n A hDegRank st0 v (j + 1) ≤ binAt L n A hDegRank st0 v (j + 1 + 1) := by
  obtain ⟨hk, hx, heq⟩ := walk_run_pre L n A hDegRank hA h2n st0 hk0 v l hv hl j (by omega)
  have hk' := (run_budget L n A hDegRank hA h2n st0 hk0 v l hv hl (j + 1) (by omega)).2.2
  rw [heq] at hk'
  unfold binAt
  rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, heq]
  exact nodeBin_mono L n A hDegRank _ (j + 1) _ hA h2n (by omega) (by omega) hk hx (by omega) hk'

theorem run_bin_mono (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (r s : Nat)
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsl : s ≤ l) :
    binAt L n A hDegRank st0 v r ≤ binAt L n A hDegRank st0 v s := by
  have key : ∀ m, r + m ≤ l →
      binAt L n A hDegRank st0 v r ≤ binAt L n A hDegRank st0 v (r + m) := by
    intro m
    induction m with
    | zero => intro _; exact Nat.le_refl _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := walk_bin_succ L n A hDegRank hA h2n st0 hk0 v l hv hl (r + m - 1) (by omega)
      rw [show r + m - 1 + 1 = r + m by omega] at h2
      rw [show r + (m + 1) = r + m + 1 by omega]
      exact Nat.le_trans h1 h2
  have h := key (s - r) (by omega)
  rw [show r + (s - r) = s by omega] at h
  exact h

theorem run_slack (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (l : Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 l) (hl : l ≤ 8 * A) (r s : Nat)
    (hr1 : 1 ≤ r) (hrs : r < s) (hsl : s ≤ l) :
    wAt L n A hDegRank st0 v r - pAt L n A hDegRank st0 v r ≤
      2 ^ A * (wAt L n A hDegRank st0 v s - pAt L n A hDegRank st0 v s + 1) := by
  obtain ⟨-, -, -, -, -, hwr, -, hbr1, -⟩ :=
    run_step L n A hDegRank hA h2n st0 hk0 v l hv hl r hr1 (by omega)
  obtain ⟨-, -, -, -, -, -, hgap, -, -⟩ :=
    run_step L n A hDegRank hA h2n st0 hk0 v l hv hl s (by omega) hsl
  exact walk_slack_arith A _ _ _ _ _ _ hbr1
    (run_bin_mono L n A hDegRank hA h2n st0 hk0 v l hv hl r s hr1 (Nat.le_of_lt hrs) hsl)
    hwr hgap

theorem run_inj (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (u : List Nat) (l' : Nat)
    (hu : u ∈ SubexpLie.idxSpace (dD n) 1 l') (hl' : l' < 8 * A) (x y : Nat)
    (hx : x < dD n (l' + 1)) (hy : y < dD n (l' + 1))
    (hxy : nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (l' + 1) x =
      nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 u) (l' + 1) y) : x = y := by
  have hk := (run_budget_prefix L n A hDegRank hA h2n st0 hk0 u l' hu (Nat.le_of_lt hl')).2.2
  exact nodeP_inj L n A hDegRank _ (l' + 1) hA h2n (by omega) (by omega) hk x y hx hy hxy

end Walk

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
