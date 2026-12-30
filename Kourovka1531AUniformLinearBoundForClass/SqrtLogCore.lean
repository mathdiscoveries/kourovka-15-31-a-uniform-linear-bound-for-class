/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogEvents
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogCount
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogForest
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogHalve

/-!
# Core transport contradiction: averaging, halving and the forest bound

Let `n ≥ 1`, `A ≥ 8` and `2n ≤ 2^(A*A)`, let every letter have at most `n` active output degrees,
and let `st0` be a stage state with `c0 n A ≤ st0.k` (written `k₀` below). From the terminal and
path counts (`hterm`, `hpath`) over the index space `V = idxSpace (dD n) 1 (8A)`, `core_contra`
derives `False`:

1. averaging over `V` picks `v` whose bad letters (terminal or path event) carry at most
   `2 k₀ / 2^(4A-5)` slot marks;
2. the slot content only shrinks along the run, so the unselected marks at stage `8A` are
   at most as many;
3. selected letters are closed on every stage `6A ≤ i ≤ 8A`;
4. `halving` over the stages `6A..8A` turns a long selected chain at stage `8A` into a
   path event, which selected letters do not have;
5. `forest_bound` then bounds `k_{8A} - 1` by `2·2^(2A)` times the unselected marks;
6. the budget `k₀ ≤ 4 k_{8A}`, `4n ≤ sP n A 1 1 < k_{8A}` closes the arithmetic.

Core-only Lean 4, every proof complete.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## Generic list and arithmetic helpers -/

/-- `propBool` of a disjunction is the Boolean `or`. -/
theorem core_propBool_or (P Q : Prop) :
    SubexpLie.propBool (P ∨ Q) = (SubexpLie.propBool P || SubexpLie.propBool Q) := by
  cases hP : SubexpLie.propBool P <;> cases hQ : SubexpLie.propBool Q
  · exact (SubexpLie.propBool_eq_false _).mpr fun h =>
      h.elim ((SubexpLie.propBool_eq_false P).mp hP) ((SubexpLie.propBool_eq_false Q).mp hQ)
  · exact (SubexpLie.propBool_eq_true _).mpr (Or.inr ((SubexpLie.propBool_eq_true Q).mp hQ))
  · exact (SubexpLie.propBool_eq_true _).mpr (Or.inl ((SubexpLie.propBool_eq_true P).mp hP))
  · exact (SubexpLie.propBool_eq_true _).mpr (Or.inl ((SubexpLie.propBool_eq_true P).mp hP))

/-- `N = prodD (dD n) s len` is positive for `n ≥ 1`. -/
theorem core_prodD_pos (n : Nat) (hn : 1 ≤ n) :
    ∀ s len : Nat, 0 < SubexpLie.prodD (dD n) s len
  | _, 0 => Nat.zero_lt_one
  | s, len + 1 => by
    show 0 < dD n s * SubexpLie.prodD (dD n) (s + 1) len
    have h1 : 0 < dD n s := by
      show 0 < 2 ^ (s - 1) * n
      exact Nat.mul_pos (Nat.pow_pos (by decide)) hn
    exact Nat.mul_pos h1 (core_prodD_pos n hn (s + 1) len)

/-- One letter's share of the averaged sum. -/
theorem core_sum_ite_le {α : Type} (V : List α) (p : α → Bool) (a K M : Nat)
    (h : (V.filter p).length * K ≤ M) :
    (V.map fun v => (if (!p v) = true then 0 else a) * K).sum ≤ a * M := by
  have e : ∀ W : List α,
      (W.map fun v => (if (!p v) = true then 0 else a) * K).sum = a * K * (W.filter p).length := by
    intro W
    induction W with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      cases hp : p x
      · rw [List.filter_cons_of_neg (by simp [hp])]
        have hi : (if (!false) = true then 0 else a) = 0 := by simp
        rw [hi, Nat.zero_mul, Nat.zero_add]
      · rw [List.filter_cons_of_pos hp, List.length_cons, Nat.mul_add, Nat.mul_one]
        have hi : (if (!true) = true then 0 else a) = a := by simp
        rw [hi]
        omega
  rw [e V, Nat.mul_assoc, Nat.mul_comm K]
  exact Nat.mul_le_mul_left a h

/-- Averaged sum of the unselected weights: each letter `c` is bad on at most `M / K`
vectors. -/
theorem core_avg_aux {α β : Type} (V : List α) (bad : β → α → Bool) (w : β → Nat) (K M : Nat)
    (hbad : ∀ c, (V.filter (bad c)).length * K ≤ M) (cs : List β) :
    (V.map fun v => (cs.map fun c => if (!bad c v) = true then 0 else w c).sum * K).sum ≤
      (cs.map w).sum * M := by
  induction cs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.zero_mul]
    exact Nat.le_of_eq (cnt_sum_map_zero V)
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    rw [cnt_sum_map_add]
    exact Nat.add_le_add (core_sum_ite_le V (bad c) (w c) K M (hbad c)) ih

/-- Cancel the positive factor `N`. -/
theorem core_cancel (x k N : Nat) (hN : 0 < N) (h : x * N ≤ k * (2 * N)) : x ≤ 2 * k := by
  have e : k * (2 * N) = 2 * k * N := by
    rw [Nat.mul_comm 2 k, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h (Nat.le_of_eq e)) hN

theorem core_sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x) ih

/-- `unselCount` is monotone in the content. -/
theorem core_unsel_mono {d : Nat} (sel : Fin d → Bool) (α β : Content d)
    (h : ∀ c, α c ≤ β c) : unselCount sel α ≤ unselCount sel β := by
  unfold unselCount
  apply core_sum_map_le
  intro c
  show (if sel c = true then 0 else α c) ≤ (if sel c = true then 0 else β c)
  cases sel c <;> simp [h c]

/-- The closing arithmetic of the transport proof in §3.5 of the paper. -/
theorem core_arith (A n s fv k0 k8 bs sp : Nat) (hA : 8 ≤ A) (hn : 1 ≤ n) (hs : s ≤ fv)
    (hfv : fv * 2 ^ (4 * A - 5) ≤ 2 * k0) (hfor : bs ≤ 2 * 2 ^ (2 * A) * s)
    (hk0 : k0 ≤ 4 * k8) (hk8 : k8 = 1 + bs) (hsp : sp < k8) (h4n : 4 * n ≤ sp) : False := by
  have hK : 2 ^ (2 * A) * 32 ≤ 2 ^ (4 * A - 5) := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 * A + 5 ≤ 4 * A - 5 by omega)
    have h32 : (2 : Nat) ^ 5 = 32 := by decide
    rw [Nat.pow_add, h32] at h
    exact h
  have h1 : s * 2 ^ (4 * A - 5) ≤ fv * 2 ^ (4 * A - 5) := Nat.mul_le_mul_right _ hs
  have h2 : s * (2 ^ (2 * A) * 32) ≤ s * 2 ^ (4 * A - 5) := Nat.mul_le_mul_left s hK
  have h3 : 2 * 2 ^ (2 * A) * s = 2 * (2 ^ (2 * A) * s) := Nat.mul_assoc _ _ _
  have h4 : s * (2 ^ (2 * A) * 32) = 32 * (2 ^ (2 * A) * s) :=
    calc s * (2 ^ (2 * A) * 32) = 2 ^ (2 * A) * 32 * s := Nat.mul_comm _ _
      _ = 2 ^ (2 * A) * s * 32 := Nat.mul_right_comm _ _ _
      _ = 32 * (2 ^ (2 * A) * s) := Nat.mul_comm _ _
  rw [h3] at hfor
  omega

/-! ## The run along a chosen vector -/

section Core

variable {d : Nat} (L : GradedLieRing d) (n A : Nat)
  (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)

/-- A letter is bad on `v` when its terminal or its path event holds. -/
noncomputable def core_bad (st0 : StageState L) (c : Fin d) (v : List Nat) : Bool :=
  SubexpLie.propBool (termEv L n A hDegRank st0 c v ∨ pathEv L n A hDegRank st0 c v)

/-- Union bound for the bad vectors of one letter. -/
theorem core_bad_le (st0 : StageState L) (V : List (List Nat)) (N : Nat)
    (hterm : ∀ c : Fin d, (V.filter fun v =>
        SubexpLie.propBool (termEv L n A hDegRank st0 c v)).length * 2 ^ (4 * A - 5) ≤ N)
    (hpath : ∀ c : Fin d, (V.filter fun v =>
        SubexpLie.propBool (pathEv L n A hDegRank st0 c v)).length * 2 ^ (4 * A) ≤ N)
    (c : Fin d) :
    (V.filter (core_bad L n A hDegRank st0 c)).length * 2 ^ (4 * A - 5) ≤ 2 * N := by
  have e : V.filter (core_bad L n A hDegRank st0 c) = V.filter (fun v =>
      SubexpLie.propBool (termEv L n A hDegRank st0 c v) ||
        SubexpLie.propBool (pathEv L n A hDegRank st0 c v)) :=
    congrArg (fun p => V.filter p) (funext fun v => core_propBool_or _ _)
  have hor : (V.filter (fun v =>
      SubexpLie.propBool (termEv L n A hDegRank st0 c v) ||
        SubexpLie.propBool (pathEv L n A hDegRank st0 c v))).length ≤
      (V.filter fun v => SubexpLie.propBool (termEv L n A hDegRank st0 c v)).length +
        (V.filter fun v => SubexpLie.propBool (pathEv L n A hDegRank st0 c v)).length :=
    filter_or_le V _ _
  have hK : 2 ^ (4 * A - 5) ≤ 2 ^ (4 * A) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := Nat.mul_le_mul_right (2 ^ (4 * A - 5)) hor
  rw [Nat.add_mul] at h1
  have h2 := Nat.mul_le_mul_left
    (V.filter fun v => SubexpLie.propBool (pathEv L n A hDegRank st0 c v)).length hK
  have h3 := hterm c
  have h4 := hpath c
  rw [e]
  omega

/-- The slot content only shrinks along the run. -/
theorem core_content_le (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (hv : v ∈ SubexpLie.idxSpace (dD n) 1 (8 * A))
    (c : Fin d) : ∀ r, r ≤ 8 * A →
      (stAt L n A hDegRank st0 v r).U.content c ≤ st0.U.content c := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [ev_stAt_zero]
    exact Nat.le_refl _
  | succ r ih =>
    intro hr
    obtain ⟨Pt, _, _, hct⟩ := run_tree L n A hDegRank hA h2n st0 hk0 v (8 * A) hv
      (Nat.le_refl _) (r + 1) (Nat.le_add_left 1 r) hr
    rw [Nat.add_sub_cancel] at hct
    have hc : (stAt L n A hDegRank st0 v r).U.content c =
        Pt.content c + (stAt L n A hDegRank st0 v (r + 1)).U.content c := congrFun hct c
    have := ih (by omega)
    omega

/-- The bracket tree of stage `6A + j + 1` (from `run_tree`). -/
noncomputable def core_P (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (hv : v ∈ SubexpLie.idxSpace (dD n) 1 (8 * A))
    (j : Nat) : Tree d :=
  if h : 6 * A + j + 1 ≤ 8 * A then
    Classical.choose (run_tree L n A hDegRank hA h2n st0 hk0 v (8 * A) hv (Nat.le_refl _)
      (6 * A + j + 1) (Nat.le_add_left 1 (6 * A + j)) h)
  else Tree.leaf st0.b0

theorem core_P_spec (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (hv : v ∈ SubexpLie.idxSpace (dD n) 1 (8 * A))
    (j : Nat) (hj : j < 2 * A) :
    (core_P L n A hDegRank hA h2n st0 hk0 v hv j).weight =
        wAt L n A hDegRank st0 v (6 * A + j + 1) ∧
      (∀ z, (stAt L n A hDegRank st0 v (6 * A + (j + 1))).ctx.fn z =
        (stAt L n A hDegRank st0 v (6 * A + j)).ctx.fn
          (L.br ((core_P L n A hDegRank hA h2n st0 hk0 v hv j).eval L) z)) ∧
      (stAt L n A hDegRank st0 v (6 * A + j)).U.content =
        cAdd (core_P L n A hDegRank hA h2n st0 hk0 v hv j).content
          (stAt L n A hDegRank st0 v (6 * A + (j + 1))).U.content := by
  have h : 6 * A + j + 1 ≤ 8 * A := by omega
  have hs := Classical.choose_spec (run_tree L n A hDegRank hA h2n st0 hk0 v (8 * A) hv
    (Nat.le_refl _) (6 * A + j + 1) (Nat.le_add_left 1 (6 * A + j)) h)
  simp only [Nat.add_sub_cancel] at hs
  unfold core_P
  rw [dite_eq_left h, show 6 * A + (j + 1) = 6 * A + j + 1 from (Nat.add_assoc _ _ _).symm]
  exact hs

/-- Halving plus the forest bound at stage `8A`, for the letters that are not bad on `v`. -/
theorem core_forest (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (v : List Nat) (hv : v ∈ SubexpLie.idxSpace (dD n) 1 (8 * A)) :
    (stAt L n A hDegRank st0 v (8 * A)).bs.length ≤
      2 * 2 ^ (2 * A) * unselCount (fun c => !core_bad L n A hDegRank st0 c v)
        (stAt L n A hDegRank st0 v (8 * A)).U.content := by
  have hnot : ∀ c, (!core_bad L n A hDegRank st0 c v) = true →
      ¬ termEv L n A hDegRank st0 c v ∧ ¬ pathEv L n A hDegRank st0 c v := by
    intro c hc
    have hb : core_bad L n A hDegRank st0 c v = false := by
      revert hc
      cases core_bad L n A hDegRank st0 c v <;> decide
    unfold core_bad at hb
    have h' := (SubexpLie.propBool_eq_false _).mp hb
    exact ⟨fun ht => h' (Or.inl ht), fun hp => h' (Or.inr hp)⟩
  have hInC : ∀ i, 6 * A ≤ i → i ≤ 8 * A → ∀ c, (!core_bad L n A hDegRank st0 c v) = true →
      InC (stAt L n A hDegRank st0 v i).ctx (stAt L n A hDegRank st0 v i).U.content
        (Tree.leaf c) := by
    intro i hi1 hi2 c hc
    exact Classical.byContradiction fun h => (hnot c hc).1 ⟨i, hi1, hi2, h⟩
  have hno : ∀ (x y : Tree d) (xs : List (Fin d)),
      (∀ c ∈ xs, (!core_bad L n A hDegRank st0 c v) = true) → 2 ^ (2 * A) ≤ xs.length →
      ¬ pairAt (stAt L n A hDegRank st0 v (8 * A)).ctx
        (stAt L n A hDegRank st0 v (8 * A)).U.content x (treeRight (xs.map Tree.leaf) y) := by
    intro x y xs hxs hlong hp
    have e8 : 8 * A = 6 * A + 2 * A := by omega
    rw [e8] at hp
    obtain ⟨c, hc, z, hz1, hz2⟩ := halving L (2 * A)
      (fun j => (stAt L n A hDegRank st0 v (6 * A + j)).ctx)
      (fun j => (stAt L n A hDegRank st0 v (6 * A + j)).U.content)
      (core_P L n A hDegRank hA h2n st0 hk0 v hv)
      (fun j hj z => (core_P_spec L n A hDegRank hA h2n st0 hk0 v hv j hj).2.1 z)
      (fun j hj => (core_P_spec L n A hDegRank hA h2n st0 hk0 v hv j hj).2.2)
      (fun c => !core_bad L n A hDegRank st0 c v)
      (fun j hj c hc => hInC (6 * A + j) (Nat.le_add_right _ _) (by omega) c hc)
      x y xs hxs hlong hp
    apply (hnot c hc).2
    refine ⟨z, fun j hj => hz1 j hj, fun j hj => ?_⟩
    rw [← (core_P_spec L n A hDegRank hA h2n st0 hk0 v hv j hj).1]
    exact hz2 j hj
  exact forest_bound L (stAt L n A hDegRank st0 v (8 * A)).ctx
    (stAt L n A hDegRank st0 v (8 * A)).U.content (fun c => !core_bad L n A hDegRank st0 c v)
    (fun c hc => hInC (8 * A) (by omega) (Nat.le_refl _) c hc)
    (2 ^ (2 * A)) Nat.one_le_two_pow hno
    (stAt L n A hDegRank st0 v (8 * A)).b0 (stAt L n A hDegRank st0 v (8 * A)).bs rfl
    (stAt L n A hDegRank st0 v (8 * A)).hnz

end Core

/-! ## The contradiction -/

theorem core_contra {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (hn : 1 ≤ n) (hA : 8 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A))
    (st0 : StageState L) (hk0 : c0 n A ≤ st0.k)
    (hterm : ∀ c : Fin d, ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        SubexpLie.propBool (termEv L n A hDegRank st0 c v)).length * 2 ^ (4 * A - 5) ≤
      SubexpLie.prodD (dD n) 1 (8 * A))
    (hpath : ∀ c : Fin d, ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        SubexpLie.propBool (pathEv L n A hDegRank st0 c v)).length * 2 ^ (4 * A) ≤
      SubexpLie.prodD (dD n) 1 (8 * A)) :
    False := by
  have hA1 : 1 ≤ A := by omega
  have hNpos := core_prodD_pos n hn 1 (8 * A)
  have hVlen := SubexpLie.idxSpace_length (dD n) 1 (8 * A)
  have hVne : SubexpLie.idxSpace (dD n) 1 (8 * A) ≠ [] := by
    intro h
    rw [h, List.length_nil] at hVlen
    omega
  have hsum := core_avg_aux (SubexpLie.idxSpace (dD n) 1 (8 * A)) (core_bad L n A hDegRank st0)
    st0.U.content (2 ^ (4 * A - 5)) (2 * SubexpLie.prodD (dD n) 1 (8 * A))
    (core_bad_le L n A hDegRank st0 _ _ hterm hpath) (List.finRange d)
  obtain ⟨v, hv, hav⟩ := exists_le_average _ hVne _ _ hsum
  have hk : ((List.finRange d).map st0.U.content).sum = st0.k :=
    (Tree.cDeg_content st0.U).trans (StageState.U_weight st0)
  rw [hVlen, hk] at hav
  have hfv : unselCount (fun c => !core_bad L n A hDegRank st0 c v) st0.U.content *
      2 ^ (4 * A - 5) ≤ 2 * st0.k := core_cancel _ _ _ hNpos hav
  have hmono : unselCount (fun c => !core_bad L n A hDegRank st0 c v)
      (stAt L n A hDegRank st0 v (8 * A)).U.content ≤
      unselCount (fun c => !core_bad L n A hDegRank st0 c v) st0.U.content :=
    core_unsel_mono _ _ _ fun c =>
      core_content_le L n A hDegRank hA1 h2n st0 hk0 v hv c (8 * A) (Nat.le_refl _)
  have hfor := core_forest L n A hDegRank hA1 h2n st0 hk0 v hv
  have hbud := run_budget L n A hDegRank hA1 h2n st0 hk0 v (8 * A) hv (Nat.le_refl _) (8 * A)
    (Nat.le_refl _)
  have h4n : 4 * n ≤ sP n A 1 1 :=
    Nat.le_trans (four_n_le_hH n A hA1) (hH_le_sP n A 1 1 (by omega) (by omega))
  exact core_arith A n _ _ _ _ _ _ hA hn hmono hfv hfor hbud.2.1 rfl hbud.2.2 h4n

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
