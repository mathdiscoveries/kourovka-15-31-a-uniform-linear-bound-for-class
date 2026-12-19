/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogEvents
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogCount
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogForest
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogLocal

/-!
# Evidence at one step of a sibling path

At a path stage `r` the slot carries a surviving bracket `[U, [c, V]]`. The slide of the
step at `r` gives, for every `dd ∈ [p, w]` (`p = pAt r`, `w = wAt r`), an element of degree
`dd` keeping the bracket alive, and `hit_path` turns it into an active degree
`1 + X + dd ∈ T` with `X ∈ {0, z, q, z + q}` (`z = |V|`, `q = |U|`), i.e. `X = chan inc z q`
for one of the four channels `inc`. One channel collects at least a quarter of the
`t + 1 = w - p + 1` hits, which makes `1 + X + p` a dense left endpoint and every
`1 + X + p + t + u`, `u ≤ 2^A (t + 1)`, a dense right endpoint (`Q = 4 (1 + 2^A)`): this is
`LocalTransport.evidence`.

Core-only Lean 4, no proof placeholders, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## Counting helpers -/

/-- `dd` is a hit on channel offset `X`: `1 + X + dd ∈ T`. -/
def phit_hit (T : List Nat) (X dd : Nat) : Bool := decide (1 + X + dd ∈ T)

/-- `cnt` is monotone in the right end. -/
theorem phit_cnt_mono_right (T : List Nat) (a b b' : Nat) (h : b ≤ b') :
    cnt T a b ≤ cnt T a b' := by
  have he := cnt_filter_filter_of_imp T (fun t => decide (a ≤ t ∧ t ≤ b))
    (fun t => decide (a ≤ t ∧ t ≤ b')) (by
      intro t ht
      simp only [decide_eq_true_eq] at ht ⊢
      exact ⟨ht.1, by omega⟩)
  show (T.filter fun t => decide (a ≤ t ∧ t ≤ b)).length ≤
    (T.filter fun t => decide (a ≤ t ∧ t ≤ b')).length
  rw [← he]
  exact List.length_filter_le _ _

/-- The hits on channel `X` among `dd ∈ [p, p + t]` are distinct points of `T ∩ [a, a + t]`,
`a = 1 + X + p`. -/
theorem phit_hits_le_cnt (T : List Nat) (X p t : Nat) :
    ((List.range' p (t + 1)).filter (phit_hit T X)).length ≤
      cnt T (1 + X + p) (1 + X + p + t) := by
  have h1 : List.Pairwise (fun a b : Nat => a ≠ b)
      ((List.range' p (t + 1)).filter (phit_hit T X)) :=
    List.Pairwise.filter _ (List.nodup_range' (s := p) (n := t + 1))
  have h2 : List.Pairwise (fun a b : Nat => a ≠ b)
      (((List.range' p (t + 1)).filter (phit_hit T X)).map fun dd => 1 + X + dd) :=
    List.Pairwise.map _ (fun _ _ hab heq => hab (Nat.add_left_cancel heq)) h1
  have hsub : (((List.range' p (t + 1)).filter (phit_hit T X)).map fun dd => 1 + X + dd) ⊆
      T.filter fun y => decide (1 + X + p ≤ y ∧ y ≤ 1 + X + p + t) := by
    intro y hy
    obtain ⟨dd, hdd, hy⟩ := List.mem_map.mp hy
    have hy' : y = 1 + X + dd := hy.symm
    obtain ⟨hr, hm⟩ := List.mem_filter.mp hdd
    have hr' := List.mem_range'_1.mp hr
    have hmT : 1 + X + dd ∈ T := by
      unfold phit_hit at hm
      exact of_decide_eq_true hm
    rw [hy']
    exact List.mem_filter.mpr ⟨hmT, decide_eq_true ⟨by omega, by omega⟩⟩
  have hle := List.Nodup.length_le_of_subset h2 hsub
  rw [List.length_map] at hle
  exact hle

/-- The four channel offsets. -/
theorem phit_chan_none (z q : Nat) : chan (fun _ => false) z q = 0 := by
  simp [chan]

theorem phit_chan_z (z q : Nat) : chan (fun b => b) z q = z := by
  simp [chan]

theorem phit_chan_q (z q : Nat) : chan (fun b => !b) z q = q := by
  simp [chan]

theorem phit_chan_zq (z q : Nat) : chan (fun _ => true) z q = z + q := by
  simp [chan]

/-- A channel holding a quarter of the hits gives the evidence. -/
theorem phit_evidence (T : List Nat) (A X p t : Nat)
    (h : t + 1 ≤ 4 * cnt T (1 + X + p) (1 + X + p + t)) :
    LocalTransport.evidence (isLeftEnd (4 * (1 + 2 ^ A)) T) (isRightEnd (4 * (1 + 2 ^ A)) T)
      (2 ^ A) X p t := by
  unfold LocalTransport.evidence isLeftEnd isRightEnd
  -- `omega` loses `0 ≤ 2 ^ A` after casting, so name it.
  generalize 2 ^ A = K
  refine ⟨⟨1 + X + p + t, by omega, ?_⟩, fun u hu => ⟨1 + X + p, by omega, ?_⟩⟩
  · calc 1 + X + p + t + 1 - (1 + X + p) = t + 1 := by omega
      _ ≤ 4 * cnt T (1 + X + p) (1 + X + p + t) := h
      _ ≤ 4 * (1 + K) * cnt T (1 + X + p) (1 + X + p + t) :=
        Nat.mul_le_mul (show 4 ≤ 4 * (1 + K) by omega) (Nat.le_refl _)
  · have hm := phit_cnt_mono_right T (1 + X + p) (1 + X + p + t) (1 + X + p + t + u)
      (by omega)
    have h3 : K * (t + 1) ≤ K * (4 * cnt T (1 + X + p) (1 + X + p + t)) :=
      Nat.mul_le_mul (Nat.le_refl _) h
    calc 1 + X + p + t + u + 1 - (1 + X + p) = (t + 1) + u := by omega
      _ ≤ 4 * cnt T (1 + X + p) (1 + X + p + t) +
          K * (4 * cnt T (1 + X + p) (1 + X + p + t)) :=
        Nat.add_le_add h (Nat.le_trans hu h3)
      _ = 4 * (1 + K) * cnt T (1 + X + p) (1 + X + p + t) := by
        rw [Nat.mul_add 4 1 K, Nat.mul_one, Nat.add_mul, Nat.mul_comm 4 K, Nat.mul_assoc]
      _ ≤ 4 * (1 + K) * cnt T (1 + X + p) (1 + X + p + t + u) :=
        Nat.mul_le_mul (Nat.le_refl _) hm

/-- Pigeonhole over the four channels: if every `dd ∈ [p, p + t]` is a hit on one of the
offsets `0, z, q, z + q`, some channel carries the evidence. -/
theorem phit_core (T : List Nat) (A z q p t : Nat)
    (hhit : ∀ dd, p ≤ dd → dd ≤ p + t →
      dd + 1 ∈ T ∨ dd + z + 1 ∈ T ∨ dd + q + 1 ∈ T ∨ dd + q + z + 1 ∈ T) :
    ∃ inc : Bool → Bool,
      LocalTransport.evidence (isLeftEnd (4 * (1 + 2 ^ A)) T) (isRightEnd (4 * (1 + 2 ^ A)) T)
        (2 ^ A) (chan inc z q) p t := by
  have hcov : ∀ dd ∈ List.range' p (t + 1),
      (phit_hit T 0 dd || (phit_hit T z dd || (phit_hit T q dd || phit_hit T (z + q) dd)))
        = true := by
    intro dd hdd
    have hr := List.mem_range'_1.mp hdd
    rcases hhit dd hr.1 (by omega) with h | h | h | h
    · have hm : 1 + 0 + dd ∈ T := by rw [show 1 + 0 + dd = dd + 1 by omega]; exact h
      have hb : phit_hit T 0 dd = true := by unfold phit_hit; exact decide_eq_true hm
      simp [hb]
    · have hm : 1 + z + dd ∈ T := by rw [show 1 + z + dd = dd + z + 1 by omega]; exact h
      have hb : phit_hit T z dd = true := by unfold phit_hit; exact decide_eq_true hm
      simp [hb]
    · have hm : 1 + q + dd ∈ T := by rw [show 1 + q + dd = dd + q + 1 by omega]; exact h
      have hb : phit_hit T q dd = true := by unfold phit_hit; exact decide_eq_true hm
      simp [hb]
    · have hm : 1 + (z + q) + dd ∈ T := by
        rw [show 1 + (z + q) + dd = dd + q + z + 1 by omega]; exact h
      have hb : phit_hit T (z + q) dd = true := by unfold phit_hit; exact decide_eq_true hm
      simp [hb]
  have hl : ((List.range' p (t + 1)).filter (fun dd => phit_hit T 0 dd ||
      (phit_hit T z dd || (phit_hit T q dd || phit_hit T (z + q) dd)))).length = t + 1 := by
    rw [List.filter_eq_self.mpr hcov, List.length_range']
  have l1 := filter_or_le (List.range' p (t + 1)) (phit_hit T 0)
    (fun dd => phit_hit T z dd || (phit_hit T q dd || phit_hit T (z + q) dd))
  have l2 := filter_or_le (List.range' p (t + 1)) (phit_hit T z)
    (fun dd => phit_hit T q dd || phit_hit T (z + q) dd)
  have l3 := filter_or_le (List.range' p (t + 1)) (phit_hit T q) (phit_hit T (z + q))
  have k0 := phit_hits_le_cnt T 0 p t
  have kz := phit_hits_le_cnt T z p t
  have kq := phit_hits_le_cnt T q p t
  have kzq := phit_hits_le_cnt T (z + q) p t
  by_cases h0 : t + 1 ≤ 4 * cnt T (1 + 0 + p) (1 + 0 + p + t)
  · refine ⟨fun _ => false, ?_⟩
    rw [phit_chan_none]
    exact phit_evidence T A 0 p t h0
  by_cases hz : t + 1 ≤ 4 * cnt T (1 + z + p) (1 + z + p + t)
  · refine ⟨fun b => b, ?_⟩
    rw [phit_chan_z]
    exact phit_evidence T A z p t hz
  by_cases hq : t + 1 ≤ 4 * cnt T (1 + q + p) (1 + q + p + t)
  · refine ⟨fun b => !b, ?_⟩
    rw [phit_chan_q]
    exact phit_evidence T A q p t hq
  · refine ⟨fun _ => true, ?_⟩
    rw [phit_chan_zq]
    exact phit_evidence T A (z + q) p t (by omega)

/-! ## The stage evidence -/

theorem path_stage_evidence {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (hn : 1 ≤ n) (hA : 8 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A))
    (st0 : StageState L) (hk0 : c0 n A ≤ st0.k) (v : List Nat)
    (hv : v ∈ SubexpLie.idxSpace (dD n) 1 (8 * A)) (c : Fin d) (T : List Nat)
    (hT : ∀ deg, L.ActiveDeg c deg → deg ∈ T) (r : Nat) (hr1 : 1 ≤ r) (hr : r ≤ 8 * A)
    (U V : Tree d)
    (hpair : pairAt (stAt L n A hDegRank st0 v r).ctx (stAt L n A hDegRank st0 v r).U.content U
      (Tree.node (Tree.leaf c) V)) :
    ∃ inc : Bool → Bool,
      LocalTransport.evidence (isLeftEnd (4 * (1 + 2 ^ A)) T) (isRightEnd (4 * (1 + 2 ^ A)) T)
        (2 ^ A) (chan inc V.weight U.weight) (pAt L n A hDegRank st0 v r)
        (wAt L n A hDegRank st0 v r - pAt L n A hDegRank st0 v r) := by
  have _hn := hn
  have hA1 : 1 ≤ A := by omega
  obtain ⟨-, -, hpw, -⟩ :=
    run_step L n A hDegRank hA1 h2n st0 hk0 v (8 * A) hv (Nat.le_refl _) r hr1 hr
  unfold pairAt at hpair
  obtain ⟨hcont, hnz⟩ := hpair
  have hslide := run_slide L n A hDegRank hA1 h2n st0 hk0 v (8 * A) hv (Nat.le_refl _) r hr1 hr
    (Tree.node U (Tree.node (Tree.leaf c) V)) hcont hnz
  refine phit_core T A V.weight U.weight _ _ (fun dd h1 h2 => ?_)
  obtain ⟨α, qq, hq, hdeg, hne⟩ := hslide dd h1 (by omega)
  rcases hit_path L hq U V c hne with h | h | h | h <;> rw [hdeg] at h
  · exact Or.inl (hT _ h)
  · exact Or.inr (Or.inl (hT _ h))
  · exact Or.inr (Or.inr (Or.inl (hT _ h)))
  · exact Or.inr (Or.inr (Or.inr (hT _ h)))

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
