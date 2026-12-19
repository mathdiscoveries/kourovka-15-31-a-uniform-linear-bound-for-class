/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
Weighted selection and growth for depth-charging bounds. The geometric covering
of dense intervals and the Lie inputs are separate hand arguments.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.Depth

variable {α β : Type}

def total (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem total_mul (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    omega

theorem total_le (xs : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

def cost (bs : List β) (w : β → Nat) (e : β → Nat) :=
  total bs (fun b => w b * e b)

/-- Count exceptional weight over all possible inputs. -/
theorem incidences (ps : List α) (bs : List β) (w : β → Nat)
    (e : α → β → Nat) (D : Nat)
    (cap : ∀ b, total ps (fun p => e p b) ≤ D) :
    total ps (fun p => cost bs w (e p)) ≤ D * total bs w := by
  induction bs with
  | nil =>
    have h0 (xs : List α) : total xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact (Nat.zero_add _).trans ih
    change total ps (fun _ => 0) ≤ D * 0
    rw [h0, Nat.mul_zero]
    exact Nat.le_refl _
  | cons b bs ih =>
    change total ps (fun p => w b * e p b + cost bs w (e p)) ≤
      D * (w b + total bs w)
    rw [total_add, total_mul, Nat.mul_add, Nat.mul_comm (w b)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (cap b)) ih

theorem average (ps : List α) (f : α → Nat) (v : Nat)
    (h : total ps f ≤ ps.length * v) (hn : ps ≠ []) :
    ∃ p ∈ ps, f p ≤ v := by
  apply Classical.byContradiction
  intro no
  have bad : ∀ p ∈ ps, v < f p := fun p hp =>
    Nat.lt_of_not_ge (fun le => no ⟨p,hp,le⟩)
  have lower (xs : List α) (hx : ∀ p ∈ xs, v < f p) :
      xs.length * (v+1) ≤ total xs f := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (hx x (by simp)) (ih (fun p hp => hx p (by simp [hp])))
  have len : 0 < ps.length := List.length_pos_iff.mpr hn
  have := lower ps bad
  rw [Nat.mul_succ] at this
  omega

theorem light_input (ps : List α) (bs : List β) (w : β → Nat)
    (e : α → β → Nat) (D s : Nat)
    (cap : ∀ b, total ps (fun p => e p b) ≤ D)
    (size : ps.length = 16*s*D) (hn : ps ≠ []) :
    ∃ p ∈ ps, 16*s * cost bs w (e p) ≤ total bs w := by
  apply average ps (fun p => 16*s * cost bs w (e p)) (total bs w) _ hn
  rw [total_mul, size, Nat.mul_assoc (16*s)]
  exact Nat.mul_le_mul_left _ (incidences ps bs w e D cap)

/-- Credit for an entire selected level, including the preceding test
which could have doubled since it was made. -/
theorem charge (bs : List β) (v w old now hit : β → Nat) (s : Nat)
    (mono : ∀ b, v b ≤ w b) (twice : ∀ b, w b ≤ 2 * v b)
    (smallOld : 16*s * cost bs v old ≤ total bs v)
    (smallNow : 16*s * cost bs w now ≤ total bs w)
    (cover : ∀ b, hit b ≤ old b + now b) :
    4*s * total bs (fun b => w b + w b * hit b) ≤
      4*s * total bs w + total bs w := by
  have inc : cost bs w hit ≤ 2 * cost bs v old + cost bs w now := by
    unfold cost
    rw [← total_mul, ← total_add]
    apply total_le
    intro b
    have h := Nat.mul_le_mul_left (w b) (cover b)
    rw [Nat.mul_add] at h
    have u := Nat.mul_le_mul_right (old b) (twice b)
    rw [Nat.mul_assoc] at u
    exact Nat.le_trans h (Nat.add_le_add_right u _)
  have h := Nat.mul_le_mul_left (16*s) inc
  rw [Nat.mul_add, Nat.mul_left_comm (16*s) 2] at h
  have hv := total_le bs v w mono
  rw [total_add, Nat.mul_add]
  change 4*s * total bs w + 4*s * cost bs w hit ≤ _
  simp only [Nat.mul_assoc] at smallOld smallNow h ⊢
  omega

theorem one_block (W : Nat → Nat) (s t : Nat) (hs : 0 < s)
    (step : ∀ i, 4*s * W (i+1) ≤ 4*s * W i + W i) :
    W (t + 2*s) ≤ 2 * W t := by
  have partialBound (j : Nat) (hj : j ≤ 2*s) :
      (4*s-j) * W (t+j) ≤ 4*s * W t := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have g := step (t+j)
      have mono := Nat.mul_le_mul_right (W (t+j)) (show 4*s-j.succ ≤ 4*s by omega)
      have z := Nat.mul_le_mul_left (4*s-j.succ) g
      rw [Nat.mul_add, Nat.mul_left_comm _ (4*s), Nat.mul_left_comm _ (4*s)] at z
      have he : 4*s-j = (4*s-j.succ)+1 := by omega
      rw [he, Nat.succ_mul] at prev
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*s by omega)
      have u := Nat.mul_le_mul_left (4*s) prev
      rw [Nat.mul_add] at u
      change 4*s * ((4*s-j.succ) * W (t+j+1)) ≤ 4*s * (4*s * W t)
      omega
  have h := partialBound (2*s) (Nat.le_refl _)
  rw [show 4*s-2*s = 2*s by omega, show 4*s = 2*s*2 by omega,
      Nat.mul_assoc (2*s)] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

theorem quota (W : Nat → Nat) (s H hits : Nat) (hs : 0 < s)
    (init : W 0 < 2^H)
    (step : ∀ i, 4*s * W (i+1) ≤ 4*s * W i + W i)
    (member : 2^hits ≤ W (2*s*H)) : hits < 2*H := by
  have bound (j : Nat) : W (2*s*j) ≤ W 0 * 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      exact Nat.le_trans (one_block W s _ hs step) (Nat.mul_le_mul_left 2 ih)
  have u := Nat.mul_lt_mul_of_pos_right init (show 0 < (2:Nat)^H from Nat.pow_pos (by decide))
  rw [← Nat.pow_add, ← Nat.two_mul] at u
  have lt := Nat.lt_of_le_of_lt (Nat.le_trans member (bound H)) u
  exact Nat.lt_of_not_ge (fun ge => Nat.not_le_of_gt lt
    (Nat.pow_le_pow_right (by decide) ge))

/-- The two-for-one contraction for exposed roots. An old root surviving
unchanged is forbidden, so each root without a new mark needs two
different old roots. -/
theorem root_cap (D : Nat) (pos : 0 < D) (q : Nat → Nat)
    (new : ∀ t, t < D → q t ≤ t)
    (merge : ∀ t, D ≤ t → 2*q t ≤ 2*D + q (t-D)) :
    ∀ t, q t ≤ 2*D := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < D
    · have := new t h
      omega
    · have := merge t (by omega)
      have := ih (t-D) (by omega)
      omega


end Kourovka1531AUniformLinearBoundForClass.Depth
