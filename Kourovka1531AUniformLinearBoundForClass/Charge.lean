/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.Depth

/-!
Two parts of the root-game charging argument. The upper argument charges exceptions
before the split and counts disjoint blocks. For the numerical lower
example we prove subset selection with one perturbation per binary digit.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.Charge

open Kourovka1531AUniformLinearBoundForClass.Depth

variable {α β : Type}

def flag (e : β → Bool) (b : β) : Nat := if e b then 1 else 0

def update (G : Nat) (w : β → Nat) (e : β → Bool) (b : β) : Nat :=
  if e b then G * w b else w b

/-- No information about the split or any future cover is an input. -/
theorem pick (ps : List α) (bs : List β) (w : β → Nat)
    (e : α → β → Bool) (G K D : Nat) (hn : ps ≠ [])
    (cap : ∀ b, total ps (fun p => flag (e p) b) ≤ D)
    (room : 2*K*G*D ≤ ps.length) :
    ∃ p ∈ ps, 2*K * total bs (update G w (e p)) ≤
      2*K * total bs w + total bs w := by
  have bound : total ps (fun p => 2*K*G * cost bs w (flag (e p))) ≤
      ps.length * total bs w := by
    rw [total_mul]
    have hi := incidences ps bs w (fun p => flag (e p)) D cap
    have hu := Nat.mul_le_mul_left (2*K*G) hi
    rw [← Nat.mul_assoc] at hu
    exact Nat.le_trans hu (Nat.mul_le_mul_right _ room)
  obtain ⟨p, hp, h⟩ := average ps _ _ bound hn
  refine ⟨p, hp, ?_⟩
  have plus : total bs (update G w (e p)) ≤
      total bs w + G * cost bs w (flag (e p)) := by
    unfold cost
    rw [← total_mul, ← total_add]
    apply total_le
    intro b
    cases he : e p b <;> simp [update, flag, he]
  have hmul := Nat.mul_le_mul_left (2*K) plus
  rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
  exact Nat.le_trans hmul (Nat.add_le_add_left h _)

theorem budget (W : Nat → Nat) (K m : Nat) (hk : 0 < K) (hm : m ≤ K)
    (step : ∀ i < m, 2*K * W (i+1) ≤ 2*K * W i + W i) :
    W m ≤ 2 * W 0 := by
  have line (i : Nat) (hi : i ≤ m) : K * W i ≤ K * W 0 + i * W 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have own := Nat.mul_le_mul_right (W 0) (show i ≤ K by omega)
      have le : W i ≤ 2 * W 0 := by
        apply Nat.le_of_mul_le_mul_left _ hk
        rw [Nat.mul_left_comm K 2]
        omega
      have now := step i hi
      rw [Nat.mul_assoc, Nat.mul_assoc] at now
      rw [Nat.succ_mul]
      omega
  have last := line m (Nat.le_refl _)
  have own := Nat.mul_le_mul_right (W 0) hm
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.mul_left_comm K 2]
  omega

/-- An internal rise charges at least one endpoint inside the block. -/
theorem block_hit (R A s : Nat) (N : Nat → Nat) (e : Nat → Bool)
    (hr : 0 < R) (ha : 0 < A) (low : 1 ≤ N (s+A)) (high : N s ≤ R^A)
    (rise : ∀ j, s ≤ j → j < s+A → N j ≤ R * N (j+1) →
      e j = true ∨ e (j+1) = true) :
    ∃ j, s ≤ j ∧ j ≤ s+A ∧ e j = true := by
  apply Classical.byContradiction
  intro bad
  have drop (i : Nat) (hi : i < A) : R * N (s+i+1) < N (s+i) := by
    apply Nat.lt_of_not_ge
    intro h
    rcases rise (s+i) (by omega) (by omega) h with h' | h'
    · exact bad ⟨s+i, by omega, by omega, h'⟩
    · exact bad ⟨s+i+1, by omega, by omega, h'⟩
  have dec (d : Nat) (hd : d ≤ A) : R^d * N (s+d) + d ≤ N s := by
    induction d with
    | zero => simp
    | succ d ih =>
      have prev := ih (by omega)
      have lt := Nat.mul_lt_mul_of_pos_left (drop d hd) (show 0 < R^d from Nat.pow_pos hr)
      rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.add_assoc s d 1]
      omega
  have z := dec A (Nat.le_refl _)
  have le := Nat.mul_le_mul_left (R^A) low
  rw [Nat.mul_one] at le
  omega

theorem mass_member (bs : List β) (b : β) (w : β → Nat) (hb : b ∈ bs) :
    w b ≤ total bs w := by
  induction bs with
  | nil => simp at hb
  | cons a bs ih =>
    change w b ≤ w a + total bs w
    rcases List.mem_cons.mp hb with he | hm
    · rw [he]
      omega
    · have := ih hm
      omega

/-- Each of the first H blocks ends strictly before the next start.
The sentinel s H bounds the last hit. Gaps between blocks are allowed. -/
theorem accumulate (G A H : Nat) (s : Nat → Nat) (w : Nat → Nat)
    (gap : ∀ i < H, s i + A < s (i+1))
    (mono : ∀ i j, i ≤ j → j ≤ s H → w i ≤ w j)
    (hit : ∀ i < H, ∃ j, s i ≤ j ∧ j ≤ s i+A ∧ G * w j ≤ w (j+1)) :
    G^H * w 0 ≤ w (s H) := by
  induction H with
  | zero => simpa using mono 0 (s 0) (Nat.zero_le _) (Nat.le_refl _)
  | succ H ih =>
    have last := gap H (Nat.lt_succ_self _)
    have prev := ih (fun i hi => gap i (by omega))
      (fun i j hij hj => mono i j hij (by omega)) (fun i hi => hit i (by omega))
    obtain ⟨j, lo, up, mul⟩ := hit H (Nat.lt_succ_self _)
    have grow := Nat.le_trans prev (mono (s H) j lo (by omega))
    rw [Nat.pow_succ, Nat.mul_comm (G^H), Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left G grow)
      (Nat.le_trans mul (mono (j+1) (s (H+1)) (by omega) (Nat.le_refl _)))

theorem start_le (s : Nat → Nat) (H A : Nat)
    (gap : ∀ i < H, s i + A < s (i+1)) (i : Nat) (hi : i ≤ H) : s i ≤ s H := by
  induction H with
  | zero => simp [show i = 0 by omega]
  | succ h ih =>
    by_cases he : i = h+1
    · simp [he]
    have g := gap h (Nat.lt_succ_self _)
    have z := ih (fun j hj => gap j (by omega)) (by omega)
    omega

/-- The intervals and the label may be selected after seeing the entire run. -/
theorem packing (bs : List β) (b : β) (hb : b ∈ bs)
    (R A G K H : Nat) (N s : Nat → Nat) (w : Nat → β → Nat)
    (e : Nat → β → Bool) (hr : 0 < R) (ha : 0 < A) (hg : 1 ≤ G) (hk : 0 < K)
    (init : w 0 b = 1) (length : s H ≤ K)
    (next : ∀ j < s H, w (j+1) = update G (w j) (e j))
    (light : ∀ j < s H, 2*K * total bs (update G (w j) (e j)) ≤
      2*K * total bs (w j) + total bs (w j))
    (gap : ∀ i < H, s i + A < s (i+1))
    (low : ∀ i < H, 1 ≤ N (s i+A)) (high : ∀ i < H, N (s i) ≤ R^A)
    (rise : ∀ i < H, ∀ j, s i ≤ j → j < s i+A →
      N j ≤ R * N (j+1) → e j b = true ∨ e (j+1) b = true) :
    G^H ≤ 2 * total bs (w 0) := by
  have cap := budget (fun j => total bs (w j)) K (s H) hk length
    (fun j hj => by rw [next j hj]; exact light j hj)
  have mono (i j : Nat) (hij : i ≤ j) (hj : j ≤ s H) : w i b ≤ w j b := by
    induction j with
    | zero => simp [show i = 0 by omega]
    | succ j ih =>
      by_cases he : i = j+1
      · simp [he]
      have prev := ih (by omega) (by omega)
      rw [next j hj]
      unfold update
      split
      · have hu := Nat.mul_le_mul_right (w j b) hg
        rw [Nat.one_mul] at hu
        exact Nat.le_trans prev hu
      · exact prev
  have hits (i : Nat) (hi : i < H) :
      ∃ j, s i ≤ j ∧ j ≤ s i+A ∧ G * w j b ≤ w (j+1) b := by
    obtain ⟨j, lo, up, he⟩ := block_hit R A (s i) N (fun j => e j b)
      hr ha (low i hi) (high i hi) (rise i hi)
    have bound := start_le s H A gap (i+1) hi
    have g := gap i hi
    refine ⟨j, lo, up, ?_⟩
    rw [next j (by omega)]
    simp [update, he]
  have hw := accumulate G A H s (fun j => w j b) gap mono hits
  rw [init, Nat.mul_one] at hw
  exact Nat.le_trans hw (Nat.le_trans (mass_member bs b (w (s H)) hb) cap)

/-- The s singleton weights sorted from high to low binary digit.
Members are indexed even if two perturbed weights happen to coincide. -/
inductive Digits (D : Nat) : Nat → List Nat → Prop where
  | nil : Digits D 0 []
  | add {s : Nat} {ws : List Nat} (old : Digits D s ws)
      (k e : Nat) (small : e ≤ 1) :
      Digits D (s+1) ((k*D + 2^s + e) :: ws)

theorem binary {D s : Nat} {ws : List Nat} (digits : Digits D s ws)
    (x : Nat) (hx : x < 2^s) :
    ∃ ys : List Nat, ys.Sublist ws ∧ ∃ k e : Nat, e ≤ s ∧ ys.sum = k*D + x + e := by
  induction digits generalizing x with
  | nil =>
    simp only [Nat.pow_zero] at hx
    exact ⟨[], .slnil, 0, 0, Nat.le_refl _, by simp [show x = 0 by omega]⟩
  | @add s tail old k e small ih =>
    by_cases lo : x < 2^s
    · obtain ⟨ys, hys, a, b, hb, hs⟩ := ih x lo
      exact ⟨ys, .cons _ hys, a, b, by omega, hs⟩
    · rw [Nat.pow_succ] at hx
      obtain ⟨ys, hys, a, b, hb, hs⟩ := ih (x-2^s) (by omega)
      refine ⟨_ :: ys, .cons_cons _ hys, k+a, e+b, by omega, ?_⟩
      rw [List.sum_cons, hs, Nat.add_mul]
      omega

theorem pivot {s : Nat} {ws : List Nat} (digits : Digits (2^s) s ws)
    (r : Nat) :
    ∃ ys : List Nat, ys.Sublist ws ∧ (r + 1 + ys.sum) % (2^s) ≤ s := by
  have pos : 0 < 2^s := Nat.pow_pos (by decide)
  have hm := Nat.mod_lt r pos
  have hd := Nat.mod_add_div r (2^s)
  obtain ⟨ys, hy, k, e, he, eq⟩ :=
    binary digits (2^s-1-r%(2^s)) (by omega)
  refine ⟨ys, hy, ?_⟩
  have splitEq : r + 1 + ys.sum = e + 2^s * (r / (2^s) + k + 1) := by
    rw [eq, Nat.mul_succ, Nat.mul_add, Nat.mul_comm k]
    omega
  rw [splitEq, Nat.add_mul_mod_self_left]
  exact Nat.le_trans (Nat.mod_le _ _) he

/-- A fixed additive outer context suffices. In the application P is
the chosen parent prefix, and [X,Y] is a surviving child realization.
The two alternatives have left weights w+v and v, respectively. -/
theorem transfer {L : Type} [Add L] [Zero L] (br : L → L → L)
    (jac : ∀ p x y, br p (br x y) = br (br p x) y + br x (br p y))
    (F : L → L) (add : ∀ x y, F (x+y) = F x + F y)
    (zero : (0 : L) + 0 = 0) (P X Y : L)
    (h : F (br P (br X Y)) ≠ 0) :
    F (br (br P X) Y) ≠ 0 ∨ F (br X (br P Y)) ≠ 0 := by
  rw [jac, add] at h
  by_cases a : F (br (br P X) Y) = 0
  · right
    intro b
    exact h (by rw [a, b, zero])
  · exact .inl a


end Kourovka1531AUniformLinearBoundForClass.Charge
