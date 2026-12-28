/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.RecordsLie
public import Kourovka1531AUniformLinearBoundForClass.SubexpLie

/-!
End-to-end pure-kernel Lean 4 formalization of the unconditional sub-exponential
class bound `word.length < n * 2 ^ (5 * A ^ 2)` (with improved universal constant
`5` vs `6` from `SubexpLie.lean`) for EVERY pair of integers `n >= 1` and `A >= 1`
satisfying `2 * n <= 2 ^ (A ^ 3)`, every characteristic-free content-graded
alternating Lie ring `L : GradedLieRing d` (valid over any field including char 2,
and over Z) with per-generator active-output budgets `|H_b| <= n` (`hRank`), and
every nonzero left-normed word `word : List (Fin d)` using all `d` generators
(`hall : ∀ b : Fin d, b ∈ word`, `hnz : evalWord L word ≠ L.zero`).

Asymptotic note (outside Lean): optimizing `A` as a function of `n` yields
`c <= n * exp(O((log n)^(2/3)))`.

Architecture (implementing median-resolution window decoding on top of `SubexpLie.lean` with
zero duplication of the Jacobi transfer / minimal-split sliding / backward decoding
machinery):
  1. Pure-`Nat` schedule for `5 * A^2` (`A >= 6`):
       `u5 A = 4 * A^2 - 3 * A`, `s0_5 A = 3 * A^2 - A - 3`, `L5 A = 2 * A - 2`,
       `M5 A = A^2 - 4 * A + 7`, `sch5P A n i d = (u + 1 - i) * (u + 1)^(A - d) * A * 2^(u - 1) * n`,
       exact per-step slot budget `budget5`, and `A >= 6` forcing (`5 * A^2 + 1 <= A^3`).
  2. Deterministic monotone-bin walk `runWalk5` reusing `SubexpLie.detMinStep`,
     `SubexpLie.quantile_doubling`, `SubexpLie.Fcount`, `SubexpLie.idxSpace`.
  3. Median-resolution backward window decoding (`decode_window_profile_median`):
     tags each window trajectory by `(b_end, q, qs)` where `W = 2 ^ (prof[len / 2] * A^2)`
     is the window median resolution, `q = (st.k - endSt.k) / W`, and
     `qs[t] = (w_{t+1} - p_{t+1}) / W < 2 ^ (x_{t+1} - Y)` (`0 <= t < len - 1`),
     giving `mids.length <= n^len * (len + 1) * len^len * sch5H A n * 2^(len*(len-1)/2 + (len-1)*A^2 + profMedSum (A^2) prof)`.
  4. Odd-length median-window overlap bound (`median_overlap_odd_le`, exact edge
     coefficient `(A - 2) * (A - 1)`) and pure-`Nat` polynomial closure for all `A >= 6`
     (`3600 < 3629` at `A = 6`, strictly positive shifted polynomial in `t = A - 6`),
     proving `subexp_five_lie`: `word.length < n * 2 ^ (5 * A ^ 2)`.

Imports only `RecordsLie` and `SubexpLie` (zero Mathlib imports), 0 sorry,
0 native_decide, 0 _private, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SubexpFiveLie

open Kourovka1531AUniformLinearBoundForClass.RecordsLie
open Kourovka1531AUniformLinearBoundForClass.SubexpLie

/-! ## 1. Pure-`Nat` `5 * A^2` Schedule, Slot Fit, and Polynomial Closure (`A >= 6`) -/

def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

theorem absDiff_self (a : Nat) : absDiff a a = 0 := by
  unfold absDiff; omega

theorem absDiff_of_le (a b : Nat) (h : a ≤ b) : absDiff a b = b - a := by
  unfold absDiff; omega

theorem absDiff_of_ge (a b : Nat) (h : b ≤ a) : absDiff a b = a - b := by
  unfold absDiff; omega

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

theorem total_eq_range_sum (f : Nat → Nat) (n : Nat) :
    total f n = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih]

theorem total_eq (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

theorem total_le (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self n))

theorem total_const (c n : Nat) : total (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, total, ih]; omega

theorem total_mul_right (f : Nat → Nat) (c n : Nat) :
    total (fun i => f i * c) n = total f n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Nat.add_mul]

theorem total_split (f : Nat → Nat) (a b : Nat) :
    total f (a + b) = total f a + total (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, total, total, ih, Nat.add_assoc]

theorem total_swap (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (fun j => f i j) n) m =
    total (fun j => total (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [total]
    have h0 : total (fun _ => 0) n = 0 := by rw [total_const]; simp
    exact h0.symm
  | succ m ih =>
    simp only [total, ih, ← total_add]

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem two_mul_tri (n : Nat) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add, ih]
    have h1 : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := (Nat.add_mul n 2 (n + 1)).symm
    rw [h1, Nat.mul_comm]

theorem tri_eq_div2 (n : Nat) : tri n = (n + 1) * n / 2 := by
  have h := two_mul_tri n
  rw [Nat.mul_comm n (n + 1)] at h
  omega

theorem telescoping (x : Nat → Nat) (mono : ∀ i, x i ≤ x (i + 1)) (a n : Nat) :
    total (fun k => x (a + k + 1) - x (a + k)) n + x a = x (a + n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have h1 : x (a + n) ≤ x (a + n + 1) := mono (a + n)
    have h2 : a + (n + 1) = a + n + 1 := by omega
    rw [h2]; omega

theorem mono_le (x : Nat → Nat) (mono : ∀ i, x i ≤ x (i + 1)) : ∀ i j, i ≤ j → x i ≤ x j := by
  intro i j hij
  have hd : j = i + (j - i) := by omega
  rw [hd]
  induction (j - i) with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact Nat.le_trans ih (mono (i + k))

theorem lag_sum_le (x : Nat → Nat) (mono : ∀ i, x i ≤ x (i + 1)) (B : Nat)
    (span : ∀ i j, x j ≤ x i + B) (a n d : Nat) :
    total (fun k => x (a + k + d) - x (a + k)) n ≤ d * B := by
  induction d with
  | zero =>
    have h0 : total (fun k => x (a + k + 0) - x (a + k)) n = 0 := by
      have heq : total (fun k => x (a + k + 0) - x (a + k)) n = total (fun _ => 0) n :=
        total_eq n _ _ (fun k _ => by rw [Nat.add_zero, Nat.sub_self])
      rw [heq, total_const]; simp
    rw [h0]; exact Nat.zero_le _
  | succ d ih =>
    let f : Nat → Nat := fun k => x (a + k + d) - x (a + k)
    let g : Nat → Nat := fun k => x (a + d + k + 1) - x (a + d + k)
    have hstep : total (fun k => x (a + k + (d + 1)) - x (a + k)) n =
        total (fun k => f k + g k) n := by
      apply total_eq; intro k _
      dsimp only [f, g]
      have h1 : a + d + k = a + k + d := by omega
      have h2 : a + k + (d + 1) = a + k + d + 1 := by omega
      have h3 : x (a + k) ≤ x (a + k + d) := mono_le x mono _ _ (by omega)
      have h4 : x (a + k + d) ≤ x (a + k + d + 1) := mono (a + k + d)
      rw [h1, h2]; omega
    rw [total_add] at hstep
    have htel := telescoping x mono (a + d) n
    change total g n + x (a + d) = x (a + d + n) at htel
    have hsp := span (a + d) (a + d + n)
    change total f n ≤ d * B at ih
    rw [Nat.succ_mul]
    omega

theorem left_dev_sum_le (x : Nat → Nat) (mono : ∀ i, x i ≤ x (i + 1)) (B : Nat)
    (span : ∀ i j, x j ≤ x i + B) (a M m : Nat) :
    total (fun k => total (fun r => x (a + k + m) - x (a + k + r)) m) M ≤ tri m * B := by
  rw [total_swap]
  have hle : total (fun r => total (fun k => x (a + k + m) - x (a + k + r)) M) m ≤
      total (fun r => (m - r) * B) m := by
    apply total_le; intro r hr
    have heq : total (fun k => x (a + k + m) - x (a + k + r)) M =
        total (fun k => x ((a + r) + k + (m - r)) - x ((a + r) + k)) M := by
      apply total_eq; intro k _
      rw [show a + k + m = (a + r) + k + (m - r) by omega,
          show a + k + r = (a + r) + k by omega]
    rw [heq]
    exact lag_sum_le x mono B span (a + r) M (m - r)
  have htri : ∀ d, total (fun r => d - r) d = tri d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hshift : ∀ k, k ≤ d → total (fun r => d + 1 - r) k = total (fun r => d - r) k + k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk => rw [total, total, ihk (by omega)]; omega
      rw [total, hshift d (Nat.le_refl d), ih, tri]; omega
  rw [total_mul_right, htri m] at hle
  exact hle

theorem right_dev_sum_le (x : Nat → Nat) (mono : ∀ i, x i ≤ x (i + 1)) (B : Nat)
    (span : ∀ i j, x j ≤ x i + B) (a M m q : Nat) :
    total (fun k => total (fun r => x (a + k + m + 1 + r) - x (a + k + m)) q) M ≤ tri q * B := by
  rw [total_swap]
  have hle : total (fun r => total (fun k => x (a + k + m + 1 + r) - x (a + k + m)) M) q ≤
      total (fun r => (r + 1) * B) q := by
    apply total_le; intro r _
    have heq : total (fun k => x (a + k + m + 1 + r) - x (a + k + m)) M =
        total (fun k => x ((a + m) + k + (r + 1)) - x ((a + m) + k)) M := by
      apply total_eq; intro k _
      rw [show a + k + m + 1 + r = (a + m) + k + (r + 1) by omega,
          show a + k + m = (a + m) + k by omega]
    rw [heq]
    exact lag_sum_le x mono B span (a + m) M (r + 1)
  have htri : ∀ d, total (fun r => r + 1) d = tri d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [total, ih, tri]
  rw [total_mul_right, htri q] at hle
  exact hle

theorem window_absDiff_split (x : Nat → Nat) (mono : ∀ i, x i ≤ x (i + 1)) (s m q : Nat) :
    total (fun r => absDiff (x (s + r)) (x (s + m))) (m + 1 + q) =
      total (fun r => x (s + m) - x (s + r)) m +
      total (fun r => x (s + m + 1 + r) - x (s + m)) q := by
  rw [total_split _ (m + 1) q, total]
  have hmid : absDiff (x (s + m)) (x (s + m)) = 0 := absDiff_self _
  have hL : total (fun r => absDiff (x (s + r)) (x (s + m))) m =
      total (fun r => x (s + m) - x (s + r)) m := by
    apply total_eq; intro r hr
    exact absDiff_of_le _ _ (mono_le x mono _ _ (by omega))
  have hR : total (fun r => absDiff (x (s + (m + 1 + r))) (x (s + m))) q =
      total (fun r => x (s + m + 1 + r) - x (s + m)) q := by
    apply total_eq; intro r _
    rw [show s + (m + 1 + r) = s + m + 1 + r by omega]
    exact absDiff_of_ge _ _ (mono_le x mono _ _ (by omega))
  rw [hmid, hL, hR]; omega

/-- Exact division-free odd-length median-window overlap bound (`2 * p + 1` steps):
    sliding sum of `sum_{r < 2*p+1} |x(a+k+r) - x(a+k+p)|` over `k < M` is `<= p * (p + 1) * B`. -/
theorem median_overlap_odd_le (x : Nat → Nat) (mono : ∀ i, x i ≤ x (i + 1)) (B : Nat)
    (span : ∀ i j, x j ≤ x i + B) (a M p : Nat) :
    total (fun k => total (fun r => absDiff (x (a + k + r)) (x (a + k + p))) (2 * p + 1)) M ≤
      p * (p + 1) * B := by
  have hlen : 2 * p + 1 = p + 1 + p := by omega
  have hsplit : total (fun k => total (fun r => absDiff (x (a + k + r)) (x (a + k + p))) (2 * p + 1)) M =
      total (fun k => total (fun r => x (a + k + p) - x (a + k + r)) p) M +
      total (fun k => total (fun r => x (a + k + p + 1 + r) - x (a + k + p)) p) M := by
    rw [← total_add]
    apply total_eq; intro k _
    rw [hlen]
    exact window_absDiff_split x mono (a + k) p p
  rw [hsplit]
  have hleft := left_dev_sum_le x mono B span a M p
  have hright := right_dev_sum_le x mono B span a M p p
  have h2tri : tri p * B + tri p * B = p * (p + 1) * B := by
    calc tri p * B + tri p * B = (2 * tri p) * B := by
          rw [← Nat.add_mul]; congr 1; omega
      _ = p * (p + 1) * B := by rw [two_mul_tri]
  omega

/-- Four division-free schedule polynomials (`u5`, `s0_5`, `L5`, `M5`) for `c < n * 2 ^ (5 * A ^ 2)` (`A >= 6`). -/
def u5 (A : Nat) : Nat := 4 * A ^ 2 - 3 * A
def s0_5 (A : Nat) : Nat := 3 * A ^ 2 - A - 3
def L5 (A : Nat) : Nat := 2 * A - 2
def M5 (A : Nat) : Nat := A ^ 2 - 4 * A + 7

def sch5P (A n i d : Nat) : Nat :=
  let u := u5 A
  (u + 1 - i) * (u + 1) ^ (A - d) * A * 2 ^ (u - 1) * n

def sch5H (A n : Nat) : Nat :=
  sch5P A n 1 1 + 2 * n + 2 ^ (A ^ 3)

/-- Exact per-step slot weight sum `∑_{r < len} (sch5P A n (start + r) 1 + 2 * n)`. -/
def slotSum5 (A n : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | start, len + 1 => (sch5P A n start 1 + 2 * n) + slotSum5 A n (start + 1) len

def budget5 (A n start len : Nat) : Nat :=
  slotSum5 A n start len + sch5P A n 1 1 + 2

theorem slotSum5_add (A n : Nat) : ∀ start l1 l2,
    slotSum5 A n start (l1 + l2) = slotSum5 A n start l1 + slotSum5 A n (start + l1) l2 := by
  intro start l1
  induction l1 generalizing start with
  | zero => intro l2; simp [slotSum5]
  | succ l1 ih =>
    intro l2
    have h1 : l1 + 1 + l2 = (l1 + l2) + 1 := by omega
    have h2 : start + 1 + l1 = start + (l1 + 1) := by omega
    rw [h1, slotSum5, slotSum5, ih (start + 1) l2, h2]; omega

theorem slotSum5_eq_total (A n : Nat) : ∀ start len,
    slotSum5 A n start len = total (fun r => sch5P A n (start + r) 1 + 2 * n) len := by
  intro start len
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    rw [slotSum5, ih (start + 1)]
    have hsplit : total (fun r => sch5P A n (start + r) 1 + 2 * n) (1 + len) =
        total (fun r => sch5P A n (start + r) 1 + 2 * n) 1 +
        total (fun r => sch5P A n (start + (1 + r)) 1 + 2 * n) len := total_split _ 1 len
    have h1 : 1 + len = len + 1 := by omega
    rw [h1] at hsplit
    rw [hsplit]
    simp only [total, Nat.zero_add, Nat.add_zero]
    congr 1
    apply total_eq; intro r _
    rw [show start + 1 + r = start + (1 + r) by omega]

def fitExp5 (A : Nat) : Nat := A / 2 + (A + 1) * (A + 1) + (u5 A - 1)
def expH5 (A : Nat) : Nat := A ^ 3 + A / 2 + A * (A + 1) + u5 A - 1
def winE5 (A : Nat) : Nat :=
  (A - 1) + L5 A * (A / 2) + (L5 A + 1) * (A / 2 + 1) + (L5 A - 1) * A ^ 2
def winF5 (A : Nat) : Nat :=
  L5 A * (s0_5 A - 1) - expH5 A - winE5 A

theorem A_le_pow2_half (A : Nat) (hA : 6 ≤ A) : A ≤ 2 ^ (A / 2) := by
  have hpair : ∀ k, (6 ≤ k → k ≤ 2 ^ (k / 2)) ∧ (6 ≤ k + 1 → k + 1 ≤ 2 ^ ((k + 1) / 2)) := by
    intro k
    induction k with
    | zero => exact ⟨fun h => by omega, fun h => by omega⟩
    | succ k ih =>
      refine ⟨ih.2, fun hk => ?_⟩
      by_cases h4 : k = 4
      · subst h4; decide
      · by_cases h5 : k = 5
        · subst h5; decide
        · have hprev := ih.1 (by omega)
          have hd : (k + 2) / 2 = k / 2 + 1 := by omega
          rw [hd, Nat.pow_succ]; omega
  exact (hpair A).1 hA

theorem u5_succ_le_pow2 (A : Nat) (hA : 6 ≤ A) : 4 * A * A - 3 * A + 1 ≤ 2 ^ (A + 1) := by
  induction A with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 6
    · have hk5 : k = 5 := by omega
      subst hk5; decide
    · have hih := ih (by omega)
      rw [Nat.pow_succ 2 (k + 1)]
      have h3k : 6 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h4k : 4 * (6 * k) ≤ 4 * (k * k) := Nat.mul_le_mul_left 4 h3k
      rw [← Nat.mul_assoc 4 k k] at h4k
      have hsq : 4 * (k + 1) * (k + 1) = 4 * k * k + 8 * k + 4 := by
        rw [Nat.mul_add 4 k 1, Nat.mul_one, Nat.add_mul (4 * k) 4 (k + 1),
            Nat.mul_add (4 * k) k 1, Nat.mul_one, Nat.mul_add 4 k 1, Nat.mul_one]
        omega
      omega

theorem M5_le_pow2 (A : Nat) (hA : 6 ≤ A) : A * A - 4 * A + 7 ≤ 2 ^ (A - 1) := by
  induction A with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 6
    · have hk5 : k = 5 := by omega
      subst hk5; decide
    · have hih := ih (by omega)
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
        have hp : 2 ^ ((k - 1) + 1) = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
        rwa [← hk1] at hp
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub, hpow]
      have h6k : 6 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega

theorem force_A_ge_6 (n A c : Nat) (hn1 : 1 ≤ n)
    (h2n : 2 * n ≤ 2 ^ (A ^ 3)) (hquad : c ≤ n * n) (hbig : n * 2 ^ (5 * A ^ 2) ≤ c) :
    6 ≤ A := by
  have hn : 2 ^ (5 * A ^ 2) ≤ n :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans hbig hquad) (by omega)
  have hpow : 2 ^ (5 * A ^ 2 + 1) ≤ 2 ^ (A ^ 3) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 hn) h2n
  have hexp : 5 * A ^ 2 + 1 ≤ A ^ 3 := le_of_pow2_le hpow
  exact Nat.le_of_not_lt fun hA6 => by
    have : A = 0 ∨ A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 ∨ A = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem fitExp5_le (A : Nat) (hA : 6 ≤ A) : fitExp5 A ≤ 5 * A ^ 2 := by
  unfold fitExp5 u5
  have hA2 : A ^ 2 = A * A := by rw [Nat.pow_succ, Nat.pow_one]
  have hsq : (A + 1) * (A + 1) = A * A + 2 * A + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have h6 : 6 * A ≤ A * A := Nat.mul_le_mul_right A hA
  rw [hA2, hsq]
  omega

theorem winP5_slot_fit (n A : Nat) (hn : 2 ≤ n) (hA : 6 ≤ A) :
    budget5 A n 1 (u5 A) ≤ n * 2 ^ (fitExp5 A) := by
  unfold budget5
  rw [slotSum5_eq_total]
  have heq_tot : total (fun r => sch5P A n (1 + r) 1 + 2 * n) (u5 A) =
      total (fun r => sch5P A n (r + 1) 1 + 2 * n) (u5 A) :=
    total_eq (u5 A) _ _ (fun r _ => by rw [Nat.add_comm 1 r])
  rw [heq_tot]
  let u := u5 A
  have hA2 : A ^ 2 = A * A := by rw [Nat.pow_succ, Nat.pow_one]
  have hu_eq : u = 4 * A * A - 3 * A := by
    dsimp only [u, u5]; rw [hA2, Nat.mul_assoc]
  have hu_ge : 126 ≤ u := by
    rw [hu_eq]
    have h6 : 6 * A ≤ A * A := Nat.mul_le_mul_right A hA
    have h36 : 6 * 6 ≤ A * A := Nat.mul_le_mul hA hA
    have h4 : 4 * (6 * 6) ≤ 4 * (A * A) := Nat.mul_le_mul_left 4 h36
    have h4A : 4 * (6 * A) ≤ 4 * (A * A) := Nat.mul_le_mul_left 4 h6
    rw [← Nat.mul_assoc 4 A A] at h4 h4A
    omega
  let K := (u + 1) ^ (A - 1) * A * 2 ^ (u - 1) * n
  have hstep_eq : ∀ r, sch5P A n (r + 1) 1 = (u - r) * K := by
    intro r; unfold sch5P; dsimp only [u, K]
    have : u5 A + 1 - (r + 1) = u5 A - r := by omega
    rw [this]; ac_rfl
  have hsum_step : total (fun r => sch5P A n (r + 1) 1) u = tri u * K := by
    have h1 : total (fun r => sch5P A n (r + 1) 1) u = total (fun r => (u - r) * K) u :=
      total_eq u _ _ (fun r _ => hstep_eq r)
    rw [h1, total_mul_right]
    have htri : ∀ m, total (fun r => m - r) m = tri m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hshift : ∀ k, k ≤ m → total (fun r => m + 1 - r) k = total (fun r => m - r) k + k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk => rw [total, total, ihk (by omega)]; omega
        rw [total, hshift m (Nat.le_refl m), ih, tri]; omega
    rw [htri u]
  have hP11 : sch5P A n 1 1 = u * K := by have := hstep_eq 0; simpa using this
  have hsplit : total (fun r => sch5P A n (r + 1) 1 + 2 * n) u = tri u * K + u * (2 * n) := by
    rw [total_add, hsum_step, total_const]
  change total (fun r => sch5P A n (r + 1) 1 + 2 * n) u + sch5P A n 1 1 + 2 ≤ n * 2 ^ (fitExp5 A)
  rw [hsplit, hP11]
  have hu1_pow : u + 1 ≤ 2 ^ (A + 1) := by rw [hu_eq]; exact u5_succ_le_pow2 A hA
  have htail : u * (2 * n) + 2 ≤ K := by
    have h2u : 2 * u + 1 ≤ 2 ^ (u - 1) := by
      have hle1 : 2 * u + 1 ≤ 2 ^ (A + 2) := by
        rw [Nat.pow_succ 2 (A + 1)]; omega
      have hle2 : A + 2 ≤ u - 1 := by
        have h6 : 6 * A ≤ A * A := Nat.mul_le_mul_right A hA
        have h4 : 4 * (6 * A) ≤ 4 * (A * A) := Nat.mul_le_mul_left 4 h6
        rw [← Nat.mul_assoc 4 A A] at h4
        rw [hu_eq]; omega
      exact Nat.le_trans hle1 (Nat.pow_le_pow_right (by decide) hle2)
    have hKge : (2 * u + 1) * n ≤ K := by
      have hp1 : 1 ≤ (u + 1) ^ (A - 1) * A := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      calc (2 * u + 1) * n = 1 * (2 * u + 1) * n := by simp
        _ ≤ ((u + 1) ^ (A - 1) * A) * 2 ^ (u - 1) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul hp1 h2u)
        _ = K := rfl
    have : u * (2 * n) + 2 ≤ (2 * u + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]
      have hcomm : u * (2 * n) = 2 * u * n := by ac_rfl
      omega
    exact Nat.le_trans this hKge
  have hcoeff : tri u + u + 1 ≤ (u + 1) * (u + 1) := by
    have ht := two_mul_tri u
    have hsq : (u + 1) * (u + 1) = u * (u + 1) + (u + 1) := by
      rw [Nat.add_mul u 1 (u + 1), Nat.one_mul]
    omega
  have hcomb : tri u * K + u * (2 * n) + u * K + 2 ≤ (u + 1) * (u + 1) * K := by
    calc tri u * K + u * (2 * n) + u * K + 2
        = tri u * K + u * K + (u * (2 * n) + 2) := by omega
      _ ≤ tri u * K + u * K + K := Nat.add_le_add_left htail _
      _ = (tri u + u + 1) * K := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      _ ≤ (u + 1) * (u + 1) * K := Nat.mul_le_mul_right K hcoeff
  have hA_pow : A ≤ 2 ^ (A / 2) := A_le_pow2_half A hA
  have hK_pow : (u + 1) * (u + 1) * K ≤ n * 2 ^ (fitExp5 A) := by
    have hup : (u + 1) ^ (A + 1) ≤ 2 ^ ((A + 1) * (A + 1)) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hu1_pow (A + 1)
    have hexp_u : (u + 1) * (u + 1) * (u + 1) ^ (A - 1) = (u + 1) ^ (A + 1) := by
      have heq : A + 1 = (A - 1) + 2 := by omega
      rw [heq, Nat.pow_add, Nat.pow_succ, Nat.pow_one]; ac_rfl
    calc (u + 1) * (u + 1) * K
        = n * (A * ((u + 1) * (u + 1) * (u + 1) ^ (A - 1)) * 2 ^ (u - 1)) := by dsimp only [K]; ac_rfl
      _ = n * (A * (u + 1) ^ (A + 1) * 2 ^ (u - 1)) := by rw [hexp_u]
      _ ≤ n * (2 ^ (A / 2) * 2 ^ ((A + 1) * (A + 1)) * 2 ^ (u - 1)) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA_pow hup))
      _ = n * 2 ^ (fitExp5 A) := by
          unfold fitExp5; dsimp only [u]; rw [Nat.pow_add, Nat.pow_add]
  exact Nat.le_trans hcomb hK_pow

theorem winH5_bound (n A : Nat) (hA : 6 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3)) :
    sch5H A n ≤ 2 ^ (expH5 A) := by
  unfold sch5H
  let u := u5 A
  have hA2 : A ^ 2 = A * A := by rw [Nat.pow_succ, Nat.pow_one]
  have hu_eq : u = 4 * A * A - 3 * A := by dsimp only [u, u5]; rw [hA2, Nat.mul_assoc]
  have hu_pos : 1 ≤ u := by
    rw [hu_eq]
    have h6 : 6 * A ≤ A * A := Nat.mul_le_mul_right A hA
    have h4 : 4 * (6 * A) ≤ 4 * (A * A) := Nat.mul_le_mul_left 4 h6
    rw [← Nat.mul_assoc 4 A A] at h4; omega
  have hu1_pow : u + 1 ≤ 2 ^ (A + 1) := by rw [hu_eq]; exact u5_succ_le_pow2 A hA
  have hA_pow : A ≤ 2 ^ (A / 2) := A_le_pow2_half A hA
  have h4P : 4 * sch5P A n 1 1 ≤ 2 ^ (A ^ 3 + A / 2 + A * (A + 1) + u) := by
    have hup : (u + 1) ^ A ≤ 2 ^ (A * (A + 1)) := by
      rw [Nat.mul_comm A (A + 1), Nat.pow_mul]; exact Nat.pow_le_pow_left hu1_pow A
    have hexp_u : (u + 1) * (u + 1) ^ (A - 1) = (u + 1) ^ A := by
      have heq : A = (A - 1) + 1 := by omega
      have hp : (u + 1) ^ ((A - 1) + 1) = (u + 1) * (u + 1) ^ (A - 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      exact (by rwa [← heq] at hp : (u + 1) ^ A = (u + 1) * (u + 1) ^ (A - 1)).symm
    have h2u : 2 * 2 ^ (u - 1) = 2 ^ u := by
      have heq : u = (u - 1) + 1 := by omega
      have hp : 2 ^ ((u - 1) + 1) = 2 * 2 ^ (u - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      exact (by rwa [← heq] at hp : 2 ^ u = 2 * 2 ^ (u - 1)).symm
    unfold sch5P
    have hsub : u + 1 - 1 = u := by omega
    dsimp only [u] at hsub hexp_u h2u hup ⊢
    rw [hsub]
    calc 4 * (u * (u + 1) ^ (A - 1) * A * 2 ^ (u - 1) * n)
        = (2 * n) * (A * (u * (u + 1) ^ (A - 1)) * (2 * 2 ^ (u - 1))) := by
            have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
      _ ≤ (2 * n) * (A * ((u + 1) * (u + 1) ^ (A - 1)) * (2 * 2 ^ (u - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A
              (Nat.mul_le_mul_right _ (Nat.le_succ u))))
      _ = (2 * n) * (A * (u + 1) ^ A * 2 ^ u) := by rw [hexp_u, h2u]
      _ ≤ 2 ^ (A ^ 3) * (2 ^ (A / 2) * 2 ^ (A * (A + 1)) * 2 ^ u) :=
            Nat.mul_le_mul h2n (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA_pow hup))
      _ = 2 ^ (A ^ 3 + A / 2 + A * (A + 1) + u) := by
            rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl
  have h2P : 2 * sch5P A n 1 1 ≤ 2 ^ (expH5 A) := by
    have heq : A ^ 3 + A / 2 + A * (A + 1) + u = expH5 A + 1 := by
      unfold expH5; dsimp only [u]; omega
    rw [heq, Nat.pow_succ, Nat.mul_comm] at h4P
    omega
  have hrest : 2 * (2 * n + 2 ^ (A ^ 3)) ≤ 2 ^ (expH5 A) := by
    have h1 : 2 * (2 * n + 2 ^ (A ^ 3)) ≤ 2 ^ (A ^ 3 + 2) := by
      have : 2 ^ (A ^ 3 + 2) = 4 * 2 ^ (A ^ 3) := by
        rw [Nat.pow_add]; change 2 ^ (A ^ 3) * 4 = 4 * 2 ^ (A ^ 3); ac_rfl
      omega
    have h2 : A ^ 3 + 2 ≤ expH5 A := by
      unfold expH5
      have : 6 * 7 ≤ A * (A + 1) := Nat.mul_le_mul hA (by omega)
      omega
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  omega

theorem win5_budget_lt (n A r costSum : Nat) (hA : 6 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (hcost : costSum < winF5 A) :
    M5 A * A ^ (L5 A) * (L5 A + 1) * (L5 A) ^ (L5 A) * sch5H A n *
      2 ^ ((L5 A - 1) * A ^ 2 + costSum) < 2 ^ (L5 A * (s0_5 A + r - 1)) := by
  have hA2 : A ^ 2 = A * A := by rw [Nat.pow_succ, Nat.pow_one]
  have hM : M5 A ≤ 2 ^ (A - 1) := by
    unfold M5; rw [hA2]; exact M5_le_pow2 A hA
  have hh : A ≤ 2 ^ (A / 2) := A_le_pow2_half A hA
  have h2A : 2 * A ≤ 2 ^ (A / 2 + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ (A / 2)) 2]
    exact Nat.mul_le_mul_left 2 hh
  have hL1 : L5 A + 1 ≤ 2 ^ (A / 2 + 1) := by unfold L5; omega
  have hL : L5 A ≤ 2 ^ (A / 2 + 1) := by unfold L5; omega
  have hH : sch5H A n ≤ 2 ^ (expH5 A) := winH5_bound n A hA h2n
  have hhL : A ^ (L5 A) ≤ 2 ^ (L5 A * (A / 2)) := by
    rw [Nat.mul_comm (L5 A) (A / 2), Nat.pow_mul 2 (A / 2) (L5 A)]
    exact Nat.pow_le_pow_left hh (L5 A)
  have hLL : (L5 A + 1) * (L5 A) ^ (L5 A) ≤ 2 ^ ((L5 A + 1) * (A / 2 + 1)) := by
    have h1 : (L5 A) ^ (L5 A) ≤ 2 ^ (L5 A * (A / 2 + 1)) := by
      rw [Nat.mul_comm (L5 A) (A / 2 + 1), Nat.pow_mul 2 (A / 2 + 1) (L5 A)]
      exact Nat.pow_le_pow_left hL (L5 A)
    calc (L5 A + 1) * (L5 A) ^ (L5 A)
        ≤ 2 ^ (A / 2 + 1) * 2 ^ (L5 A * (A / 2 + 1)) := Nat.mul_le_mul hL1 h1
      _ = 2 ^ ((A / 2 + 1) + L5 A * (A / 2 + 1)) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ ((L5 A + 1) * (A / 2 + 1)) := by
            congr 1; rw [Nat.add_mul (L5 A) 1 (A / 2 + 1), Nat.one_mul]; omega
  have hlhs : M5 A * A ^ (L5 A) * (L5 A + 1) * (L5 A) ^ (L5 A) * sch5H A n *
      2 ^ ((L5 A - 1) * A ^ 2 + costSum) ≤
      2 ^ ((A - 1) + L5 A * (A / 2) + (L5 A + 1) * (A / 2 + 1) + expH5 A +
           ((L5 A - 1) * A ^ 2 + costSum)) := by
    have h0 : M5 A * A ^ (L5 A) * (L5 A + 1) * (L5 A) ^ (L5 A) * sch5H A n =
        M5 A * A ^ (L5 A) * ((L5 A + 1) * (L5 A) ^ (L5 A)) * sch5H A n := by ac_rfl
    rw [h0]
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM hhL) hLL) hH
    have h2 := Nat.mul_le_mul_right (2 ^ ((L5 A - 1) * A ^ 2 + costSum)) h1
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h2
    exact h2
  have hexp_lt : (A - 1) + L5 A * (A / 2) + (L5 A + 1) * (A / 2 + 1) + expH5 A +
      ((L5 A - 1) * A ^ 2 + costSum) < L5 A * (s0_5 A + r - 1) := by
    have hs_le : L5 A * (s0_5 A - 1) ≤ L5 A * (s0_5 A + r - 1) := Nat.mul_le_mul_left (L5 A) (by omega)
    dsimp only [winF5, winE5] at hcost ⊢
    omega
  exact Nat.lt_of_le_of_lt hlhs (Nat.pow_lt_pow_right (by decide) hexp_lt)

/-- Exact all-`A >= 6` overlap contradiction for `c < n * 2 ^ (5 * A ^ 2)`:
    `(A - 2) * (A - 1) * ((A - 1) * A ^ 2) < M5 A * winF5 A` (`3600 < 3629` at `A = 6`). -/
theorem win5_span_gt (A : Nat) (hA : 6 ≤ A) :
    (A - 2) * (A - 1) * ((A - 1) * A ^ 2) < M5 A * winF5 A := by
  obtain ⟨t, rfl⟩ : ∃ t, A = t + 6 := ⟨A - 6, by omega⟩
  have hA2 : (t + 6) ^ 2 = (t + 6) * (t + 6) := by rw [Nat.pow_succ, Nat.pow_one]
  have hA3 : (t + 6) ^ 3 = (t + 6) * (t + 6) * (t + 6) := by rw [Nat.pow_succ, hA2]
  let t2 := t * t
  let t3 := t2 * t
  let t4 := t3 * t
  let t5 := t4 * t
  have htA2 : (t + 6) ^ 2 = t2 + 12 * t + 36 := by
    rw [hA2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; dsimp only [t2]; omega
  have htA3 : (t + 6) ^ 3 = t3 + 18 * t2 + 108 * t + 216 := by
    rw [hA3, ← hA2, htA2, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    dsimp only [t2, t3]
    have e1 : 12 * t * t = 12 * (t * t) := by ac_rfl
    omega
  have hF_lo : 3 * t3 + 42 * t2 + 174 * t + 190 ≤ winF5 (t + 6) := by
    unfold winF5 winE5 expH5 s0_5 L5 u5
    have hL_eq : 2 * (t + 6) - 2 = 2 * t + 10 := by omega
    have hLm1 : 2 * t + 10 - 1 = 2 * t + 9 := by omega
    have hLp1 : 2 * t + 10 + 1 = 2 * t + 11 := by omega
    have hu_eq : 4 * (t + 6) ^ 2 - 3 * (t + 6) = 4 * t2 + 45 * t + 126 := by
      rw [htA2]; omega
    have hs_eq : 3 * (t + 6) ^ 2 - (t + 6) - 3 - 1 = 3 * t2 + 35 * t + 98 := by
      rw [htA2]; omega
    have hAA1 : (t + 6) * ((t + 6) + 1) = t2 + 13 * t + 42 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; dsimp only [t2]; omega
    have hLs : (2 * t + 10) * (3 * t2 + 35 * t + 98) = 6 * t3 + 100 * t2 + 546 * t + 980 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      dsimp only [t2, t3]
      have e1 : 2 * t * (3 * (t * t)) = 6 * (t * t * t) := by ac_rfl
      have e2 : 2 * t * (35 * t) = 70 * (t * t) := by ac_rfl
      omega
    have hLmA2 : (2 * t + 9) * (t2 + 12 * t + 36) = 2 * t3 + 33 * t2 + 180 * t + 324 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      dsimp only [t2, t3]
      have e1 : 2 * t * (t * t) = 2 * (t * t * t) := by ac_rfl
      have e2 : 2 * t * (12 * t) = 24 * (t * t) := by ac_rfl
      omega
    have hdiv_le : 2 * ((t + 6) / 2) ≤ t + 6 := by omega
    have hdiv_mul : (4 * t + 22) * ((t + 6) / 2) ≤ 2 * t2 + 23 * t + 66 := by
      have h1 : (4 * t + 22) * ((t + 6) / 2) = (2 * t + 11) * (2 * ((t + 6) / 2)) := by
        have : 4 * t + 22 = (2 * t + 11) * 2 := by omega
        rw [this, Nat.mul_assoc]
      have h2 := Nat.mul_le_mul_left (2 * t + 11) hdiv_le
      have h3 : (2 * t + 11) * (t + 6) = 2 * t2 + 23 * t + 66 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; dsimp only [t2]
        have : 2 * t * t = 2 * (t * t) := by ac_rfl
        omega
      omega
    have hdiv_combine : (t + 6) / 2 + (2 * t + 10) * ((t + 6) / 2) + (2 * t + 11) * ((t + 6) / 2 + 1) =
        (4 * t + 22) * ((t + 6) / 2) + (2 * t + 11) := by
      rw [Nat.mul_add (2 * t + 11) ((t + 6) / 2) 1, Nat.mul_one]
      have h1 : 1 * ((t + 6) / 2) + (2 * t + 10) * ((t + 6) / 2) + (2 * t + 11) * ((t + 6) / 2) =
          (1 + (2 * t + 10) + (2 * t + 11)) * ((t + 6) / 2) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      rw [Nat.one_mul] at h1
      have h2 : 1 + (2 * t + 10) + (2 * t + 11) = 4 * t + 22 := by omega
      rw [h2] at h1; omega
    rw [hL_eq, hLm1, hLp1, hu_eq, hs_eq, hAA1, htA2, htA3, hLs, hLmA2]
    omega
  have hM_eq : M5 (t + 6) = t2 + 8 * t + 19 := by
    unfold M5; rw [htA2]; omega
  have hLHS : (t2 + 8 * t + 19) * (3 * t3 + 42 * t2 + 174 * t + 190) =
      3 * t5 + 66 * t4 + 567 * t3 + 2380 * t2 + 4826 * t + 3610 := by
    rw [Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_add]
    dsimp only [t2, t3, t4, t5]
    have e1 : t * t * (3 * (t * t * t)) = 3 * (t * t * t * t * t) := by ac_rfl
    have e2 : t * t * (42 * (t * t)) = 42 * (t * t * t * t) := by ac_rfl
    have e3 : t * t * (174 * t) = 174 * (t * t * t) := by ac_rfl
    have e4 : 8 * t * (3 * (t * t * t)) = 24 * (t * t * t * t) := by ac_rfl
    have e5 : 8 * t * (42 * (t * t)) = 336 * (t * t * t) := by ac_rfl
    have e6 : 8 * t * (174 * t) = 1392 * (t * t) := by ac_rfl
    omega
  have hRHS : (t + 6 - 2) * (t + 6 - 1) * ((t + 6 - 1) * (t + 6) ^ 2) =
      t5 + 26 * t4 + 269 * t3 + 1384 * t2 + 3540 * t + 3600 := by
    have s1 : t + 6 - 2 = t + 4 := by omega
    have s2 : t + 6 - 1 = t + 5 := by omega
    rw [s1, s2, htA2]
    have p1 : (t + 4) * (t + 5) = t2 + 9 * t + 20 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; dsimp only [t2]; omega
    have p2 : (t + 5) * (t2 + 12 * t + 36) = t3 + 17 * t2 + 96 * t + 180 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      dsimp only [t2, t3]
      have e1 : t * (t * t) = t * t * t := by ac_rfl
      have e2 : t * (12 * t) = 12 * (t * t) := by ac_rfl
      omega
    rw [p1, p2]
    rw [Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_add]
    dsimp only [t2, t3, t4, t5]
    have e1 : t * t * (t * t * t) = t * t * t * t * t := by ac_rfl
    have e2 : t * t * (17 * (t * t)) = 17 * (t * t * t * t) := by ac_rfl
    have e3 : t * t * (96 * t) = 96 * (t * t * t) := by ac_rfl
    have e4 : 9 * t * (t * t * t) = 9 * (t * t * t * t) := by ac_rfl
    have e5 : 9 * t * (17 * (t * t)) = 153 * (t * t * t) := by ac_rfl
    have e6 : 9 * t * (96 * t) = 864 * (t * t) := by ac_rfl
    omega
  have hmul := Nat.mul_le_mul_left (M5 (t + 6)) hF_lo
  rw [hM_eq, hLHS] at hmul
  rw [hRHS, hM_eq]
  omega

/-! ### Schedule Monotonicity & Transfer Room for `sch5P` -/

theorem sch5P_anti_d (A n i d1 d2 : Nat) (h12 : d1 ≤ d2) :
    sch5P A n i d2 ≤ sch5P A n i d1 := by
  unfold sch5P
  have hpow : (u5 A + 1) ^ (A - d2) ≤ (u5 A + 1) ^ (A - d1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2 ^ (u5 A - 1))
    (Nat.mul_le_mul_right A (Nat.mul_le_mul_left (u5 A + 1 - i) hpow)))

theorem sch5P_le_P11 (A n i d : Nat) (hi1 : 1 ≤ i) (hd1 : 1 ≤ d) :
    sch5P A n i d ≤ sch5P A n 1 1 := by
  have h1 := sch5P_anti_d A n i 1 d hd1
  have h2 : sch5P A n i 1 ≤ sch5P A n 1 1 := by
    unfold sch5P
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2 ^ (u5 A - 1))
      (Nat.mul_le_mul_right A (Nat.mul_le_mul_right ((u5 A + 1) ^ (A - 1)) (by omega))))
  exact Nat.le_trans h1 h2

theorem sch5P_transfer_room (A n i d1 d2 : Nat) (hA : 6 ≤ A)
    (hi1 : 1 ≤ i) (hiu : i < u5 A) (_hd1 : 1 ≤ d1) (h12 : d1 < d2) (hd2 : d2 ≤ A) :
    sch5P A n (i + 1) d1 + sch5P A n i d2 + 2 * n ≤ sch5P A n i d1 := by
  let u := u5 A
  have hu_pos : 1 ≤ u := by
    dsimp only [u, u5]
    have hA2 : A ^ 2 = A * A := by rw [Nat.pow_succ, Nat.pow_one]
    have h6 : 6 * A ≤ A * A := Nat.mul_le_mul_right A hA
    rw [hA2]; omega
  let K0 := (u + 1) ^ (A - d1 - 1) * A * 2 ^ (u - 1) * n
  have hK_split : (u + 1) ^ (A - d1) = (u + 1) * (u + 1) ^ (A - d1 - 1) := by
    have heq : A - d1 = (A - d1 - 1) + 1 := by omega
    have hp : (u + 1) ^ ((A - d1 - 1) + 1) = (u + 1) * (u + 1) ^ (A - d1 - 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rwa [← heq] at hp
  have hdiff : sch5P A n (i + 1) d1 + (u + 1) * K0 = sch5P A n i d1 := by
    unfold sch5P
    change (u + 1 - (i + 1)) * (u + 1) ^ (A - d1) * A * 2 ^ (u - 1) * n + (u + 1) * K0 =
      (u + 1 - i) * (u + 1) ^ (A - d1) * A * 2 ^ (u - 1) * n
    rw [hK_split]
    have hsub : u + 1 - i = (u + 1 - (i + 1)) + 1 := by omega
    rw [hsub]
    dsimp only [K0]
    have h1 : ((u + 1 - (i + 1)) + 1) * ((u + 1) * (u + 1) ^ (A - d1 - 1)) * A * 2 ^ (u - 1) * n =
        (u + 1 - (i + 1)) * ((u + 1) * (u + 1) ^ (A - d1 - 1)) * A * 2 ^ (u - 1) * n +
        1 * ((u + 1) * (u + 1) ^ (A - d1 - 1)) * A * 2 ^ (u - 1) * n := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    rw [h1]; congr 1; simp only [Nat.one_mul]; ac_rfl
  have hP2_le : sch5P A n i d2 ≤ u * K0 := by
    unfold sch5P
    change (u + 1 - i) * (u + 1) ^ (A - d2) * A * 2 ^ (u - 1) * n ≤ u * K0
    have h1 : u + 1 - i ≤ u := by omega
    have h2 : (u + 1) ^ (A - d2) ≤ (u + 1) ^ (A - d1 - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc (u + 1 - i) * (u + 1) ^ (A - d2) * A * 2 ^ (u - 1) * n
        ≤ u * (u + 1) ^ (A - d1 - 1) * A * 2 ^ (u - 1) * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2 ^ (u - 1))
            (Nat.mul_le_mul_right A (Nat.mul_le_mul h1 h2)))
      _ = u * K0 := by dsimp only [K0]; ac_rfl
  have h2n_le : 2 * n ≤ K0 := by
    have h1 : 2 ≤ (u + 1) ^ (A - d1 - 1) * A * 2 ^ (u - 1) := by
      have hp1 : 1 ≤ (u + 1) ^ (A - d1 - 1) := Nat.pow_pos (by omega)
      have hp2 : 1 ≤ 2 ^ (u - 1) := Nat.pow_pos (by decide)
      have hA2 : 2 ≤ A := by omega
      calc 2 = 1 * 2 * 1 := by simp
        _ ≤ (u + 1) ^ (A - d1 - 1) * A * 2 ^ (u - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hp1 hA2) hp2
    exact Nat.mul_le_mul_right n h1
  have hsum : (u + 1) * K0 = u * K0 + K0 := by rw [Nat.add_mul, Nat.one_mul]
  omega

theorem exists_min_bin5 {d : Nat} (L : GradedLieRing d) (A n : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (hA : 6 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (st : StageState L) (i : Nat) (hi1 : 1 ≤ i) (hiu : i ≤ u5 A)
    (hk : sch5P A n 1 1 < st.k) :
    ∃ b, 1 ≤ b ∧ b ≤ A ∧
      b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (sch5P A n i b) ∧
      ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (sch5P A n i a) < a * schD n i := by
  have htop : A * schD n i ≤ Fcount st (2 ^ (A * schDelta A)) (sch5P A n i A) := by
    have hP_lt : sch5P A n i A < st.k :=
      Nat.lt_of_le_of_lt (sch5P_le_P11 A n i A hi1 (by omega)) hk
    have hT_ge : 2 * n ≤ 2 ^ (A * schDelta A) := by
      have hA3 : A * schDelta A = A ^ 3 := by
        unfold schDelta; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
      rw [hA3]; exact h2n
    rw [Fcount_eq_X_of_two_n L n hDegRank st _ _ hT_ge hP_lt]
    show A * (2 ^ (i - 1) * n) ≤ (u5 A + 1 - i) * (u5 A + 1) ^ (A - A) * A * 2 ^ (u5 A - 1) * n
    have hpow0 : (u5 A + 1) ^ (A - A) = 1 := by simp
    have hsub1 : 1 ≤ u5 A + 1 - i := by omega
    have hpow2 : 2 ^ (i - 1) ≤ 2 ^ (u5 A - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hpow0, Nat.mul_one]
    calc A * (2 ^ (i - 1) * n)
        = 1 * A * 2 ^ (i - 1) * n := by ac_rfl
      _ ≤ (u5 A + 1 - i) * A * 2 ^ (u5 A - 1) * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul (Nat.mul_le_mul_right A hsub1) hpow2)
  have hleast : ∀ m, 1 ≤ m → m ≤ A →
      m * schD n i ≤ Fcount st (2 ^ (m * schDelta A)) (sch5P A n i m) →
      ∃ b, 1 ≤ b ∧ b ≤ m ∧
        b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (sch5P A n i b) ∧
        ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (sch5P A n i a) < a * schD n i := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmA hge
      by_cases hex : ∃ a, 1 ≤ a ∧ a ≤ m ∧
          a * schD n i ≤ Fcount st (2 ^ (a * schDelta A)) (sch5P A n i a)
      · obtain ⟨a, ha1, ham, hage⟩ := hex
        have hstrong : ∀ k, k ≤ m → (∃ a, 1 ≤ a ∧ a ≤ k ∧
            a * schD n i ≤ Fcount st (2 ^ (a * schDelta A)) (sch5P A n i a)) →
            ∃ b, 1 ≤ b ∧ b ≤ k ∧
              b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (sch5P A n i b) ∧
              ∀ c, 1 ≤ c → c < b → Fcount st (2 ^ (c * schDelta A)) (sch5P A n i c) < c * schD n i := by
          intro k
          induction k with
          | zero => intro _ ⟨a, ha1', ha0, _⟩; omega
          | succ k ihk =>
            intro hkm ⟨a, ha1', hak, hage'⟩
            by_cases hexk : ∃ a', 1 ≤ a' ∧ a' ≤ k ∧
                a' * schD n i ≤ Fcount st (2 ^ (a' * schDelta A)) (sch5P A n i a')
            · obtain ⟨b, hb1, hbk, hbge, hbmin⟩ := ihk (by omega) hexk
              exact ⟨b, hb1, by omega, hbge, hbmin⟩
            · have ha_eq : a = k + 1 := by
                by_cases hle : a ≤ k
                · exact absurd ⟨a, ha1', hle, hage'⟩ hexk
                · omega
              subst ha_eq
              refine ⟨k + 1, by omega, Nat.le_refl _, hage', fun c hc1 hclt => ?_⟩
              by_cases hgec : c * schD n i ≤ Fcount st (2 ^ (c * schDelta A)) (sch5P A n i c)
              · exact absurd ⟨c, hc1, by omega, hgec⟩ hexk
              · omega
        obtain ⟨b, hb1, hbm, hbge, hbmin⟩ := hstrong m (Nat.le_refl m) ⟨a, ha1, ham, hage⟩
        exact ⟨b, hb1, by omega, hbge, hbmin⟩
      · refine ⟨m + 1, by omega, Nat.le_refl _, hge, fun a ha1 halt => ?_⟩
        by_cases hgea : a * schD n i ≤ Fcount st (2 ^ (a * schDelta A)) (sch5P A n i a)
        · exact absurd ⟨a, ha1, by omega, hgea⟩ hex
        · omega
  exact hleast A (by omega) (Nat.le_refl A) htop

theorem exact_bin_inputs_ge5 {d : Nat} {L : GradedLieRing d} (A n : Nat)
    (st : StageState L) (i b : Nat) (hb1 : 1 ≤ b)
    (hge : b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (sch5P A n i b))
    (hmin : ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (sch5P A n i a) < a * schD n i) :
    let P_in (idx : Nat) : Bool :=
      propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ (b * schDelta A) ∧ isAdmissible st w)
    let P_prev (idx : Nat) : Bool :=
      if b = 1 then false
      else propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w)
    let good := ((List.range (sch5P A n i b)).filter (fun idx => P_in idx && !P_prev idx)).map (· + 1)
    schD n i ≤ good.length ∧ good.Nodup ∧
    ∀ p ∈ good, 1 ≤ p ∧ p ≤ sch5P A n i b ∧
      (∃ w, p ≤ w ∧ w < p + 2 ^ (b * schDelta A) ∧ isAdmissible st w) ∧
      (b = 1 ∨ ¬ ∃ w, p ≤ w ∧ w < p + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w) := by
  intro P_in P_prev good
  let S_all := (List.range (sch5P A n i b)).filter P_in
  let S_good := (List.range (sch5P A n i b)).filter (fun idx => P_in idx && !P_prev idx)
  let S_bad := (List.range (sch5P A n i b)).filter (fun idx => P_in idx && P_prev idx)
  have hsplit : S_all.length = S_good.length + S_bad.length := by
    have hgen : ∀ (l : List Nat),
        (l.filter P_in).length =
        (l.filter (fun idx => P_in idx && !P_prev idx)).length +
        (l.filter (fun idx => P_in idx && P_prev idx)).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases h1 : P_in x <;> cases h2 : P_prev x <;> simp [List.filter, h1, h2, ih] <;> omega
    exact hgen (List.range (sch5P A n i b))
  have hbad_le : S_bad.length ≤ (b - 1) * schD n i := by
    by_cases hb : b = 1
    · have h0 : S_bad = [] := by
        dsimp only [S_bad]
        have hgen : ∀ (l : List Nat), l.filter (fun idx => P_in idx && P_prev idx) = [] := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih => simp [P_prev, hb, List.filter]
        exact hgen _
      rw [h0]; simp
    · have hprev_lt : Fcount st (2 ^ ((b - 1) * schDelta A)) (sch5P A n i (b - 1)) < (b - 1) * schD n i :=
        hmin (b - 1) (by omega) (by omega)
      have hP_mono : sch5P A n i b ≤ sch5P A n i (b - 1) := sch5P_anti_d A n i (b - 1) b (by omega)
      have hmono := Fcount_mono_X st (2 ^ ((b - 1) * schDelta A)) (sch5P A n i b) (sch5P A n i (b - 1)) hP_mono
      have hsub : S_bad.length ≤ Fcount st (2 ^ ((b - 1) * schDelta A)) (sch5P A n i b) := by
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
    have hSall : S_all.length = Fcount st (2 ^ (b * schDelta A)) (sch5P A n i b) := rfl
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

/-! ## 2. Deterministic Monotone Walk for `5 * A^2` Schedule -/

section MonotoneWalk5

variable {d : Nat} (L : GradedLieRing d) (A n : Nat)
variable (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
variable (hA : 6 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))

noncomputable def chooseBin5 (st : StageState L) (i : Nat) : Nat :=
  if h : 1 ≤ i ∧ i ≤ u5 A ∧ sch5P A n 1 1 < st.k then
    Classical.choose (exists_min_bin5 L A n hDegRank hA h2n st i h.1 h.2.1 h.2.2)
  else 1

theorem chooseBin5_spec (st : StageState L) (i : Nat)
    (hi1 : 1 ≤ i) (hiu : i ≤ u5 A) (hk : sch5P A n 1 1 < st.k) :
    let b := chooseBin5 L A n hDegRank hA h2n st i
    1 ≤ b ∧ b ≤ A ∧
    b * schD n i ≤ Fcount st (2 ^ (b * schDelta A)) (sch5P A n i b) ∧
    ∀ a, 1 ≤ a → a < b → Fcount st (2 ^ (a * schDelta A)) (sch5P A n i a) < a * schD n i := by
  simp only [chooseBin5, hi1, hiu, hk, and_self, ↓reduceDIte]
  exact Classical.choose_spec (exists_min_bin5 L A n hDegRank hA h2n st i hi1 hiu hk)

noncomputable def chooseInputs5 (st : StageState L) (i : Nat) : List Nat :=
  let b := chooseBin5 L A n hDegRank hA h2n st i
  let P_in (idx : Nat) : Bool :=
    propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ (b * schDelta A) ∧ isAdmissible st w)
  let P_prev (idx : Nat) : Bool :=
    if b = 1 then false
    else propBool (∃ w, idx + 1 ≤ w ∧ w < idx + 1 + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w)
  (((List.range (sch5P A n i b)).filter (fun idx => P_in idx && !P_prev idx)).map (· + 1)).take (schD n i)

theorem chooseInputs5_spec (st : StageState L) (i : Nat)
    (hi1 : 1 ≤ i) (hiu : i ≤ u5 A) (hk : sch5P A n 1 1 < st.k) :
    let b := chooseBin5 L A n hDegRank hA h2n st i
    let gs := chooseInputs5 L A n hDegRank hA h2n st i
    gs.length = schD n i ∧ gs.Nodup ∧
    ∀ p ∈ gs, 1 ≤ p ∧ p ≤ sch5P A n i b ∧
      (∃ w, p ≤ w ∧ w < p + 2 ^ (b * schDelta A) ∧ isAdmissible st w) ∧
      (b = 1 ∨ ¬ ∃ w, p ≤ w ∧ w < p + 2 ^ ((b - 1) * schDelta A) ∧ isAdmissible st w) := by
  have hbin := chooseBin5_spec L A n hDegRank hA h2n st i hi1 hiu hk
  have hex := exact_bin_inputs_ge5 A n st i _ hbin.1 hbin.2.2.1 hbin.2.2.2
  have hlen : (chooseInputs5 L A n hDegRank hA h2n st i).length = schD n i := by
    simp only [chooseInputs5, List.length_take]
    exact Nat.min_eq_left hex.1
  have hnd : (chooseInputs5 L A n hDegRank hA h2n st i).Nodup :=
    list_nodup_take _ _ hex.2.1
  refine ⟨hlen, hnd, fun p hp => hex.2.2 p (list_mem_of_mem_take _ _ p hp)⟩

theorem chooseBin5_mono_step (st : StageState L) (i : Nat)
    (hi1 : 1 ≤ i) (hiu : i < u5 A)
    (hk : sch5P A n 1 1 < st.k)
    (p : Nat) (hp_mem : p ∈ chooseInputs5 L A n hDegRank hA h2n st i)
    (hk_next : sch5P A n 1 1 < (detMinStep L n hDegRank st p
      ((chooseInputs5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).1
      (Nat.lt_of_le_of_lt (Nat.le_trans ((chooseInputs5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).2.1
        (sch5P_le_P11 A n i _ hi1 (chooseBin5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).1)) hk)).next.k) :
    chooseBin5 L A n hDegRank hA h2n st i ≤
    chooseBin5 L A n hDegRank hA h2n
      (detMinStep L n hDegRank st p
        ((chooseInputs5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).1
        (Nat.lt_of_le_of_lt (Nat.le_trans ((chooseInputs5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem).2.1
          (sch5P_le_P11 A n i _ hi1 (chooseBin5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).1)) hk)).next
      (i + 1) := by
  let b := chooseBin5 L A n hDegRank hA h2n st i
  have hb := chooseBin5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk
  have hp_sp := (chooseInputs5_spec L A n hDegRank hA h2n st i hi1 (by omega) hk).2.2 p hp_mem
  have hpk : p < st.k :=
    Nat.lt_of_le_of_lt (Nat.le_trans hp_sp.2.1 (sch5P_le_P11 A n i b hi1 hb.1)) hk
  let step := detMinStep L n hDegRank st p hp_sp.1 hpk
  let b' := chooseBin5 L A n hDegRank hA h2n step.next (i + 1)
  have hb' := chooseBin5_spec L A n hDegRank hA h2n step.next (i + 1) (by omega) (by omega) hk_next
  by_cases hle : b ≤ b'
  · exact hle
  · exfalso
    have hlt : b' < b := by omega
    have hw_lt : step.w < p + 2 * n := detMinStep_w_le_2n L n hDegRank st p hp_sp.1 hpk
    have hroom := sch5P_transfer_room A n i b' b hA hi1 hiu hb'.1 hlt hb.2.1
    have hp_le_Pb : p ≤ sch5P A n i b := hp_sp.2.1
    have hX_le : sch5P A n (i + 1) b' + step.w ≤ sch5P A n i b' := by omega
    have hq := quantile_doubling step (2 ^ (b' * schDelta A)) (sch5P A n (i + 1) b')
    have hmono := Fcount_mono_X st (2 ^ (b' * schDelta A)) (sch5P A n (i + 1) b' + step.w) (sch5P A n i b') hX_le
    have hpar_lt := hb.2.2.2 b' hb'.1 hlt
    have hD_dbl : schD n (i + 1) = 2 * schD n i := by
      unfold schD
      have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm (2 ^ (i - 1)) 2, Nat.mul_assoc]
    have hchild_ge : b' * schD n (i + 1) ≤ Fcount step.next (2 ^ (b' * schDelta A)) (sch5P A n (i + 1) b') :=
      hb'.2.2.1
    rw [hD_dbl] at hchild_ge
    have hmul_eq : b' * (2 * schD n i) = 2 * (b' * schD n i) := by ac_rfl
    omega

structure WalkRes5 (st : StageState L) (len : Nat) where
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
    1 ≤ p ∧ p ≤ sch5P A n 1 1 ∧ p ≤ w ∧ w < p + 2 * n ∧
    w < p + 2 ^ (b * schDelta A) ∧
    (b = 1 ∨ p + 2 ^ ((b - 1) * schDelta A) ≤ w)

noncomputable def runWalkPair5 :
    ∀ (start len : Nat) (st : StageState L) (idxs : List Nat),
      1 ≤ start → start + len ≤ u5 A + 1 →
      idxs ∈ idxSpace (schD n) start len →
      budget5 A n start len ≤ st.k →
      { res : WalkRes5 L A n st len //
        ∀ hpos : 0 < len, res.bins[0]'(by rw [res.hbin_len]; exact hpos) =
          chooseBin5 L A n hDegRank hA h2n st start }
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
      have hk_st : sch5P A n 1 1 < st.k := by unfold budget5 at hbud; omega
      let b := chooseBin5 L A n hDegRank hA h2n st start
      have hb := chooseBin5_spec L A n hDegRank hA h2n st start hst1 (by omega) hk_st
      let gs := chooseInputs5 L A n hDegRank hA h2n st start
      have hgs := chooseInputs5_spec L A n hDegRank hA h2n st start hst1 (by omega) hk_st
      let p := gs[x]'(by rw [hgs.1]; exact hx_lt)
      have hp_mem : p ∈ gs := List.getElem_mem _
      have hp_sp := hgs.2.2 p hp_mem
      have hp_Ps1 : p ≤ sch5P A n start 1 := Nat.le_trans hp_sp.2.1 (sch5P_anti_d A n start 1 b hb.1)
      have hp_P11 : p ≤ sch5P A n 1 1 := Nat.le_trans hp_sp.2.1 (sch5P_le_P11 A n start b hst1 hb.1)
      have hpk : p < st.k := Nat.lt_of_le_of_lt hp_P11 hk_st
      let step := detMinStep L n hDegRank st p hp_sp.1 hpk
      have hw_2n : step.w < p + 2 * n := detMinStep_w_le_2n L n hDegRank st p hp_sp.1 hpk
      have hk_next : step.next.k = st.k - step.w := by
        rw [MinSplitStep.next, childOfSplit_k, step.hUlen]
      have hbud_next : budget5 A n (start + 1) len ≤ step.next.k := by
        unfold budget5 slotSum5 at hbud
        unfold budget5
        omega
      let resPair := runWalkPair5 (start + 1) len step.next xs (by omega) (by omega) hxs_mem hbud_next
      let res := resPair.1
      have hbin_head := resPair.2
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
          have hk_next' : sch5P A n 1 1 < step.next.k := by unfold budget5 at hbud_next; omega
          exact chooseBin5_mono_step L A n hDegRank hA h2n st start hst1 (by omega) hk_st p hp_mem hk_next'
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

noncomputable def runWalk5 (start len : Nat) (st : StageState L) (idxs : List Nat)
    (hst1 : 1 ≤ start) (hstu : start + len ≤ u5 A + 1)
    (hidxs : idxs ∈ idxSpace (schD n) start len)
    (hbud : budget5 A n start len ≤ st.k) :
    WalkRes5 L A n st len :=
  (runWalkPair5 L A n hDegRank hA h2n start len st idxs hst1 hstu hidxs hbud).1

theorem runWalk5_inputs_inj :
    ∀ (start len : Nat) (st : StageState L) (v1 v2 : List Nat)
      (hst1 : 1 ≤ start) (hstu : start + len ≤ u5 A + 1)
      (hv1 : v1 ∈ idxSpace (schD n) start len) (hv2 : v2 ∈ idxSpace (schD n) start len)
      (hbud : budget5 A n start len ≤ st.k),
      (runWalk5 L A n hDegRank hA h2n start len st v1 hst1 hstu hv1 hbud).inputs =
      (runWalk5 L A n hDegRank hA h2n start len st v2 hst1 hstu hv2 hbud).inputs →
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
        have hk_st : sch5P A n 1 1 < st.k := by unfold budget5 at hbud; omega
        have hgs := chooseInputs5_spec L A n hDegRank hA h2n st start hst1 (by omega) hk_st
        have hx1 : x1 < schD n start := ((idxSpace_spec _ _ _ _).mp hv1).2 0 (Nat.zero_lt_succ _)
        have hx2 : x2 < schD n start := ((idxSpace_spec _ _ _ _).mp hv2).2 0 (Nat.zero_lt_succ _)
        simp only [runWalk5, runWalkPair5] at heq
        have hcons := List.cons.inj heq
        have hx_eq : x1 = x2 :=
          list_nodup_getElem_inj _ hgs.2.1 x1 x2 (by rw [hgs.1]; exact hx1) (by rw [hgs.1]; exact hx2) hcons.1
        subst hx_eq
        congr 1
        exact ih (start + 1) _ xs1 xs2 (by omega) (by omega) _ _ _ hcons.2

theorem runWalk5_append :
    ∀ (start l1 l2 : Nat) (st : StageState L) (v1 v2 : List Nat)
      (hst1 : 1 ≤ start) (hstu : start + (l1 + l2) ≤ u5 A + 1)
      (hv1 : v1 ∈ idxSpace (schD n) start l1)
      (hv2 : v2 ∈ idxSpace (schD n) (start + l1) l2)
      (hv12 : v1 ++ v2 ∈ idxSpace (schD n) start (l1 + l2))
      (hbud : budget5 A n start (l1 + l2) ≤ st.k),
      ∃ (hbud1 : budget5 A n start l1 ≤ st.k)
        (hbud2 : budget5 A n (start + l1) l2 ≤
          (runWalk5 L A n hDegRank hA h2n start l1 st v1 hst1 (by omega) hv1 hbud1).endSt.k),
        let r12 := runWalk5 L A n hDegRank hA h2n start (l1 + l2) st (v1 ++ v2) hst1 hstu hv12 hbud
        let r1 := runWalk5 L A n hDegRank hA h2n start l1 st v1 hst1 (by omega) hv1 hbud1
        let r2 := runWalk5 L A n hDegRank hA h2n (start + l1) l2 r1.endSt v2 (by omega) (by omega) hv2 hbud2
        r12.bins = r1.bins ++ r2.bins ∧ r12.inputs = r1.inputs ++ r2.inputs := by
  intro start l1
  induction l1 generalizing start with
  | zero =>
    intro l2 st v1 v2 hst1 hstu hv1 hv2 hv12 hbud
    have hv1_nil : v1 = [] := List.eq_nil_of_length_eq_zero ((idxSpace_spec _ _ _ _).mp hv1).1
    subst hv1_nil
    have hbud1 : budget5 A n start 0 ≤ st.k := by
      unfold budget5 slotSum5 at hbud ⊢; omega
    have hbud2 : budget5 A n (start + 0) l2 ≤
        (runWalk5 L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 hbud1).endSt.k := by
      simpa [runWalk5, runWalkPair5] using hbud
    refine ⟨hbud1, hbud2, ?_, ?_⟩
    · have hgen : ∀ (k : Nat) (hk : k = l2) (s' : Nat) (hs' : s' = start)
          (st' : StageState L) (hst' : st' = st)
          (hs1 : 1 ≤ s') (hu1 : start + k ≤ u5 A + 1) (hu2 : s' + l2 ≤ u5 A + 1)
          (hm1 : [] ++ v2 ∈ idxSpace (schD n) start k) (hm2 : v2 ∈ idxSpace (schD n) s' l2)
          (hb1 : budget5 A n start k ≤ st.k)
          (hb2 : budget5 A n s' l2 ≤ st'.k),
          (runWalk5 L A n hDegRank hA h2n start k st ([] ++ v2) hst1 hu1 hm1 hb1).bins =
          (runWalk5 L A n hDegRank hA h2n s' l2 st' v2 hs1 hu2 hm2 hb2).bins := by
        intro k hk s' hs' st' hst'; subst hk; subst hs'; subst hst'; intros; rfl
      have h0_end : (runWalk5 L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 hbud1).endSt = st := by
        simp only [runWalk5, runWalkPair5]
      have h0_bins : (runWalk5 L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 hbud1).bins = [] := by
        simp only [runWalk5, runWalkPair5]
      rw [h0_bins]
      exact hgen (0 + l2) (Nat.zero_add l2) (start + 0) (Nat.add_zero start) _ h0_end
        (by omega) hstu (by omega) hv12 hv2 hbud hbud2
    · have hgen : ∀ (k : Nat) (hk : k = l2) (s' : Nat) (hs' : s' = start)
          (st' : StageState L) (hst' : st' = st)
          (hs1 : 1 ≤ s') (hu1 : start + k ≤ u5 A + 1) (hu2 : s' + l2 ≤ u5 A + 1)
          (hm1 : [] ++ v2 ∈ idxSpace (schD n) start k) (hm2 : v2 ∈ idxSpace (schD n) s' l2)
          (hb1 : budget5 A n start k ≤ st.k)
          (hb2 : budget5 A n s' l2 ≤ st'.k),
          (runWalk5 L A n hDegRank hA h2n start k st ([] ++ v2) hst1 hu1 hm1 hb1).inputs =
          (runWalk5 L A n hDegRank hA h2n s' l2 st' v2 hs1 hu2 hm2 hb2).inputs := by
        intro k hk s' hs' st' hst'; subst hk; subst hs'; subst hst'; intros; rfl
      have h0_end : (runWalk5 L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 hbud1).endSt = st := by
        simp only [runWalk5, runWalkPair5]
      have h0_in : (runWalk5 L A n hDegRank hA h2n start 0 st [] hst1 (by omega) hv1 hbud1).inputs = [] := by
        simp only [runWalk5, runWalkPair5]
      rw [h0_in]
      exact hgen (0 + l2) (Nat.zero_add l2) (start + 0) (Nat.add_zero start) _ h0_end
        (by omega) hstu (by omega) hv12 hv2 hbud hbud2
  | succ l1 ih =>
    intro l2 st v1 v2 hst1 hstu hv1 hv2 hv12 hbud
    have hv1_len := ((idxSpace_spec _ _ _ _).mp hv1).1
    cases v1 with
    | nil => simp at hv1_len
    | cons x xs =>
      have hbud1 : budget5 A n start (l1 + 1) ≤ st.k := by
        unfold budget5 at hbud ⊢
        rw [slotSum5_add] at hbud; omega
      have hstep_eq : l1 + 1 + l2 = (l1 + l2) + 1 := by omega
      have hk_st : sch5P A n 1 1 < st.k := by unfold budget5 at hbud; omega
      let b := chooseBin5 L A n hDegRank hA h2n st start
      have hgs := chooseInputs5_spec L A n hDegRank hA h2n st start hst1 (by omega) hk_st
      have hx_lt : x < schD n start := ((idxSpace_spec _ _ _ _).mp hv1).2 0 (Nat.zero_lt_succ _)
      let p := (chooseInputs5 L A n hDegRank hA h2n st start)[x]'(by rw [hgs.1]; exact hx_lt)
      have hp_mem : p ∈ chooseInputs5 L A n hDegRank hA h2n st start := List.getElem_mem _
      have hp_sp := hgs.2.2 p hp_mem
      have hb_sp := chooseBin5_spec L A n hDegRank hA h2n st start hst1 (by omega) hk_st
      have hp_Ps1 : p ≤ sch5P A n start 1 := Nat.le_trans hp_sp.2.1 (sch5P_anti_d A n start 1 b hb_sp.1)
      have hp_P11 : p ≤ sch5P A n 1 1 := Nat.le_trans hp_sp.2.1 (sch5P_le_P11 A n start b hst1 hb_sp.1)
      have hpk : p < st.k := Nat.lt_of_le_of_lt hp_P11 hk_st
      let step := detMinStep L n hDegRank st p hp_sp.1 hpk
      have hw_2n : step.w < p + 2 * n := detMinStep_w_le_2n L n hDegRank st p hp_sp.1 hpk
      have hk_next : step.next.k = st.k - step.w := by
        rw [MinSplitStep.next, childOfSplit_k, step.hUlen]
      have hbud_tail : budget5 A n (start + 1) (l1 + l2) ≤ step.next.k := by
        rw [hstep_eq] at hbud
        unfold budget5 slotSum5 at hbud
        unfold budget5
        omega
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
          (runWalk5 L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).endSt =
          (runWalk5 L A n hDegRank hA h2n (start + 1) l1 step.next xs (by omega) (by omega) hxs_mem hbud1_t).endSt ∧
          (runWalk5 L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).bins =
          b :: (runWalk5 L A n hDegRank hA h2n (start + 1) l1 step.next xs (by omega) (by omega) hxs_mem hbud1_t).bins ∧
          (runWalk5 L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).inputs =
          p :: (runWalk5 L A n hDegRank hA h2n (start + 1) l1 step.next xs (by omega) (by omega) hxs_mem hbud1_t).inputs := by
        simp only [runWalk5, runWalkPair5]; exact ⟨rfl, rfl, rfl⟩
      have hbud2 : budget5 A n (start + (l1 + 1)) l2 ≤
          (runWalk5 L A n hDegRank hA h2n start (l1 + 1) st (x :: xs) hst1 (by omega) hv1 hbud1).endSt.k := by
        rw [hr1_step.1, show start + (l1 + 1) = start + 1 + l1 by omega]; exact hbud2_t
      have hr2_eq :
          ∀ (s1 s2 : Nat) (hs : s1 = s2) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
            (hu1 : s1 + l2 ≤ u5 A + 1) (hu2 : s2 + l2 ≤ u5 A + 1)
            (hm1 : v2 ∈ idxSpace (schD n) s1 l2) (hm2 : v2 ∈ idxSpace (schD n) s2 l2)
            (st1 st2 : StageState L) (hst_eq : st1 = st2)
            (hb1 : budget5 A n s1 l2 ≤ st1.k) (hb2 : budget5 A n s2 l2 ≤ st2.k),
            (runWalk5 L A n hDegRank hA h2n s1 l2 st1 v2 hs1 hu1 hm1 hb1).bins =
            (runWalk5 L A n hDegRank hA h2n s2 l2 st2 v2 hs2 hu2 hm2 hb2).bins ∧
            (runWalk5 L A n hDegRank hA h2n s1 l2 st1 v2 hs1 hu1 hm1 hb1).inputs =
            (runWalk5 L A n hDegRank hA h2n s2 l2 st2 v2 hs2 hu2 hm2 hb2).inputs := by
        intro s1 s2 hs; subst hs; intro _ _ _ _ _ _ st1 st2 hst_eq; subst hst_eq; intros; exact ⟨rfl, rfl⟩
      have hr2_pair := hr2_eq (start + 1 + l1) (start + (l1 + 1)) (by omega) (by omega) (by omega)
        (by omega) (by omega) hv2' hv2 _ _ hr1_step.1.symm hbud2_t hbud2
      refine ⟨hbud1, hbud2, ?_, ?_⟩
      · have hr12_eq : ∀ (k : Nat) (hk : k = (l1 + l2) + 1) (hu : start + k ≤ u5 A + 1)
            (hv : (x :: xs) ++ v2 ∈ idxSpace (schD n) start k)
            (hb : budget5 A n start k ≤ st.k),
            (runWalk5 L A n hDegRank hA h2n start k st ((x :: xs) ++ v2) hst1 hu hv hb).bins =
            b :: (runWalk5 L A n hDegRank hA h2n (start + 1) (l1 + l2) step.next (xs ++ v2)
              (by omega) (by omega) hxs_v2 hbud_tail).bins := by
          intro k hk; subst hk; intro hu hv hb
          simp only [List.cons_append, runWalk5, runWalkPair5]; rfl
        rw [hr12_eq (l1 + 1 + l2) hstep_eq hstu hv12 hbud, hbins_t, hr2_pair.1, hr1_step.2.1]; rfl
      · have hr12_eq : ∀ (k : Nat) (hk : k = (l1 + l2) + 1) (hu : start + k ≤ u5 A + 1)
            (hv : (x :: xs) ++ v2 ∈ idxSpace (schD n) start k)
            (hb : budget5 A n start k ≤ st.k),
            (runWalk5 L A n hDegRank hA h2n start k st ((x :: xs) ++ v2) hst1 hu hv hb).inputs =
            p :: (runWalk5 L A n hDegRank hA h2n (start + 1) (l1 + l2) step.next (xs ++ v2)
              (by omega) (by omega) hxs_v2 hbud_tail).inputs := by
          intro k hk; subst hk; intro hu hv hb
          simp only [List.cons_append, runWalk5, runWalkPair5]; rfl
        rw [hr12_eq (l1 + 1 + l2) hstep_eq hstu hv12 hbud, hinputs_t, hr2_pair.2, hr1_step.2.2]; rfl

/-! ## 3. Median-Resolution Backward Window Decoding -/

/-- Median profile deviation sum:
    `∑_{t=0}^{L-2} |prof[t + 1] * Delta - prof[L / 2] * Delta|`. -/
def profMedSum (Delta : Nat) (prof : List Nat) : Nat :=
  let Y := prof.getD (prof.length / 2) 1 * Delta
  ((List.range (prof.length - 1)).map fun t => absDiff (prof.getD (t + 1) 1 * Delta) Y).sum

theorem prodD_pow2 (e : Nat → Nat) : ∀ start k,
    prodD (fun t => 2 ^ e t) start k = 2 ^ ((List.range k).map fun t => e (start + t)).sum := by
  intro start k
  induction k generalizing start with
  | zero => simp [prodD]
  | succ k ih =>
    have hmap : (List.range k).map ((fun t => e (start + t)) ∘ Nat.succ) =
        (List.range k).map (fun t => e (start + 1 + t)) := by
      apply List.map_congr_left
      intro t _
      show e (start + (t + 1)) = e (start + 1 + t)
      rw [show start + (t + 1) = start + 1 + t by omega]
    simp only [prodD, ih (start + 1)]
    rw [← Nat.pow_add, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, hmap]
    simp only [Nat.add_zero]

/-- Median-resolution backward window decoding:
    for a fixed starting state `st`, window length `len >= 1`, and fixed nondecreasing bin
    profile `prof` (`prof.length = len`, `1 <= b <= A`), proves the exact pure-Nat bound
      `(#mids with profile prof) <= n^len * (len + 1) * len^len * sch5H A n * 2^(len*(len-1)/2 + (len-1)*Delta + profMedSum Delta prof)`! -/
theorem decode_window_profile_median (hdn : d ≤ n)
    (j len : Nat) (hj1 : 1 ≤ j) (hlen1 : 1 ≤ len) (hju : j + len ≤ u5 A + 1)
    (st : StageState L)
    (hbud : budget5 A n j len ≤ st.k)
    (prof : List Nat) (hprof_len : prof.length = len)
    (hprof_rng : ∀ b ∈ prof, 1 ≤ b ∧ b ≤ A)
    (hprof_mono : ∀ idx (h1 : idx + 1 < prof.length), prof[idx]'(by omega) ≤ prof[idx + 1]'h1) :
    let mids := (idxSpace (schD n) j len).filter fun mid =>
      if hmid : mid ∈ idxSpace (schD n) j len then
        decide ((runWalk5 L A n hDegRank hA h2n j len st mid hj1 hju hmid hbud).bins = prof)
      else false
    mids.length ≤
      n ^ len * (len + 1) * len ^ len * sch5H A n *
      2 ^ (len * (len - 1) / 2 + (len - 1) * schDelta A + profMedSum (schDelta A) prof) := by
  intro mids
  let Tb (b : Fin d) : List Nat := Classical.choose (hDegRank b)
  have hTb_len : ∀ b, (Tb b).length ≤ n := fun b => (Classical.choose_spec (hDegRank b)).1
  have hTb_cov : ∀ b deg, L.ActiveDeg b deg → deg ∈ Tb b := fun b => (Classical.choose_spec (hDegRank b)).2
  let Delta := schDelta A
  let mIdx := len / 2
  have hmIdx_lt : mIdx < prof.length := by omega
  let bMed := prof.getD mIdx 1
  have hbMed_rng : 1 ≤ bMed ∧ bMed ≤ A := by
    have hget : bMed = prof[mIdx]'hmIdx_lt := list_getD_eq_getElem prof mIdx 1 hmIdx_lt
    rw [hget]; exact hprof_rng _ (List.getElem_mem hmIdx_lt)
  have hprof_mono_le : ∀ a b (ha : a ≤ b) (hb : b < prof.length), prof[a]'(by omega) ≤ prof[b]'hb := by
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
  have hprof0_le_med : prof.getD 0 1 ≤ bMed := by
    have hlt0 : 0 < prof.length := by omega
    show prof.getD 0 1 ≤ prof.getD mIdx 1
    rw [list_getD_eq_getElem prof 0 1 hlt0, list_getD_eq_getElem prof mIdx 1 hmIdx_lt]
    exact hprof_mono_le 0 mIdx (by omega) hmIdx_lt
  let Y := bMed * Delta
  let W := 2 ^ Y
  have hW_pos : 0 < W := Nat.pow_pos (by decide)
  have hW_le_A3 : W ≤ 2 ^ (A ^ 3) := by
    have h1 : Y ≤ A ^ 3 := by
      dsimp only [Y, Delta, schDelta]
      have hA3 : A * (A * A) = A ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      rw [← hA3]
      exact Nat.mul_le_mul_right (A * A) hbMed_rng.2
    exact Nat.pow_le_pow_right (by decide) h1
  let walkOf (mid : List Nat) (hmid : mid ∈ idxSpace (schD n) j len) :=
    runWalk5 L A n hDegRank hA h2n j len st mid hj1 hju hmid hbud
  have hw_sum_le : ∀ mid (hmid : mid ∈ idxSpace (schD n) j len),
      (walkOf mid hmid).chain.wList.sum ≤ len * (sch5P A n 1 1 + 2 * n) := by
    intro mid hmid
    have hgen : ∀ (l : List Nat) (B : Nat), (∀ i (hi : i < l.length), l[i]'hi ≤ B) → l.sum ≤ l.length * B := by
      intro l B hB
      induction l with
      | nil => simp
      | cons a as ih =>
        have h0 : a ≤ B := hB 0 (Nat.zero_lt_succ _)
        have hrest := ih (fun i hi => hB (i + 1) (Nat.succ_lt_succ hi))
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have hlen_w : (walkOf mid hmid).chain.wList.length = len := by
      rw [(walkOf mid hmid).chain.wList_length, (walkOf mid hmid).hin_len]
    calc (walkOf mid hmid).chain.wList.sum
        ≤ (walkOf mid hmid).chain.wList.length * (sch5P A n 1 1 + 2 * n) :=
          hgen _ _ (fun idx hidx => by
            have hsp := (walkOf mid hmid).hstep_bounds idx (by omega)
            omega)
      _ = len * (sch5P A n 1 1 + 2 * n) := by rw [hlen_w]
  have hend_ge2 : ∀ mid (hmid : mid ∈ idxSpace (schD n) j len), 2 ≤ (walkOf mid hmid).endSt.k := by
    intro mid hmid
    have hgen : ∀ (start k : Nat) (st0 : StageState L) (v : List Nat)
        (hs1 : 1 ≤ start) (hsu : start + k ≤ u5 A + 1)
        (hv : v ∈ idxSpace (schD n) start k) (hb : budget5 A n start k ≤ st0.k),
        2 ≤ (runWalk5 L A n hDegRank hA h2n start k st0 v hs1 hsu hv hb).endSt.k := by
      intro start k
      induction k generalizing start with
      | zero =>
        intro st0 v _ _ _ hb
        simp only [runWalk5, runWalkPair5]; unfold budget5 at hb; omega
      | succ k ih =>
        intro st0 v hs1 hsu hv hb
        have hlen := ((idxSpace_spec _ _ _ _).mp hv).1
        cases v with
        | nil => simp at hlen
        | cons x xs =>
          simp only [runWalk5, runWalkPair5]
          exact ih (start + 1) _ xs (by omega) (by omega) _ _
    exact hgen j len st mid hj1 hju hmid hbud
  -- Number of total-loss quotients `q`: `(st.k - endSt.k) / W < numQ := len * sch5H A n / W`
  let numQ := len * sch5H A n / W
  have hnumQ_mul : numQ * W ≤ len * sch5H A n := Nat.div_mul_le_self (len * sch5H A n) W
  have hq_lt : ∀ mid (hmid : mid ∈ idxSpace (schD n) j len),
      (st.k - (walkOf mid hmid).endSt.k) / W < numQ := by
    intro mid hmid
    have hsum := (walkOf mid hmid).chain.sum_wList
    rw [(walkOf mid hmid).hend_eq] at hsum
    have hws := hw_sum_le mid hmid
    have hdiff_le : st.k - (walkOf mid hmid).endSt.k ≤ len * (sch5P A n 1 1 + 2 * n) := by omega
    have hmul : ((st.k - (walkOf mid hmid).endSt.k) / W + 1) * W ≤ len * sch5H A n := by
      have h1 : (st.k - (walkOf mid hmid).endSt.k) / W * W ≤ st.k - (walkOf mid hmid).endSt.k :=
        Nat.div_mul_le_self _ _
      have hW_len : W ≤ len * 2 ^ (A ^ 3) := by
        calc W ≤ 2 ^ (A ^ 3) := hW_le_A3
          _ = 1 * 2 ^ (A ^ 3) := (Nat.one_mul _).symm
          _ ≤ len * 2 ^ (A ^ 3) := Nat.mul_le_mul_right _ hlen1
      unfold sch5H
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    have hle := (Nat.le_div_iff_mul_le hW_pos).mpr hmul
    omega
  -- Per-step slack quotient space `qSpace := idxSpace qCap 0 (len - 1)` for `l = t + 1` (`0 <= t < len - 1`)
  let qCap (t : Nat) : Nat := 2 ^ (prof.getD (t + 1) 1 * Delta - Y)
  let qSpace : List (List Nat) := idxSpace qCap 0 (len - 1)
  have hqSpace_len : qSpace.length = 2 ^ ((List.range (len - 1)).map fun t => prof.getD (t + 1) 1 * Delta - Y).sum := by
    dsimp only [qSpace, qCap]
    rw [idxSpace_length, prodD_pow2]
    congr 1; congr 1
    apply List.map_congr_left; intro t _; simp
  let qsOf (mid : List Nat) : List Nat :=
    if hmid : mid ∈ idxSpace (schD n) j len then
      let wk := walkOf mid hmid
      (List.range (len - 1)).map fun t => (wk.chain.wList.getD (t + 1) 0 - wk.inputs.getD (t + 1) 0) / W
    else []
  have hqs_mem : ∀ mid ∈ mids, qsOf mid ∈ qSpace := by
    intro mid hmid
    have hmid_sp : mid ∈ idxSpace (schD n) j len := (List.mem_filter.mp hmid).1
    have hprof_m : (walkOf mid hmid_sp).bins = prof := by
      have h1 := (List.mem_filter.mp hmid).2
      simp only [hmid_sp, ↓reduceDIte, decide_eq_true_eq] at h1
      exact h1
    simp only [qsOf, hmid_sp, ↓reduceDIte, qSpace]
    rw [idxSpace_spec]
    refine ⟨by simp, fun t ht => ?_⟩
    simp only [List.length_map, List.length_range] at ht
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add, qCap]
    let wk := walkOf mid hmid_sp
    have hlt_len : t + 1 < len := by omega
    have hsp := wk.hstep_bounds (t + 1) hlt_len
    have hgw : wk.chain.wList.getD (t + 1) 0 =
        wk.chain.wList[t + 1]'(by rw [wk.chain.wList_length, wk.hin_len]; exact hlt_len) :=
      list_getD_eq_getElem _ _ _ _
    have hgp : wk.inputs.getD (t + 1) 0 =
        wk.inputs[t + 1]'(by rw [wk.hin_len]; exact hlt_len) :=
      list_getD_eq_getElem _ _ _ _
    have hgb : wk.bins[t + 1]'(by rw [wk.hbin_len]; exact hlt_len) = prof.getD (t + 1) 1 := by
      have hltp : t + 1 < prof.length := by omega
      rw [list_getD_eq_getElem prof (t + 1) 1 hltp]
      exact list_getElem_congr_eq hprof_m (t + 1) _ hltp
    rw [hgw, hgp]
    have hdiff_lt : wk.chain.wList[t + 1]'(by rw [wk.chain.wList_length, wk.hin_len]; exact hlt_len) -
        wk.inputs[t + 1]'(by rw [wk.hin_len]; exact hlt_len) <
        2 ^ (prof.getD (t + 1) 1 * Delta) := by
      have hwu := hsp.2.2.2.2.1
      rw [hgb] at hwu
      dsimp only [Delta]; omega
    -- Show `diff / W < 2 ^ (x - Y)` (quotient_count_le)
    let x := prof.getD (t + 1) 1 * Delta
    have hmul_le : 2 ^ x ≤ W * 2 ^ (x - Y) := by
      dsimp only [W]
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hdiff_lt hmul_le)
  -- Partition `mids` by tag `(b_end, q, qs)`
  let b0 : Fin d := st.b0
  let tagOf (mid : List Nat) : Fin d × Nat × List Nat :=
    if hmid : mid ∈ idxSpace (schD n) j len then
      (lastLetter (walkOf mid hmid).endSt (hend_ge2 mid hmid),
       (st.k - (walkOf mid hmid).endSt.k) / W,
       qsOf mid)
    else (b0, 0, [])
  let tagUniv : List (Fin d × Nat × List Nat) :=
    (List.finRange d).flatMap fun b =>
      (List.range numQ).flatMap fun q =>
        qSpace.map fun qs => (b, q, qs)
  have htagUniv_len : tagUniv.length = d * numQ * qSpace.length := by
    have hflat_len : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
        (∀ a ∈ xs, (f a).length = c) → (xs.flatMap f).length = xs.length * c := by
      intro α β xs f c hfc
      induction xs with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, hfc a (by simp), ih (fun x hx => hfc x (by simp [hx])),
            List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have hinner : ∀ b : Fin d,
        ((List.range numQ).flatMap fun q => qSpace.map fun qs => (b, q, qs)).length = numQ * qSpace.length := by
      intro b
      rw [hflat_len (List.range numQ) _ qSpace.length (fun q _ => by simp), List.length_range]
    rw [hflat_len (List.finRange d) _ (numQ * qSpace.length) (fun b _ => hinner b),
        List.length_finRange, Nat.mul_assoc]
  have htag_cov : ∀ mid ∈ mids, tagOf mid ∈ tagUniv := by
    intro mid hmid
    have hmid_sp : mid ∈ idxSpace (schD n) j len := (List.mem_filter.mp hmid).1
    simp only [tagOf, hmid_sp, ↓reduceDIte]
    exact List.mem_flatMap.mpr ⟨_, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (hq_lt mid hmid_sp),
        List.mem_map.mpr ⟨_, hqs_mem mid hmid, rfl⟩⟩⟩
  -- For each tag `(b_end, q, qs)`, bound fiber size via `backward_list_bound` + `window_count`!
  let Bfn (idx : Nat) : Nat :=
    if idx = 0 then 1 else 2 ^ ((prof.getD idx 1 - 1) * Delta)
  let Mfn (idx : Nat) : Nat :=
    2 ^ (prof.getD idx 1 * Delta + (Y - prof.getD idx 1 * Delta))
  let Cfn (idx : Nat) : Nat :=
    if idx = 0 then (len + 1) * W else 2 ^ (len - idx) * (n * (len * Mfn idx))
  have hfiber_bound : ∀ t ∈ tagUniv,
      (mids.filter (fun mid => decide (tagOf mid = t))).length * prodFn Bfn len ≤ prodFn Cfn len := by
    intro ⟨b_end, q, qs⟩ ht_mem
    have hqs_sp : qs ∈ qSpace := by
      obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp ht_mem
      obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨qs', hqs', heq⟩ := List.mem_map.mp h2
      have := (Prod.mk.inj (Prod.mk.inj heq).2).2
      rwa [← this]
    have hqs_len : qs.length = len - 1 := ((idxSpace_spec _ _ _ _).mp hqs_sp).1
    let F := mids.filter (fun mid => decide (tagOf mid = (b_end, q, qs)))
    have hF_nd : F.Nodup := nodup_filter _ (nodup_filter _ (idxSpace_nodup (schD n) j len))
    let getIn (mid : List Nat) : List Nat :=
      if hmid : mid ∈ idxSpace (schD n) j len then (walkOf mid hmid).inputs else []
    let S := F.map getIn
    have hS_nd : S.Nodup := by
      apply nodup_map_on _ hF_nd
      intro m1 hm1 m2 hm2 heq
      have h1 : m1 ∈ idxSpace (schD n) j len := (List.mem_filter.mp (List.mem_filter.mp hm1).1).1
      have h2 : m2 ∈ idxSpace (schD n) j len := (List.mem_filter.mp (List.mem_filter.mp hm2).1).1
      simp only [getIn, h1, h2, ↓reduceDIte] at heq
      exact runWalk5_inputs_inj L A n hDegRank hA h2n j len st m1 m2 hj1 hju h1 h2 hbud heq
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
    · -- Coordinate 0 (`p_j`): determined up to `< (len + 1) * W` by `q * W`, `tail`, and `qs`!
      subst hidx0
      simp only [Bfn, Cfn, ↓reduceIte, Nat.mul_one]
      apply nodup_interval_le ps (tail.sum + qs.sum * W + len * W) (q * W) ((len + 1) * W) (nodup_dedupList _)
      intro p hp
      obtain ⟨m, hmF, hm_sp, hdrop, hgetp⟩ := hex_wit p hp
      have hm_mids := (List.mem_filter.mp hmF).1
      have htag_m := of_decide_eq_true (List.mem_filter.mp hmF).2
      simp only [tagOf, hm_sp, ↓reduceDIte] at htag_m
      have hq_m : (st.k - (walkOf m hm_sp).endSt.k) / W = q := (Prod.mk.inj (Prod.mk.inj htag_m).2).1
      have hqs_m : qsOf m = qs := (Prod.mk.inj (Prod.mk.inj htag_m).2).2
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
      -- Bound `p + tail.sum + qs.sum * W <= wk.chain.wList.sum <= p + tail.sum + qs.sum * W + len * W`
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
      have hstep_q : ∀ t (ht : t < len - 1),
          wk.inputs[t + 1]'(by rw [wk.hin_len]; omega) + qs[t]'(by omega) * W ≤
            wk.chain.wList[t + 1]'(by rw [wk.chain.wList_length, wk.hin_len]; omega) ∧
          wk.chain.wList[t + 1]'(by rw [wk.chain.wList_length, wk.hin_len]; omega) <
            wk.inputs[t + 1]'(by rw [wk.hin_len]; omega) + qs[t]'(by omega) * W + W := by
        intro t ht
        have hlt_len : t + 1 < len := by omega
        have hsp := wk.hstep_bounds (t + 1) hlt_len
        have hqt : qs[t]'(by omega) =
            (wk.chain.wList[t + 1]'(by rw [wk.chain.wList_length, wk.hin_len]; exact hlt_len) -
             wk.inputs[t + 1]'(by rw [wk.hin_len]; exact hlt_len)) / W := by
          have h1 : qs[t]'(by omega) = (qsOf m)[t]'(by rw [hqs_m]; omega) :=
            list_getElem_congr_eq hqs_m.symm t _ _
          rw [h1]
          simp only [qsOf, hm_sp, ↓reduceDIte, List.getElem_map, List.getElem_range]
          rw [list_getD_eq_getElem _ (t + 1) 0 (by rw [wk.chain.wList_length, wk.hin_len]; exact hlt_len),
              list_getD_eq_getElem _ (t + 1) 0 (by rw [wk.hin_len]; exact hlt_len)]
        rw [hqt]
        let diff := wk.chain.wList[t + 1]'(by rw [wk.chain.wList_length, wk.hin_len]; exact hlt_len) -
            wk.inputs[t + 1]'(by rw [wk.hin_len]; exact hlt_len)
        have hdm : diff = diff / W * W + diff % W := by rw [Nat.mul_comm]; exact (Nat.div_add_mod diff W).symm
        have hrm : diff % W < W := Nat.mod_lt diff hW_pos
        have hge := hsp.2.2.1
        dsimp only [diff] at hdm hrm; omega
      have hstep0 : p ≤ wk.chain.wList[0]'(by rw [wk.chain.wList_length, wk.hin_len]; omega) ∧
          wk.chain.wList[0]'(by rw [wk.chain.wList_length, wk.hin_len]; omega) < p + W := by
        have hsp0 := wk.hstep_bounds 0 (by omega)
        have hp0 : wk.inputs[0]'(by rw [wk.hin_len]; omega) = p :=
          (list_getD_eq_getElem wk.inputs 0 0 (by rw [wk.hin_len]; omega)).symm.trans hgetp
        have hb0 : wk.bins[0]'(by rw [wk.hbin_len]; omega) = prof.getD 0 1 := by
          have hlt0 : 0 < prof.length := by omega
          rw [list_getD_eq_getElem prof 0 1 hlt0]
          exact list_getElem_congr_eq hprof_m 0 _ hlt0
        have hpow0 : 2 ^ (wk.bins[0]'(by rw [wk.hbin_len]; omega) * schDelta A) ≤ W := by
          rw [hb0]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right Delta hprof0_le_med)
        rw [hp0] at hsp0; omega
      -- Sum inequalities over `t = 0 .. len - 1`
      have hsum_range : ∀ (l : List Nat), l.sum = ((List.range l.length).map fun i => l.getD i 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.sum_cons,
              List.map_map, ih]
          congr 1
      have hsum_bounds :
          wk.inputs.sum + qs.sum * W ≤ wk.chain.wList.sum ∧
          wk.chain.wList.sum < wk.inputs.sum + qs.sum * W + len * W := by
        have hlen_in : wk.inputs.length = len := wk.hin_len
        have hlen_w : wk.chain.wList.length = len := by rw [wk.chain.wList_length, wk.hin_len]
        have htail_bounds : ∀ k, k ≤ len - 1 →
            ((List.range k).map fun t => wk.inputs.getD (t + 1) 0).sum +
            ((List.range k).map fun t => qs.getD t 0).sum * W ≤
            ((List.range k).map fun t => wk.chain.wList.getD (t + 1) 0).sum ∧
            ((List.range k).map fun t => wk.chain.wList.getD (t + 1) 0).sum ≤
            ((List.range k).map fun t => wk.inputs.getD (t + 1) 0).sum +
            ((List.range k).map fun t => qs.getD t 0).sum * W + k * W := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            have hst := hstep_q k (by omega)
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                Nat.add_mul, Nat.add_mul, Nat.one_mul]
            rw [list_getD_eq_getElem wk.inputs (k + 1) 0 (by rw [hlen_in]; omega),
                list_getD_eq_getElem qs k 0 (by omega),
                list_getD_eq_getElem wk.chain.wList (k + 1) 0 (by rw [hlen_w]; omega)]
            omega
        have htb := htail_bounds (len - 1) (Nat.le_refl _)
        have hsplit_sum : ∀ (l : List Nat), l.length = len →
            l.sum = l.getD 0 0 + ((List.range (len - 1)).map fun t => l.getD (t + 1) 0).sum := by
          intro l hl
          cases l with
          | nil => simp at hl; omega
          | cons a as =>
            simp only [List.length_cons] at hl
            have has_len : as.length = len - 1 := by omega
            simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ]
            rw [hsum_range as, has_len]
        rw [hsplit_sum wk.inputs hlen_in, hsplit_sum wk.chain.wList hlen_w,
            hsum_range qs, hqs_len,
            list_getD_eq_getElem wk.inputs 0 0 (by rw [hlen_in]; omega),
            list_getD_eq_getElem wk.chain.wList 0 0 (by rw [hlen_w]; omega)]
        have hp0 : wk.inputs[0]'(by rw [hlen_in]; omega) = p :=
          (list_getD_eq_getElem wk.inputs 0 0 (by rw [hlen_in]; omega)).symm.trans hgetp
        have hlen_mul : len * W = (len - 1) * W + W := by
          have : len = (len - 1) + 1 := by omega
          calc len * W = ((len - 1) + 1) * W := congrArg (· * W) this
            _ = (len - 1) * W + W := by rw [Nat.add_mul, Nat.one_mul]
        rw [hp0, hlen_mul]; omega
      rw [hin_sum] at hsum_bounds
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · -- Coordinate `idx >= 1`: apply `RecordsLie.window_count` with `W_win = len * Mfn idx`!
      simp only [Bfn, Cfn, hidx0, ↓reduceIte]
      have hlen2 : 2 ≤ len := by omega
      let Tshift := (Tb b_end).map (· + W)
      let tailPlusQ : List Nat :=
        (List.range (len - (idx + 1))).map fun t => tail.getD t 0 + qs.getD (idx + t) 0 * W
      let Dfn (s : Nat) : Nat :=
        bitSumFrom 0 (tailPlusQ ++ [st.k - q * W - 1]) s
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
            Dfn s ≤ deltaFn p s ∧ r + deltaFn p s < Dfn s + len * Mfn idx := by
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
        have hq_m : (st.k - (walkOf m hm_sp).endSt.k) / W = q := (Prod.mk.inj (Prod.mk.inj htag_m).2).1
        have hqs_m : qsOf m = qs := (Prod.mk.inj (Prod.mk.inj htag_m).2).2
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
            dsimp only [Delta] at hr; omega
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
        have htail_len : tail.length = len - (idx + 1) := by
          rw [← hdrop, List.length_drop, wk.hin_len]
        have htpq_len : tailPlusQ.length = (wk.chain.wList.drop (idx + 1)).length := by
          simp [tailPlusQ, List.length_drop, wk.chain.wList_length, wk.hin_len]
        have hdiv_mod : st.k - wk.endSt.k = q * W + (st.k - wk.endSt.k) % W := by
          rw [← hq_m, Nat.mul_comm]; exact (Nat.div_add_mod _ W).symm
        have hmod_lt : (st.k - wk.endSt.k) % W < W := Nat.mod_lt _ hW_pos
        have hst_ge : wk.endSt.k ≤ st.k := by
          have := wk.chain.sum_wList; rw [wk.hend_eq] at this; omega
        have hkm_ge2 : 2 ≤ wk.endSt.k := hend_ge2 m hm_sp
        -- Elementwise comparison of `tailPlusQ[t]` vs `(wk.chain.wList.drop (idx + 1))[t]`!
        have helem_cmp : ∀ t (h1 : t < tailPlusQ.length) (h2 : t < (wk.chain.wList.drop (idx + 1)).length),
            tailPlusQ[t]'h1 ≤ (wk.chain.wList.drop (idx + 1))[t]'h2 ∧
            (wk.chain.wList.drop (idx + 1))[t]'h2 ≤ tailPlusQ[t]'h1 + W := by
          intro t h1 h2
          have ht_lt : idx + 1 + t < len := by simp [tailPlusQ] at h1; omega
          have htpq_eq : tailPlusQ[t]'h1 =
              wk.inputs[idx + 1 + t]'(by rw [wk.hin_len]; exact ht_lt) +
              qs[idx + t]'(by omega) * W := by
            simp only [tailPlusQ, List.getElem_map, List.getElem_range]
            have hgt : tail.getD t 0 = wk.inputs[idx + 1 + t]'(by rw [wk.hin_len]; exact ht_lt) := by
              rw [list_getD_eq_getElem tail t 0 (by omega)]
              have h1' : tail[t]'(by omega) = (wk.inputs.drop (idx + 1))[t]'(by rw [hdrop]; omega) :=
                list_getElem_congr_eq hdrop.symm t _ _
              rw [h1', List.getElem_drop]
            rw [hgt, list_getD_eq_getElem qs (idx + t) 0 (by omega)]
          have hqt : qs[idx + t]'(by omega) =
              (wk.chain.wList[idx + 1 + t]'(by rw [wk.chain.wList_length, wk.hin_len]; exact ht_lt) -
               wk.inputs[idx + 1 + t]'(by rw [wk.hin_len]; exact ht_lt)) / W := by
            have h1' : qs[idx + t]'(by omega) = (qsOf m)[idx + t]'(by rw [hqs_m]; omega) :=
              list_getElem_congr_eq hqs_m.symm (idx + t) _ _
            rw [h1']
            simp only [qsOf, hm_sp', ↓reduceDIte, List.getElem_map, List.getElem_range]
            have hadd : idx + t + 1 = idx + 1 + t := by omega
            rw [hadd,
                list_getD_eq_getElem _ (idx + 1 + t) 0 (by rw [wk.chain.wList_length, wk.hin_len]; exact ht_lt),
                list_getD_eq_getElem _ (idx + 1 + t) 0 (by rw [wk.hin_len]; exact ht_lt)]
          rw [htpq_eq, hqt, List.getElem_drop]
          have hsp := wk.hstep_bounds (idx + 1 + t) ht_lt
          let diff := wk.chain.wList[idx + 1 + t]'(by rw [wk.chain.wList_length, wk.hin_len]; exact ht_lt) -
              wk.inputs[idx + 1 + t]'(by rw [wk.hin_len]; exact ht_lt)
          have hdm : diff = diff / W * W + diff % W := by rw [Nat.mul_comm]; exact (Nat.div_add_mod diff W).symm
          have hrm : diff % W < W := Nat.mod_lt diff hW_pos
          have hge := hsp.2.2.1
          dsimp only [diff] at hdm hrm; omega
        have hsplit_bs : ∀ (k : Nat) (l : List Nat) (a : Nat),
            bitSumFrom k (l ++ [a]) s = bitSumFrom k l s + if bit (k + l.length) s then a else 0 := by
          intro k l a
          induction l generalizing k with
          | nil => simp [bitSumFrom]
          | cons x xs ih =>
            simp only [List.cons_append, bitSumFrom, List.length_cons, ih (k + 1)]
            have hadd : k + 1 + xs.length = k + (xs.length + 1) := by omega
            rw [hadd, Nat.add_assoc]
        have hD_le : Dfn s ≤ bitSumFrom 0 (wk.chain.wList.drop (idx + 1) ++ [wk.endSt.k - 1]) s + W := by
          dsimp only [Dfn]
          rw [hsplit_bs 0 tailPlusQ _, hsplit_bs 0 (wk.chain.wList.drop (idx + 1)) _]
          have hpref_le : bitSumFrom 0 tailPlusQ s ≤ bitSumFrom 0 (wk.chain.wList.drop (idx + 1)) s :=
            bitSumFrom_mono 0 _ _ s htpq_len (fun t h1 h2 => (helem_cmp t h1 h2).1)
          rw [← htpq_len]
          cases bit (0 + tailPlusQ.length) s <;> simp <;> omega
        have hdiff_lt : r + (bitSumFrom 0 (wk.chain.wList.drop (idx + 1) ++ [wk.endSt.k - 1]) s + W) <
            Dfn s + len * Mfn idx := by
          dsimp only [Dfn]
          rw [hsplit_bs 0 tailPlusQ _, hsplit_bs 0 (wk.chain.wList.drop (idx + 1)) _]
          have hpref_diff : bitSumFrom 0 (wk.chain.wList.drop (idx + 1)) s ≤
              bitSumFrom 0 tailPlusQ s + tailPlusQ.length * W :=
            bitSumFrom_diff_le 0 _ _ s W htpq_len (fun t h1 h2 => (helem_cmp t h1 h2).2)
          have htpq_le : tailPlusQ.length ≤ len - 2 := by simp [tailPlusQ]; omega
          have hW_le_M : W ≤ Mfn idx :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hr_lt_M : r < Mfn idx := by
            have h1' : (prof.getD idx 1 - 1) * Delta ≤ prof.getD idx 1 * Delta + (Y - prof.getD idx 1 * Delta) := by
              have := Nat.mul_le_mul_right Delta (Nat.sub_le (prof.getD idx 1) 1)
              omega
            exact Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) h1')
          have htail_mul : tailPlusQ.length * W ≤ (len - 2) * Mfn idx :=
            Nat.mul_le_mul htpq_le hW_le_M
          have hlen_mul : len * Mfn idx = (len - 2) * Mfn idx + Mfn idx + Mfn idx := by
            have : len = (len - 2) + 1 + 1 := by omega
            calc len * Mfn idx = ((len - 2) + 1 + 1) * Mfn idx := congrArg (· * Mfn idx) this
              _ = (len - 2) * Mfn idx + Mfn idx + Mfn idx := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          rw [← htpq_len]
          cases bit (0 + tailPlusQ.length) s <;> simp <;> omega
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
      have hwc := window_count ps Tshift (2 ^ ((prof.getD idx 1 - 1) * Delta)) (2 ^ (len - idx)) (len * Mfn idx)
        Dfn codeFn deltaFn (nodup_dedupList _) (fun p hp r hr => by
          simp only [codeFn, hp, hr, and_self, ↓reduceDIte]
          exact Classical.choose_spec (hwin p hp r hr))
      have hTshift_len : Tshift.length ≤ n := by simpa [Tshift] using hTb_len b_end
      exact Nat.le_trans hwc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hTshift_len))
  -- Combine all tags: `mids.length * prodFn Bfn len <= (d * numQ * qSpace.length) * prodFn Cfn len`
  have hcov_mul : mids.length * prodFn Bfn len ≤ (d * numQ * qSpace.length) * prodFn Cfn len := by
    have hsum_tag : ∀ (ts : List (Fin d × Nat × List Nat)) (xs : List (List Nat)),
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
  -- Factor `Cfn idx = Bfn idx * Gfn idx` and cancel `prodFn Bfn len`!
  let Gfn (idx : Nat) : Nat :=
    if idx = 0 then (len + 1) * W
    else 2 ^ (len - idx) * (n * (len * 2 ^ (Delta + (Y - prof.getD idx 1 * Delta))))
  have hC_eq : ∀ idx < len, Cfn idx = Bfn idx * Gfn idx := by
    intro idx hidx
    by_cases h0 : idx = 0
    · simp [Cfn, Bfn, Gfn, h0]
    · simp only [Cfn, Bfn, Gfn, h0, ↓reduceIte]
      have hbi_ge1 : 1 ≤ prof.getD idx 1 := by
        have hlt : idx < prof.length := by omega
        rw [list_getD_eq_getElem prof idx 1 hlt]
        exact (hprof_rng _ (List.getElem_mem hlt)).1
      have hM_split : Mfn idx =
          2 ^ ((prof.getD idx 1 - 1) * Delta) * 2 ^ (Delta + (Y - prof.getD idx 1 * Delta)) := by
        dsimp only [Mfn]
        rw [← Nat.pow_add]
        congr 1
        have h1 : (prof.getD idx 1 - 1) * Delta + Delta = prof.getD idx 1 * Delta := by
          have hb1 : prof.getD idx 1 = (prof.getD idx 1 - 1) + 1 := by omega
          calc (prof.getD idx 1 - 1) * Delta + Delta
              = ((prof.getD idx 1 - 1) + 1) * Delta := by rw [Nat.add_mul, Nat.one_mul]
            _ = prof.getD idx 1 * Delta := congrArg (· * Delta) hb1.symm
        omega
      rw [hM_split]; ac_rfl
  have hprodC : prodFn Cfn len = prodFn Bfn len * prodFn Gfn len := by
    rw [prodFn_congr Cfn (fun i => Bfn i * Gfn i) len hC_eq, prodFn_mul]
  rw [hprodC] at hcov_mul
  have hB_pos : 0 < prodFn Bfn len := by
    apply prodFn_pos
    intro i _
    by_cases h0 : i = 0
    · simp [Bfn, h0]
    · simp only [Bfn, h0, ↓reduceIte]; exact Nat.pow_pos (by decide)
  have hmids_le : mids.length ≤ (d * numQ * qSpace.length) * prodFn Gfn len := by
    have hre : mids.length * prodFn Bfn len ≤ ((d * numQ * qSpace.length) * prodFn Gfn len) * prodFn Bfn len := by
      calc mids.length * prodFn Bfn len
          ≤ (d * numQ * qSpace.length) * (prodFn Bfn len * prodFn Gfn len) := hcov_mul
        _ = ((d * numQ * qSpace.length) * prodFn Gfn len) * prodFn Bfn len := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hre hB_pos
  -- Evaluate `prodFn Gfn len` and merge `(x_{t+1} - Y) + (Y - x_{t+1}) = absDiff x_{t+1} Y`!
  cases hlen_eq : len with
  | zero => omega
  | succ len' =>
    have hG_eval : prodFn Gfn (len' + 1) =
        ((len' + 1 + 1) * W) *
        (2 ^ ((len' + 1) * len' / 2) * n ^ len' * (len' + 1) ^ len' *
          2 ^ (len' * Delta + ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum)) := by
      simp only [prodFn, Gfn, ↓reduceIte]
      have hlenW : (len + 1) * W = (len' + 1 + 1) * W := by rw [hlen_eq]
      rw [hlenW]
      congr 1
      have hsub : ∀ i < len',
          (if i + 1 = 0 then (len' + 1 + 1) * W
           else 2 ^ (len - (i + 1)) * (n * (len * 2 ^ (Delta + (Y - prof.getD (i + 1) 1 * Delta))))) =
          (2 ^ (len' - i) * 2 ^ (Delta + (Y - prof.getD (i + 1) 1 * Delta))) * (n * (len' + 1)) := by
        intro i _
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        rw [hlen_eq]
        have : len' + 1 - (i + 1) = len' - i := by omega
        rw [this]; ac_rfl
      rw [prodFn_congr _ _ len' hsub, prodFn_mul, prodFn_mul, prodFn_const, Nat.mul_pow,
          prodFn_pow2, prodFn_pow2]
      have htri : ((List.range len').map fun i => len' - i).sum = (len' + 1) * len' / 2 := by
        have hgen : ∀ k, ((List.range k).map fun i => k - i).sum = (k + 1) * k / 2 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
            have hcongr : ((List.range k).map ((fun i => k + 1 - i) ∘ Nat.succ)) =
                (List.range k).map (fun i => k - i) := by
              apply List.map_congr_left; intro x _; simp
            rw [hcongr, ih]
            have hmul : (k + 2) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by
              rw [Nat.add_mul, Nat.mul_comm (k + 1) k]; omega
            rw [hmul, Nat.mul_add_div (by decide)]
            simp
        exact hgen len'
      have hsum_add : ((List.range len').map fun i => Delta + (Y - prof.getD (i + 1) 1 * Delta)).sum =
          len' * Delta + ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum := by
        have hgen : ∀ (l : List Nat) (f : Nat → Nat),
            (l.map fun i => Delta + f i).sum = l.length * Delta + (l.map f).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons a as ih => simp [Nat.succ_mul, ih]; omega
        simpa [List.length_range] using hgen (List.range len') (fun i => Y - prof.getD (i + 1) 1 * Delta)
      rw [htri, hsum_add]
      ac_rfl
    have hmerge_sum :
        ((List.range len').map fun t => prof.getD (t + 1) 1 * Delta - Y).sum +
        ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum =
        profMedSum Delta prof := by
      unfold profMedSum
      have hlen_p : prof.length - 1 = len' := by omega
      have hmid_p : prof.length / 2 = mIdx := by omega
      rw [hlen_p, hmid_p]
      change ((List.range len').map fun t => prof.getD (t + 1) 1 * Delta - Y).sum +
          ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum =
          ((List.range len').map fun t => absDiff (prof.getD (t + 1) 1 * Delta) Y).sum
      have hgen : ∀ (l : List Nat) (f g : Nat → Nat),
          (l.map f).sum + (l.map g).sum = (l.map fun t => f t + g t).sum := by
        intro l f g
        induction l with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [hgen]; rfl
    rw [hlen_eq] at hmids_le hqSpace_len
    rw [hG_eval, hqSpace_len] at hmids_le
    have hsub1 : len' + 1 - 1 = len' := by omega
    rw [hsub1] at hmids_le
    have hfinal :
        (d * numQ * 2 ^ ((List.range len').map fun t => prof.getD (t + 1) 1 * Delta - Y).sum) *
          (((len' + 1 + 1) * W) *
            (2 ^ ((len' + 1) * len' / 2) * n ^ len' * (len' + 1) ^ len' *
              2 ^ (len' * Delta + ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum))) ≤
        n ^ (len' + 1) * (len' + 1 + 1) * (len' + 1) ^ (len' + 1) * sch5H A n *
          2 ^ ((len' + 1) * (len' + 1 - 1) / 2 + (len' + 1 - 1) * Delta + profMedSum Delta prof) := by
      have hd_numQ : d * (numQ * W) ≤ n * ((len' + 1) * sch5H A n) :=
        Nat.mul_le_mul hdn (by rw [← hlen_eq]; exact hnumQ_mul)
      have hpow_merge :
          2 ^ ((List.range len').map fun t => prof.getD (t + 1) 1 * Delta - Y).sum *
            2 ^ (len' * Delta + ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum) =
          2 ^ (len' * Delta + profMedSum Delta prof) := by
        rw [← Nat.pow_add]
        congr 1
        rw [← hmerge_sum]; omega
      have hL :
          (d * numQ * 2 ^ ((List.range len').map fun t => prof.getD (t + 1) 1 * Delta - Y).sum) *
            (((len' + 1 + 1) * W) *
              (2 ^ ((len' + 1) * len' / 2) * n ^ len' * (len' + 1) ^ len' *
                2 ^ (len' * Delta + ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum))) =
          (d * (numQ * W)) *
            (n ^ len' * (len' + 1 + 1) * (len' + 1) ^ len' *
              2 ^ ((len' + 1) * len' / 2) *
              (2 ^ ((List.range len').map fun t => prof.getD (t + 1) 1 * Delta - Y).sum *
               2 ^ (len' * Delta + ((List.range len').map fun t => Y - prof.getD (t + 1) 1 * Delta).sum))) := by
        ac_rfl
      have hR :
          n ^ (len' + 1) * (len' + 1 + 1) * (len' + 1) ^ (len' + 1) * sch5H A n *
            2 ^ ((len' + 1) * (len' + 1 - 1) / 2 + (len' + 1 - 1) * Delta + profMedSum Delta prof) =
          (n * ((len' + 1) * sch5H A n)) *
            (n ^ len' * (len' + 1 + 1) * (len' + 1) ^ len' *
              2 ^ ((len' + 1) * len' / 2) *
              2 ^ (len' * Delta + profMedSum Delta prof)) := by
        rw [hsub1, Nat.pow_succ n, Nat.pow_succ (len' + 1),
            Nat.pow_add 2 ((len' + 1) * len' / 2 + len' * Delta),
            Nat.pow_add 2 ((len' + 1) * len' / 2),
            Nat.pow_add 2 (len' * Delta)]
        ac_rfl
      rw [hL, hpow_merge, hR]
      exact Nat.mul_le_mul_right _ hd_numQ
    exact Nat.le_trans hmids_le hfinal

end MonotoneWalk5

/-! ## 4. Main End-to-End Universal Theorem: `c < n * 2 ^ (5 * A ^ 2)` -/

/-- All length-`k` tuples over `{1, ..., A}` (cardinality `A^k`). -/
def allProfiles (A : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 =>
      (List.range A).flatMap fun x =>
        (allProfiles A k).map fun xs => (x + 1) :: xs

theorem allProfiles_length (A : Nat) : ∀ k, (allProfiles A k).length = A ^ k := by
  intro k
  induction k with
  | zero => simp [allProfiles]
  | succ k ih =>
    simp only [allProfiles]
    have hlen : ∀ (xs : List Nat),
        (xs.flatMap fun x => (allProfiles A k).map fun t => (x + 1) :: t).length =
        xs.length * (allProfiles A k).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ihas =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ihas, List.length_cons, Nat.succ_mul]
        omega
    rw [hlen, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

theorem allProfiles_mem_iff (A : Nat) : ∀ k (v : List Nat),
    v ∈ allProfiles A k ↔ v.length = k ∧ ∀ b ∈ v, 1 ≤ b ∧ b ≤ A := by
  intro k
  induction k with
  | zero =>
    intro v; cases v with
    | nil => simp [allProfiles]
    | cons _ _ => simp [allProfiles]
  | succ k ih =>
    intro v; cases v with
    | nil => simp [allProfiles]
    | cons b bs =>
      constructor
      · intro h
        obtain ⟨x, hx, h'⟩ := List.mem_flatMap.mp h
        obtain ⟨ts, hts, heq⟩ := List.mem_map.mp h'
        have hx' := List.mem_range.mp hx
        obtain ⟨hb_eq, hts_eq⟩ := List.cons.inj heq
        have ⟨hlen, hrng⟩ := (ih ts).mp hts
        refine ⟨by rw [List.length_cons, ← hts_eq, hlen], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hrng y (by rw [hts_eq]; exact hy')
      · intro ⟨hlen, hrng⟩
        have hb := hrng b (by simp)
        have hbs : bs ∈ allProfiles A k := (ih bs).mpr ⟨by simp at hlen; omega, fun y hy => hrng y (by simp [hy])⟩
        exact List.mem_flatMap.mpr ⟨b - 1, List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨bs, hbs, by congr 1; omega⟩⟩

/-- End-to-end pure-kernel Lean 4 theorem (`c < n * 2 ^ (5 * A ^ 2)` for ALL `n >= 1`):
    For every integer `n >= 1`, every `A >= 1` with `2 * n <= 2 ^ (A ^ 3)`, and every
    characteristic-free content-graded alternating Lie ring `L : GradedLieRing d` with
    per-generator active output budgets `|H_b| <= n`, every nonzero full-support left-normed
    word satisfies
      `word.length < n * 2 ^ (5 * A ^ 2)`. -/
theorem subexp_five_lie {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hn : 1 ≤ n) (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 3))
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    word.length < n * 2 ^ (5 * A ^ 2) := by
  by_cases hn2 : 2 ≤ n
  · by_cases hlt : word.length < n * 2 ^ (5 * A ^ 2)
    · exact hlt
    · exfalso
      have hbig : n * 2 ^ (5 * A ^ 2) ≤ word.length := by omega
      have hquad : word.length ≤ n * n := quad_lie_bound L n hn2 hRank word hall hnz
      have hA6 : 6 ≤ A := force_A_ge_6 n A word.length hn h2n hquad hbig
      have hlong : 2 * n < word.length := by
        have hpow : 4 ≤ 2 ^ (5 * A ^ 2) := by
          have h1 : 2 ^ 2 ≤ 2 ^ (5 * A ^ 2) := Nat.pow_le_pow_right (by decide) (by
            have : 6 * 6 ≤ A * A := Nat.mul_le_mul hA6 hA6
            have hsq : A ^ 2 = A * A := by simp [Nat.pow_succ]
            omega)
          simpa using h1
        have : 4 * n ≤ n * 2 ^ (5 * A ^ 2) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left n hpow
        omega
      have ⟨_, hdn_lt⟩ := content_gives_d_lt_n L n hn hRank word hall hnz hlong
      have hdn : d ≤ n := Nat.le_of_lt hdn_lt
      have hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb := by
        intro b
        obtain ⟨Hb, hlen, hcov⟩ := hRank b
        refine ⟨Hb.map cDeg, by simpa using hlen, ?_⟩
        intro deg ⟨α, hact, hdeg⟩
        exact List.mem_map.mpr ⟨α, hcov α hact, hdeg⟩
      cases hword : word with
      | nil => rw [hword] at hnz; exact absurd rfl hnz
      | cons a0 as0 =>
        let st0 : StageState L :=
          ⟨LinearCtx.id L, a0, as0, by rw [evalWord_combFrom, ← hword]; exact hnz⟩
        have hst0_k : st0.k = word.length := by simp [st0, StageState.k, hword]; omega
        let u := u5 A
        let s0 := s0_5 A
        let Lw := L5 A
        let Mwin := M5 A
        let Delta := schDelta A
        let F := winF5 A
        have hbud0 : budget5 A n 1 u ≤ st0.k := by
          rw [hst0_k]
          exact Nat.le_trans
            (Nat.le_trans (winP5_slot_fit n A hn2 hA6)
              (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) (fitExp5_le A hA6))))
            hbig
        have hA2_eq : A ^ 2 = A * A := by rw [Nat.pow_succ, Nat.pow_one]
        have h6A_le : 6 * A ≤ A * A := Nat.mul_le_mul_right A hA6
        have hMwin_pos : 1 ≤ Mwin := by dsimp only [Mwin, M5]; rw [hA2_eq]; omega
        have hLw_ge10 : 10 ≤ Lw := by dsimp only [Lw, L5]; omega
        have hs0_ge1 : 1 ≤ s0 := by dsimp only [s0, s0_5]; rw [hA2_eq]; omega
        have hF_pos : 1 ≤ F := by
          have hsp := win5_span_gt A hA6
          by_cases hF0 : winF5 A = 0
          · rw [hF0] at hsp; simp at hsp
          · dsimp only [F]; omega
        -- Full path space `allPaths := idxSpace (schD n) 1 u`
        let allPaths := idxSpace (schD n) 1 u
        let pathWalk (v : List Nat) (hv : v ∈ allPaths) :=
          runWalk5 L A n hDegRank hA6 h2n 1 u st0 v (by omega) (by omega) hv hbud0
        let winBins (r : Nat) (v : List Nat) : List Nat :=
          if hv : v ∈ allPaths then ((pathWalk v hv).bins.drop (s0 + r - 1)).take Lw else []
        let badAt (r : Nat) (v : List Nat) : Bool :=
          decide (profMedSum Delta (winBins r v) < F)
        -- For every fixed window `r < Mwin`, prove `Mwin * (allPaths.filter (badAt r)).length < allPaths.length`!
        have hbad_win : ∀ r < Mwin,
            Mwin * (allPaths.filter (badAt r)).length < allPaths.length := by
          intro r hr
          let j := s0 + r
          let l1 := j - 1
          let l2 := Lw
          let l3 := u - (l1 + l2)
          have hsum_len : l1 + l2 + l3 = u := by
            dsimp only [l1, l2, l3, j, s0, Lw, u, s0_5, L5, u5, Mwin, M5] at hr ⊢
            rw [hA2_eq]; omega
          have hj1 : 1 ≤ j := by dsimp only [j]; omega
          have hju : j + l2 ≤ u + 1 := by
            dsimp only [j, l2, s0, Lw, u, s0_5, L5, u5, Mwin, M5] at hr ⊢
            rw [hA2_eq]; omega
          have hbud12 : budget5 A n 1 (l1 + l2) ≤ st0.k := by
            have h1 : budget5 A n 1 (l1 + l2) ≤ budget5 A n 1 u := by
              unfold budget5
              rw [← hsum_len, slotSum5_add A n 1 (l1 + l2) l3]; omega
            exact Nat.le_trans h1 hbud0
          let pred12 (p12 : List Nat) : Bool :=
            if hp12 : p12 ∈ idxSpace (schD n) 1 (l1 + l2) then
              let wk12 := runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2) st0 p12 (by omega) (by omega) hp12 hbud12
              decide (profMedSum Delta (wk12.bins.drop l1) < F)
            else false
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
            have hbud_cast : budget5 A n 1 (l1 + l2 + l3) ≤ st0.k := by
              rw [hsum_len]; exact hbud0
            obtain ⟨hbud1', _, hbins_cat, _⟩ :=
              runWalk5_append L A n hDegRank hA6 h2n 1 (l1 + l2) l3 st0
                (v.take (l1 + l2)) (v.drop (l1 + l2)) (by omega) (by omega) htk_mem hdr_mem hv_cast hbud_cast
            have hbins_eq : winBins r v =
                (runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2) st0 (v.take (l1 + l2)) (by omega) (by omega) htk_mem hbud12).bins.drop l1 := by
              simp only [winBins, hv, ↓reduceDIte]
              have hcast_bins : (pathWalk v hv).bins =
                  (runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2 + l3) st0 (v.take (l1 + l2) ++ v.drop (l1 + l2))
                    (by omega) (by omega) hv_cast hbud_cast).bins := by
                have hgen : ∀ (k : Nat) (hk : k = u) (w : List Nat) (hw : w = v)
                    (hu : 1 + k ≤ u5 A + 1) (hm : w ∈ idxSpace (schD n) 1 k)
                    (hb : budget5 A n 1 k ≤ st0.k),
                    (runWalk5 L A n hDegRank hA6 h2n 1 k st0 w (by omega) hu hm hb).bins =
                    (pathWalk v hv).bins := by
                  intro k hk w hw; subst hk; subst hw; intros; rfl
                exact (hgen (l1 + l2 + l3) hsum_len _ hcat (by omega) hv_cast hbud_cast).symm
              rw [hcast_bins, hbins_cat]
              have hlen12 : (runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2) st0 (v.take (l1 + l2)) (by omega) (by omega) htk_mem hbud1').bins.length = l1 + l2 :=
                (runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2) st0 (v.take (l1 + l2)) (by omega) (by omega) htk_mem hbud1').hbin_len
              have hdrop_take : ∀ ys : List Nat,
                  (((runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2) st0 (v.take (l1 + l2)) (by omega) (by omega) htk_mem hbud1').bins ++
                    ys).drop l1).take l2 =
                  (runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2) st0 (v.take (l1 + l2)) (by omega) (by omega) htk_mem hbud1').bins.drop l1 := by
                intro ys
                rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen12])]
                exact list_take_eq_self _ l2 (by simp [hlen12])
              exact hdrop_take _
            simp only [badAt, pred12, htk_mem, ↓reduceDIte, hbins_eq]
          -- For every prefix `p1 ∈ idxSpace (schD n) 1 l1`, bound bad middle continuations!
          have hmid_strict : ∀ p1 ∈ idxSpace (schD n) 1 l1,
              Mwin * ((idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)).length <
                prodD (schD n) (1 + l1) l2 := by
            intro p1 hp1
            have hbud1 : budget5 A n 1 l1 ≤ st0.k := by
              have : budget5 A n 1 l1 ≤ budget5 A n 1 (l1 + l2) := by
                unfold budget5; rw [slotSum5_add]; omega
              exact Nat.le_trans this hbud12
            let st1 := (runWalk5 L A n hDegRank hA6 h2n 1 l1 st0 p1 (by omega) (by omega) hp1 hbud1).endSt
            have hbud2 : budget5 A n j l2 ≤ st1.k := by
              have hgen : ∀ (start k : Nat) (stx : StageState L) (v : List Nat)
                  (hs1 : 1 ≤ start) (hsu : start + (k + l2) ≤ u5 A + 1)
                  (hv : v ∈ idxSpace (schD n) start k)
                  (hb_all : budget5 A n start (k + l2) ≤ stx.k)
                  (hb1 : budget5 A n start k ≤ stx.k),
                  budget5 A n (start + k) l2 ≤
                    (runWalk5 L A n hDegRank hA6 h2n start k stx v hs1 (by omega) hv hb1).endSt.k := by
                intro start k
                induction k generalizing start with
                | zero =>
                  intro stx v _ _ _ hb_all _
                  simpa [runWalk5, runWalkPair5] using hb_all
                | succ k ih =>
                  intro stx v hs1 hsu hv hb_all hb1
                  have hlen := ((idxSpace_spec _ _ _ _).mp hv).1
                  cases v with
                  | nil => simp at hlen
                  | cons x xs =>
                    have hk_stx : sch5P A n 1 1 < stx.k := by unfold budget5 at hb_all; omega
                    let b := chooseBin5 L A n hDegRank hA6 h2n stx start
                    have hb_sp := chooseBin5_spec L A n hDegRank hA6 h2n stx start hs1 (by omega) hk_stx
                    have hgs := chooseInputs5_spec L A n hDegRank hA6 h2n stx start hs1 (by omega) hk_stx
                    have hx_lt : x < schD n start := ((idxSpace_spec _ _ _ _).mp hv).2 0 (Nat.zero_lt_succ _)
                    let p := (chooseInputs5 L A n hDegRank hA6 h2n stx start)[x]'(by rw [hgs.1]; exact hx_lt)
                    have hp_sp := hgs.2.2 p (List.getElem_mem _)
                    have hp_Ps1 : p ≤ sch5P A n start 1 := Nat.le_trans hp_sp.2.1 (sch5P_anti_d A n start 1 b hb_sp.1)
                    have hp_P11 : p ≤ sch5P A n 1 1 := Nat.le_trans hp_sp.2.1 (sch5P_le_P11 A n start b hs1 hb_sp.1)
                    have hpk : p < stx.k := Nat.lt_of_le_of_lt hp_P11 hk_stx
                    let step := detMinStep L n hDegRank stx p hp_sp.1 hpk
                    have hw_2n : step.w < p + 2 * n := detMinStep_w_le_2n L n hDegRank stx p hp_sp.1 hpk
                    have hk_next : step.next.k = stx.k - step.w := by
                      rw [MinSplitStep.next, childOfSplit_k, step.hUlen]
                    have hb_all' : budget5 A n (start + 1) (k + l2) ≤ step.next.k := by
                      have hstep_eq : k + 1 + l2 = (k + l2) + 1 := by omega
                      rw [hstep_eq] at hb_all
                      unfold budget5 slotSum5 at hb_all
                      unfold budget5; omega
                    have hb1' : budget5 A n (start + 1) k ≤ step.next.k := by
                      unfold budget5 at hb_all' ⊢; rw [slotSum5_add] at hb_all'; omega
                    have hxs_mem : xs ∈ idxSpace (schD n) (start + 1) k := by
                      rw [idxSpace_spec]
                      refine ⟨by simp at hlen; omega, fun t ht => ?_⟩
                      have := ((idxSpace_spec _ _ _ _).mp hv).2 (t + 1) (by simp; omega)
                      have hadd : start + (t + 1) = start + 1 + t := by omega
                      simpa [hadd] using this
                    have hrec := ih (start + 1) step.next xs (by omega) (by omega) hxs_mem hb_all' hb1'
                    have hbeq : budget5 A n (start + (k + 1)) l2 = budget5 A n (start + 1 + k) l2 := by
                      rw [show start + (k + 1) = start + 1 + k by omega]
                    simp only [runWalk5, runWalkPair5]
                    exact Nat.le_trans (Nat.le_of_eq hbeq) hrec
              have hres := hgen 1 l1 st0 p1 (by omega) (by omega) hp1 hbud12 hbud1
              have h1l1 : 1 + l1 = j := by dsimp only [l1]; omega
              have hbeq : budget5 A n j l2 = budget5 A n (1 + l1) l2 := by rw [h1l1]
              exact Nat.le_trans (Nat.le_of_eq hbeq) hres
            have h1l1 : 1 + l1 = j := by dsimp only [l1]; omega
            let badMids := (idxSpace (schD n) j l2).filter fun mid =>
              if hmid : mid ∈ idxSpace (schD n) j l2 then
                decide (profMedSum Delta (runWalk5 L A n hDegRank hA6 h2n j l2 st1 mid hj1 hju hmid hbud2).bins < F)
              else false
            have hlen_eq_bad :
                ((idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)).length = badMids.length := by
              rw [h1l1]
              congr 1
              have hgen : ∀ (l : List (List Nat)) (p q : List Nat → Bool),
                  (∀ x ∈ l, p x = q x) → l.filter p = l.filter q := by
                intro l p q hpq
                induction l with
                | nil => simp
                | cons a as ih =>
                  have h0 := hpq a (by simp)
                  have ht := ih (fun x hx => hpq x (by simp [hx]))
                  simp only [List.filter_cons, h0, ht]
              apply hgen (idxSpace (schD n) j l2)
              intro p2 hp2
              have hp12 : p1 ++ p2 ∈ idxSpace (schD n) 1 (l1 + l2) := by
                have h1 := (idxSpace_spec _ _ _ _).mp hp1
                have h2 := (idxSpace_spec _ _ _ _).mp hp2
                rw [idxSpace_spec]
                refine ⟨by simp [h1.1, h2.1], fun t ht => ?_⟩
                by_cases htl1 : t < l1
                · rw [List.getElem_append_left (by omega)]
                  exact h1.2 t (by omega)
                · rw [List.getElem_append_right (by omega)]
                  have hsub := h2.2 (t - p1.length) (by simp at ht; omega)
                  have hadd : j + (t - p1.length) = 1 + t := by omega
                  rwa [hadd] at hsub
              have hp2' : p2 ∈ idxSpace (schD n) (1 + l1) l2 := by rwa [h1l1]
              obtain ⟨hbud1', hbud2', hbins_cat, _⟩ :=
                runWalk5_append L A n hDegRank hA6 h2n 1 l1 l2 st0 p1 p2
                  (by omega) (by omega) hp1 hp2' hp12 hbud12
              have hdrop_eq :
                  (runWalk5 L A n hDegRank hA6 h2n 1 (l1 + l2) st0 (p1 ++ p2) (by omega) (by omega) hp12 hbud12).bins.drop l1 =
                  (runWalk5 L A n hDegRank hA6 h2n j l2 st1 p2 hj1 hju hp2 hbud2).bins := by
                rw [hbins_cat, list_drop_append_eq _ _ l1 (runWalk5 L A n hDegRank hA6 h2n 1 l1 st0 p1 (by omega) (by omega) hp1 hbud1').hbin_len]
                have hgen2 : ∀ (s1 s2 : Nat) (hs : s1 = s2) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
                    (hu1 : s1 + l2 ≤ u5 A + 1) (hu2 : s2 + l2 ≤ u5 A + 1)
                    (hm1 : p2 ∈ idxSpace (schD n) s1 l2) (hm2 : p2 ∈ idxSpace (schD n) s2 l2)
                    (hb1 : budget5 A n s1 l2 ≤ st1.k) (hb2 : budget5 A n s2 l2 ≤ st1.k),
                    (runWalk5 L A n hDegRank hA6 h2n s1 l2 st1 p2 hs1 hu1 hm1 hb1).bins =
                    (runWalk5 L A n hDegRank hA6 h2n s2 l2 st1 p2 hs2 hu2 hm2 hb2).bins := by
                  intro s1 s2 hs; subst hs; intros; rfl
                exact hgen2 (1 + l1) j h1l1 (by omega) hj1 (by omega) hju hp2' hp2 hbud2' hbud2
              simp only [pred12, hp12, hp2, ↓reduceDIte, hdrop_eq]
            rw [hlen_eq_bad]
            -- Partition `badMids` by profile `prof ∈ allProfiles A l2`!
            let profOf (mid : List Nat) : List Nat :=
              if hmid : mid ∈ idxSpace (schD n) j l2 then
                (runWalk5 L A n hDegRank hA6 h2n j l2 st1 mid hj1 hju hmid hbud2).bins
              else []
            have hprof_cov : ∀ mid ∈ badMids, profOf mid ∈ allProfiles A l2 := by
              intro mid hmid
              have hmid_sp : mid ∈ idxSpace (schD n) j l2 := (List.mem_filter.mp hmid).1
              simp only [profOf, hmid_sp, ↓reduceDIte]
              rw [allProfiles_mem_iff]
              exact ⟨(runWalk5 L A n hDegRank hA6 h2n j l2 st1 mid hj1 hju hmid_sp hbud2).hbin_len,
                     (runWalk5 L A n hDegRank hA6 h2n j l2 st1 mid hj1 hju hmid_sp hbud2).hbins_rng⟩
            let Bprof := n ^ l2 * (l2 + 1) * l2 ^ l2 * sch5H A n *
                2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + (F - 1))
            have hprof_fib : ∀ prof ∈ allProfiles A l2,
                (badMids.filter (fun mid => decide (profOf mid = prof))).length ≤ Bprof := by
              intro prof hprof
              let fib := badMids.filter (fun mid => decide (profOf mid = prof))
              show fib.length ≤ Bprof
              by_cases hne : fib = []
              · rw [hne]; exact Nat.zero_le _
              · obtain ⟨m0, hm0_fib⟩ := List.exists_mem_of_ne_nil fib hne
                have hm0_bad : m0 ∈ badMids := (List.mem_filter.mp hm0_fib).1
                have hm0_sp : m0 ∈ idxSpace (schD n) j l2 := (List.mem_filter.mp hm0_bad).1
                have hm0_prof : (runWalk5 L A n hDegRank hA6 h2n j l2 st1 m0 hj1 hju hm0_sp hbud2).bins = prof := by
                  have h1 := of_decide_eq_true (List.mem_filter.mp hm0_fib).2
                  simp only [profOf, hm0_sp, ↓reduceDIte] at h1; exact h1
                have hprof_lt_F : profMedSum Delta prof < F := by
                  have h1 := (List.mem_filter.mp hm0_bad).2
                  simp only [hm0_sp, ↓reduceDIte, decide_eq_true_eq] at h1
                  rwa [hm0_prof] at h1
                have hprof_len : prof.length = l2 := ((allProfiles_mem_iff A l2 prof).mp hprof).1
                have hprof_rng : ∀ b ∈ prof, 1 ≤ b ∧ b ≤ A := ((allProfiles_mem_iff A l2 prof).mp hprof).2
                have hprof_mono : ∀ idx (h1 : idx + 1 < prof.length), prof[idx]'(by omega) ≤ prof[idx + 1]'h1 := by
                  rw [← hm0_prof]
                  exact (runWalk5 L A n hDegRank hA6 h2n j l2 st1 m0 hj1 hju hm0_sp hbud2).hbins_mono
                have hdec := decode_window_profile_median L A n hDegRank hA6 h2n hdn
                  j l2 hj1 (by omega) hju st1 hbud2 prof hprof_len hprof_rng hprof_mono
                have hsub_fib : fib.length ≤
                    ((idxSpace (schD n) j l2).filter fun mid =>
                      if hmid : mid ∈ idxSpace (schD n) j l2 then
                        decide ((runWalk5 L A n hDegRank hA6 h2n j l2 st1 mid hj1 hju hmid hbud2).bins = prof)
                      else false).length := by
                  apply nodup_le_of_subset _ _ (nodup_filter _ (nodup_filter _ (idxSpace_nodup (schD n) j l2)))
                  intro x hx
                  have hx_bad : x ∈ badMids := (List.mem_filter.mp hx).1
                  have hx_sp : x ∈ idxSpace (schD n) j l2 := (List.mem_filter.mp hx_bad).1
                  have hx_pr := of_decide_eq_true (List.mem_filter.mp hx).2
                  simp only [profOf, hx_sp, ↓reduceDIte] at hx_pr
                  exact List.mem_filter.mpr ⟨hx_sp, by simp only [hx_sp, ↓reduceDIte, decide_eq_true_eq]; exact hx_pr⟩
                have hle1 : fib.length ≤ n ^ l2 * (l2 + 1) * l2 ^ l2 * sch5H A n *
                    2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + profMedSum Delta prof) :=
                  Nat.le_trans hsub_fib hdec
                have hpow_le : 2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + profMedSum Delta prof) ≤
                    2 ^ (l2 * (l2 - 1) / 2 + (l2 - 1) * Delta + (F - 1)) :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                exact Nat.le_trans hle1 (Nat.mul_le_mul_left _ hpow_le)
            have hsum_bad : badMids.length ≤ (allProfiles A l2).length * Bprof := by
              have hsum_tag : ∀ (ts : List (List Nat)) (xs : List (List Nat)),
                  (∀ x ∈ xs, profOf x ∈ ts) →
                  (∀ t ∈ ts, (xs.filter (fun x => decide (profOf x = t))).length ≤ Bprof) →
                  xs.length ≤ ts.length * Bprof := by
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
                  have h1 : xs1.length ≤ Bprof := hfb t0 (by simp)
                  have h2 : xs2.length ≤ ts.length * Bprof := by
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
                      exact Nat.le_trans hsub (hfb t (by simp [ht]))
                  rw [hsp, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
              exact hsum_tag (allProfiles A l2) badMids hprof_cov hprof_fib
            rw [allProfiles_length] at hsum_bad
            -- Compare `Mwin * badMids.length < prodD (schD n) j l2` directly via `win5_budget_lt`!
            rw [h1l1, prodD_schD n j l2 hj1]
            have hcore := win5_budget_lt n A r (F - 1) hA6 h2n (by dsimp only [F]; omega)
            have hpos : 0 < n ^ l2 * 2 ^ (l2 * (l2 - 1) / 2) :=
              Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
            have hDelta_eq : Delta = A ^ 2 := by dsimp only [Delta, schDelta]; rw [hA2_eq]
            have hmul_le : Mwin * badMids.length ≤
                (M5 A * A ^ (L5 A) * (L5 A + 1) * (L5 A) ^ (L5 A) * sch5H A n *
                  2 ^ ((L5 A - 1) * A ^ 2 + (F - 1))) *
                (n ^ l2 * 2 ^ (l2 * (l2 - 1) / 2)) := by
              calc Mwin * badMids.length
                  ≤ Mwin * (A ^ l2 * Bprof) := Nat.mul_le_mul_left _ hsum_bad
                _ = (M5 A * A ^ (L5 A) * (L5 A + 1) * (L5 A) ^ (L5 A) * sch5H A n *
                      2 ^ ((L5 A - 1) * A ^ 2 + (F - 1))) *
                    (n ^ l2 * 2 ^ (l2 * (l2 - 1) / 2)) := by
                    dsimp only [Bprof, Mwin, l2, Lw]
                    rw [hDelta_eq, show L5 A * (L5 A - 1) / 2 + (L5 A - 1) * A ^ 2 + (F - 1) =
                        L5 A * (L5 A - 1) / 2 + ((L5 A - 1) * A ^ 2 + (F - 1)) by omega,
                        Nat.pow_add]
                    ac_rfl
            have hrhs_eq : n ^ l2 * 2 ^ (l2 * (j - 1) + l2 * (l2 - 1) / 2) =
                2 ^ (L5 A * (s0_5 A + r - 1)) * (n ^ l2 * 2 ^ (l2 * (l2 - 1) / 2)) := by
              rw [Nat.pow_add]; dsimp only [l2, Lw, j, s0]; ac_rfl
            rw [hrhs_eq]
            exact Nat.lt_of_le_of_lt hmul_le (Nat.mul_lt_mul_of_pos_right hcore hpos)
          -- Lift `hmid_strict` from `l2` to full `allPaths` (`l1 + l2 + l3 = u`)!
          have hlift : Mwin * ((idxSpace (schD n) 1 (l1 + l2 + l3)).filter fun v => pred12 (v.take (l1 + l2))).length <
              prodD (schD n) 1 (l1 + l2 + l3) := by
            have hsp1 := filter_idxSpace_split (schD n) 1 (l1 + l2) l3 (fun v => pred12 (v.take (l1 + l2)))
            have hsp2 := filter_idxSpace_split (schD n) 1 l1 l2 pred12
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
                Mwin * ((idxSpace (schD n) 1 l1).map fun p1 =>
                  ((idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)).length).sum <
                prodD (schD n) 1 l1 * prodD (schD n) (1 + l1) l2 := by
              rw [← idxSpace_length (schD n) 1 l1]
              have hgen : ∀ (l : List (List Nat)) (f : List Nat → Nat) (B : Nat),
                  l ≠ [] → (∀ a ∈ l, Mwin * f a < B) → Mwin * (l.map f).sum < l.length * B := by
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
              apply hgen _ _ _
                (by intro h; have := congrArg List.length h; rw [idxSpace_length] at this; simp at this; omega)
                hmid_strict
            have hmul_lt : (Mwin * ((idxSpace (schD n) 1 l1).map fun p1 =>
                ((idxSpace (schD n) (1 + l1) l2).filter fun p2 => pred12 (p1 ++ p2)).length).sum) *
                prodD (schD n) (1 + l1 + l2) l3 <
                (prodD (schD n) 1 l1 * prodD (schD n) (1 + l1) l2) * prodD (schD n) (1 + l1 + l2) l3 :=
              Nat.mul_lt_mul_of_pos_right hsum_strict hl3_pos
            have hadd : 1 + (l1 + l2) = 1 + l1 + l2 := by omega
            rw [hadd]
            simpa [Nat.mul_assoc] using hmul_lt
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
        -- Union bound over all `r < Mwin`: exists `v* ∈ allPaths` with `badAt r v* = false` for ALL `r < Mwin`!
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
          have hsum_lt : ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum < allPaths.length := by
            have hmul_sum : Mwin * ((List.range Mwin).map fun r => (allPaths.filter (badAt r)).length).sum <
                Mwin * allPaths.length := by
              have hgen : ∀ (rs : List Nat), rs ≠ [] →
                  (∀ r ∈ rs, Mwin * (allPaths.filter (badAt r)).length < allPaths.length) →
                  Mwin * (rs.map fun r => (allPaths.filter (badAt r)).length).sum < rs.length * allPaths.length := by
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
            exact Nat.lt_of_mul_lt_mul_left hmul_sum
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
        -- Extract the good path `v*` and apply `median_overlap_odd_le` + `win5_span_gt`!
        obtain ⟨vstar, hvstar, hgood_all⟩ := hex_good
        let wk := pathWalk vstar hvstar
        let x (i : Nat) : Nat :=
          if h : 1 ≤ i ∧ i ≤ u then wk.bins.getD (i - 1) 1 * Delta
          else if i = 0 then Delta else A * Delta
        have hx_mono : ∀ i, x i ≤ x (i + 1) := by
          intro i
          by_cases h0 : i = 0
          · subst h0
            have hcond : 1 ≤ 1 ∧ 1 ≤ u := by dsimp only [u, u5]; rw [hA2_eq]; omega
            simp only [x, Nat.zero_add, hcond.1, hcond.2, and_self, ↓reduceDIte, ↓reduceIte]
            have hlt0 : 0 < wk.bins.length := by rw [wk.hbin_len]; dsimp only [u, u5]; rw [hA2_eq]; omega
            rw [list_getD_eq_getElem wk.bins 0 1 hlt0]
            have hge1 := (wk.hbins_rng _ (List.getElem_mem hlt0)).1
            calc Delta = 1 * Delta := (Nat.one_mul Delta).symm
              _ ≤ wk.bins[0]'hlt0 * Delta := Nat.mul_le_mul_right Delta hge1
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
        have hx_span : ∀ i j, x j ≤ x i + (A - 1) * Delta := by
          intro i j
          have hx_ge : Delta ≤ x i := by
            by_cases h1 : 1 ≤ i ∧ i ≤ u
            · simp only [x, h1.1, h1.2, and_self, ↓reduceDIte]
              have hlt : i - 1 < wk.bins.length := by rw [wk.hbin_len]; omega
              rw [list_getD_eq_getElem wk.bins (i - 1) 1 hlt]
              have hge1 := (wk.hbins_rng _ (List.getElem_mem hlt)).1
              calc Delta = 1 * Delta := (Nat.one_mul Delta).symm
                _ ≤ wk.bins[i - 1]'hlt * Delta := Nat.mul_le_mul_right Delta hge1
            · by_cases h0 : i = 0
              · simp [x, h0]
              · simp only [x, h1, h0, ↓reduceDIte, ↓reduceIte]
                calc Delta = 1 * Delta := (Nat.one_mul Delta).symm
                  _ ≤ A * Delta := Nat.mul_le_mul_right Delta (by omega)
          have hx_le : x j ≤ A * Delta := by
            by_cases h1 : 1 ≤ j ∧ j ≤ u
            · simp only [x, h1.1, h1.2, and_self, ↓reduceDIte]
              have hlt : j - 1 < wk.bins.length := by rw [wk.hbin_len]; omega
              rw [list_getD_eq_getElem wk.bins (j - 1) 1 hlt]
              exact Nat.mul_le_mul_right Delta (wk.hbins_rng _ (List.getElem_mem hlt)).2
            · by_cases h0 : j = 0
              · simp only [x, h0, ↓reduceIte, show ¬ (1 ≤ 0 ∧ 0 ≤ u) by omega, ↓reduceDIte]
                calc Delta = 1 * Delta := (Nat.one_mul Delta).symm
                  _ ≤ A * Delta := Nat.mul_le_mul_right Delta (by omega)
              · simp [x, h1, h0]
          have hsub : A * Delta = (A - 1) * Delta + Delta := by
            have hA1 : A = (A - 1) + 1 := by omega
            calc A * Delta = ((A - 1) + 1) * Delta := congrArg (· * Delta) hA1
              _ = (A - 1) * Delta + Delta := by rw [Nat.add_mul, Nat.one_mul]
          omega
        -- Each window `r < Mwin` has odd-length median cost `>= F`!
        let pMed := A - 2
        have h2p1 : 2 * pMed + 1 = Lw - 1 := by dsimp only [pMed, Lw, L5]; omega
        have hwin_ge_F : ∀ r < Mwin,
            F ≤ total (fun t => absDiff (x ((s0 + 1) + r + t)) (x ((s0 + 1) + r + pMed))) (2 * pMed + 1) := by
          intro r hr
          have hfalse := hgood_all r hr
          simp only [badAt, decide_eq_false_iff_not, Nat.not_lt] at hfalse
          have hwb_len : (winBins r vstar).length = Lw := by
            have hlen_u : (pathWalk vstar hvstar).bins.length = u := wk.hbin_len
            simp only [winBins, hvstar, ↓reduceDIte, List.length_take, List.length_drop, hlen_u]
            dsimp only [s0, Lw, u, Mwin, s0_5, L5, u5, M5] at hr ⊢
            rw [hA2_eq]; omega
          have hmatch : profMedSum Delta (winBins r vstar) =
              total (fun t => absDiff (x ((s0 + 1) + r + t)) (x ((s0 + 1) + r + pMed))) (2 * pMed + 1) := by
            unfold profMedSum
            rw [hwb_len, total_eq_range_sum, h2p1]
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
                dsimp only [s0, Lw, u, Mwin, s0_5, L5, u5, M5] at hr hidx ⊢
                rw [hA2_eq]; omega
              have hlt_all : s0 + r - 1 + idx < wk.bins.length := by
                rw [wk.hbin_len]; dsimp only [s0, Lw, u, Mwin, s0_5, L5, u5, M5] at hr hidx ⊢
                rw [hA2_eq]; omega
              rw [list_getD_eq_getElem _ idx 1 hlt_tk, list_getD_eq_getElem _ (s0 + r - 1 + idx) 1 hlt_all]
              simp [List.getElem_take, List.getElem_drop]
            have h1 : (winBins r vstar).getD (t + 1) 1 * Delta = x ((s0 + 1) + r + t) := by
              rw [hget_wb (t + 1) (by omega)]
              have hcond : 1 ≤ (s0 + 1) + r + t ∧ (s0 + 1) + r + t ≤ u := by
                dsimp only [s0, Lw, u, Mwin, s0_5, L5, u5, M5] at hr ht_lt ⊢
                rw [hA2_eq]; omega
              have hidx_eq : (s0 + 1) + r + t - 1 = s0 + r - 1 + (t + 1) := by omega
              simp only [x, hcond.1, hcond.2, and_self, ↓reduceDIte, hidx_eq]
            have h2 : (winBins r vstar).getD (Lw / 2) 1 * Delta = x ((s0 + 1) + r + pMed) := by
              have hhalf : Lw / 2 = pMed + 1 := by dsimp only [Lw, L5, pMed]; omega
              rw [hget_wb (Lw / 2) (by omega), hhalf]
              have hcond : 1 ≤ (s0 + 1) + r + pMed ∧ (s0 + 1) + r + pMed ≤ u := by
                dsimp only [s0, Lw, u, Mwin, pMed, s0_5, L5, u5, M5] at hr ⊢
                rw [hA2_eq]; omega
              have hidx_eq : (s0 + 1) + r + pMed - 1 = s0 + r - 1 + (pMed + 1) := by omega
              simp only [x, hcond.1, hcond.2, and_self, ↓reduceDIte, hidx_eq]
            rw [h1, h2]
          rw [← hmatch]; exact hfalse
        have hsum_ge : Mwin * F ≤
            total (fun r => total (fun t => absDiff (x ((s0 + 1) + r + t)) (x ((s0 + 1) + r + pMed))) (2 * pMed + 1)) Mwin := by
          have h1 := total_le Mwin (fun _ => F)
            (fun r => total (fun t => absDiff (x ((s0 + 1) + r + t)) (x ((s0 + 1) + r + pMed))) (2 * pMed + 1))
            hwin_ge_F
          rwa [total_const] at h1
        have hover := median_overlap_odd_le x hx_mono ((A - 1) * Delta) hx_span (s0 + 1) Mwin pMed
        have hle := Nat.le_trans hsum_ge hover
        have hDelta_eq : Delta = A ^ 2 := by dsimp only [Delta, schDelta]; rw [hA2_eq]
        have hp1 : pMed + 1 = A - 1 := by dsimp only [pMed]; omega
        rw [hp1, hDelta_eq] at hle
        have hgt := win5_span_gt A hA6
        dsimp only [Mwin, F, pMed] at hle
        omega
  · -- Base case `n = 1`: `word.length <= 2 < 32 <= 1 * 2 ^ (5 * A ^ 2)`!
    have hn1 : n = 1 := by omega
    subst hn1
    have hle2 : word.length ≤ 2 := by
      by_cases hgt : 2 * 1 < word.length
      · have ⟨hd3, hd1⟩ := content_gives_d_lt_n L 1 (Nat.le_refl 1) hRank word hall hnz hgt
        omega
      · omega
    have hpow : 32 ≤ 2 ^ (5 * A ^ 2) := by
      have hA2 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A (by omega)
      have h1 : 2 ^ 5 ≤ 2 ^ (5 * A ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h32 : 2 ^ 5 = 32 := rfl
      omega
    rw [Nat.one_mul]; omega


end Kourovka1531AUniformLinearBoundForClass.SubexpFiveLie
