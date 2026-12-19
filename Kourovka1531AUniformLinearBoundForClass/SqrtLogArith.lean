/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogDefs

/-!
# Binomial and cutoff arithmetic for the TRANSPORT walk

Pascal recursion, positivity and monotonicity of the cutoffs
`P(i,e) = (H₀+2n) binom(u−i+A−e, A−e) − 2n` (`u = 8A`), and the bounds
`c₀ ≤ n 2^(19A)` and the budget inequality used by the walk.

Core-only (no Mathlib).
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## Binomial basics -/

theorem arith_binom_zero (m : Nat) : binom m 0 = 1 := by
  cases m <;> rfl

theorem arith_binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem arith_binom_succ_succ (m k : Nat) :
    binom (m + 1) (k + 1) = binom m k + binom m (k + 1) := rfl

theorem binom_pos {m k : Nat} (h : k ≤ m) : 1 ≤ binom m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rw [arith_binom_zero]; exact Nat.le_refl _
    | succ k => omega
  | succ m ih =>
    cases k with
    | zero => rw [arith_binom_zero]; exact Nat.le_refl _
    | succ k =>
      have h1 := ih (k := k) (by omega)
      rw [arith_binom_succ_succ m k]
      omega

theorem binom_le_pow (m k : Nat) : binom m k ≤ 2 ^ m := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rw [arith_binom_zero]; exact Nat.le_refl _
    | succ k => rw [arith_binom_zero_succ]; exact Nat.zero_le _
  | succ m ih =>
    cases k with
    | zero =>
      have h1 := ih 0
      rw [arith_binom_zero] at h1
      rw [arith_binom_zero, Nat.pow_succ]
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [arith_binom_succ_succ m k, Nat.pow_succ]
      omega

theorem arith_binom_succ_le (m k : Nat) : binom m k ≤ binom (m + 1) k := by
  cases k with
  | zero =>
    have h1 := arith_binom_zero m
    have h2 := arith_binom_zero (m + 1)
    omega
  | succ k =>
    rw [arith_binom_succ_succ m k]
    omega

theorem arith_binom_mono_top (m j t : Nat) : binom m j ≤ binom (m + t) j := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans ih (arith_binom_succ_le (m + t) j)

theorem arith_binom_diag_mono (M j t : Nat) :
    binom (M + j) j ≤ binom (M + (j + t)) (j + t) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h : binom (M + (j + t)) (j + t) ≤
        binom (M + (j + t) + 1) (j + t + 1) := by
      rw [arith_binom_succ_succ (M + (j + t)) (j + t)]
      omega
    exact Nat.le_trans ih h

/-! ## Powers of two -/

theorem arith_le_two_pow (A : Nat) : A + 1 ≤ 2 ^ A := by
  induction A with
  | zero => exact Nat.le_refl _
  | succ A ih => rw [Nat.pow_succ]; omega

theorem arith_le_two_pow_pred (A : Nat) (h : 1 ≤ A) : A ≤ 2 ^ (A - 1) := by
  have h1 := arith_le_two_pow (A - 1)
  omega

theorem dD_succ (n i : Nat) (hi : 1 ≤ i) : dD n (i + 1) = 2 * dD n i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  show 2 ^ (j + 1 + 1 - 1) * n = 2 * (2 ^ (j + 1 - 1) * n)
  rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega,
    Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]

/-! ## The cutoffs `P(i,e)` -/

theorem arith_sP_eq (n A i e : Nat) (he : e ≤ A) :
    sP n A i e =
      (hH n A + 2 * n) * binom (8 * A - i + (A - e)) (A - e) - 2 * n := by
  unfold sP
  rw [show 8 * A - i + A - e = 8 * A - i + (A - e) by omega]

theorem sP_pascal (n A i e : Nat) (hi : i < 8 * A) (he : e < A) :
    sP n A i e = sP n A i (e + 1) + sP n A (i + 1) e + 2 * n := by
  obtain ⟨a, ha⟩ : ∃ a, 8 * A - i = a + 1 := ⟨8 * A - i - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, A - e = b + 1 := ⟨A - e - 1, by omega⟩
  have e1 : 8 * A - i + A - e = a + b + 1 + 1 := by omega
  have e2 : 8 * A - i + A - (e + 1) = a + b + 1 := by omega
  have e3 : 8 * A - (i + 1) + A - e = a + b + 1 := by omega
  have e4 : A - (e + 1) = b := by omega
  unfold sP
  rw [e1, e2, e3, e4, hb, arith_binom_succ_succ (a + b + 1) b, Nat.mul_add]
  have hX := binom_pos (m := a + b + 1) (k := b) (by omega)
  have hY := binom_pos (m := a + b + 1) (k := b + 1) (by omega)
  have h2 : (hH n A + 2 * n) * 1 ≤ (hH n A + 2 * n) * binom (a + b + 1) b :=
    Nat.mul_le_mul (Nat.le_refl _) hX
  have h3 : (hH n A + 2 * n) * 1 ≤
      (hH n A + 2 * n) * binom (a + b + 1) (b + 1) :=
    Nat.mul_le_mul (Nat.le_refl _) hY
  omega

theorem sP_top (n A i : Nat) : sP n A i A = hH n A := by
  have h := arith_sP_eq n A i A (Nat.le_refl A)
  rw [Nat.sub_self, arith_binom_zero, Nat.mul_one] at h
  omega

theorem sP_anti_e (n A i e1 e2 : Nat) (hi : i ≤ 8 * A) (h12 : e1 ≤ e2)
    (h2 : e2 ≤ A) : sP n A i e2 ≤ sP n A i e1 := by
  have _hi := hi
  rw [arith_sP_eq n A i e2 h2, arith_sP_eq n A i e1 (Nat.le_trans h12 h2)]
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul (Nat.le_refl _)
  have h := arith_binom_diag_mono (8 * A - i) (A - e2) (e2 - e1)
  rw [show A - e2 + (e2 - e1) = A - e1 by omega] at h
  exact h

theorem sP_anti_i (n A i1 i2 e : Nat) (h12 : i1 ≤ i2) (h2 : i2 ≤ 8 * A)
    (he : e ≤ A) : sP n A i2 e ≤ sP n A i1 e := by
  rw [arith_sP_eq n A i2 e he, arith_sP_eq n A i1 e he]
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul (Nat.le_refl _)
  have h := arith_binom_mono_top (8 * A - i2 + (A - e)) (A - e) (i2 - i1)
  rw [show 8 * A - i2 + (A - e) + (i2 - i1) = 8 * A - i1 + (A - e) by omega]
    at h
  exact h

theorem sP_le_one_one (n A i e : Nat) (hi : 1 ≤ i) (hiu : i ≤ 8 * A)
    (he : 1 ≤ e) (heA : e ≤ A) : sP n A i e ≤ sP n A 1 1 :=
  Nat.le_trans (sP_anti_e n A i 1 e hiu he heA)
    (sP_anti_i n A 1 i 1 hi hiu (Nat.le_trans he heA))

theorem hH_le_sP (n A i e : Nat) (hi : i ≤ 8 * A) (he : e ≤ A) :
    hH n A ≤ sP n A i e := by
  have h := sP_anti_e n A i e A hi he (Nat.le_refl A)
  rw [sP_top] at h
  exact h

/-! ## `H₀` and `D_i` -/

theorem four_n_le_hH (n A : Nat) (hA : 1 ≤ A) : 4 * n ≤ hH n A := by
  have h22 : 2 ^ 2 ≤ 2 ^ (8 * A - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hP : 4 ≤ 2 ^ (8 * A - 1) := h22
  have h1 : 4 * n ≤ 2 ^ (8 * A - 1) * n := Nat.mul_le_mul hP (Nat.le_refl n)
  have h2 : 1 * (2 ^ (8 * A - 1) * n) ≤ A * (2 ^ (8 * A - 1) * n) :=
    Nat.mul_le_mul hA (Nat.le_refl _)
  show 4 * n ≤ A * (2 ^ (8 * A - 1) * n)
  omega

theorem A_dD_le_hH (n A i : Nat) (hi1 : 1 ≤ i) (hi : i ≤ 8 * A) :
    A * dD n i ≤ hH n A := by
  have _hi1 := hi1
  show A * (2 ^ (i - 1) * n) ≤ A * (2 ^ (8 * A - 1) * n)
  exact Nat.mul_le_mul (Nat.le_refl A)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_refl n))

/-! ## `c₀` and the budget -/

theorem c0_le (n A : Nat) (hA : 8 ≤ A) : c0 n A ≤ n * 2 ^ (19 * A) := by
  have h21 : 2 ^ 1 ≤ 2 ^ (8 * A - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hP2 : 2 ≤ 2 ^ (8 * A - 1) := h21
  have hHn : hH n A + 2 * n ≤ (A + 1) * (2 ^ (8 * A - 1) * n) := by
    have h2n : 2 * n ≤ 2 ^ (8 * A - 1) * n := Nat.mul_le_mul hP2 (Nat.le_refl n)
    have hHe : hH n A = A * (2 ^ (8 * A - 1) * n) := rfl
    rw [hHe, Nat.add_mul, Nat.one_mul]
    omega
  have hb : binom (8 * A - 1 + A - 1) (A - 1) ≤
      2 ^ (8 * A - 1) * 2 ^ (A - 1) := by
    rw [← Nat.pow_add, show 8 * A - 1 + (A - 1) = 8 * A - 1 + A - 1 by omega]
    exact binom_le_pow _ _
  have hsP : sP n A 1 1 ≤
      (A + 1) * (2 ^ (8 * A - 1) * n) * (2 ^ (8 * A - 1) * 2 ^ (A - 1)) := by
    have hsP0 : sP n A 1 1 ≤
        (hH n A + 2 * n) * binom (8 * A - 1 + A - 1) (A - 1) := Nat.sub_le _ _
    exact Nat.le_trans hsP0 (Nat.mul_le_mul hHn hb)
  have hR : A * (A + 1) ≤ 2 ^ (A - 1) * 2 ^ A :=
    Nat.mul_le_mul (arith_le_two_pow_pred A (by omega)) (arith_le_two_pow A)
  have h16 : 2 * (8 * A) = 2 ^ 4 * A := by
    have h4 : (2 : Nat) ^ 4 = 16 := rfl
    rw [h4]
    omega
  unfold c0
  rw [h16]
  calc 2 ^ 4 * A * sP n A 1 1
      ≤ 2 ^ 4 * A * ((A + 1) * (2 ^ (8 * A - 1) * n) *
          (2 ^ (8 * A - 1) * 2 ^ (A - 1))) :=
        Nat.mul_le_mul (Nat.le_refl _) hsP
    _ = n * (2 ^ 4 * (2 ^ (8 * A - 1) * (2 ^ (8 * A - 1) *
          (2 ^ (A - 1) * (A * (A + 1)))))) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ n * (2 ^ 4 * (2 ^ (8 * A - 1) * (2 ^ (8 * A - 1) *
          (2 ^ (A - 1) * (2 ^ (A - 1) * 2 ^ A))))) :=
        Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _)
          (Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_refl _)
            (Nat.mul_le_mul (Nat.le_refl _) hR))))
    _ = n * 2 ^ (19 * A) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
          ← Nat.pow_add]
        exact congrArg (fun t => n * 2 ^ t) (by omega)

theorem budget (n A : Nat) (h : 4 * n ≤ sP n A 1 1) :
    4 * (8 * A) * (sP n A 1 1 + 2 * n) ≤ 3 * c0 n A := by
  unfold c0
  have h1 : 4 * (sP n A 1 1 + 2 * n) ≤ 3 * (2 * sP n A 1 1) := by omega
  calc 4 * (8 * A) * (sP n A 1 1 + 2 * n)
      = 8 * A * (4 * (sP n A 1 1 + 2 * n)) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ 8 * A * (3 * (2 * sP n A 1 1)) := Nat.mul_le_mul (Nat.le_refl _) h1
    _ = 3 * (2 * (8 * A) * sP n A 1 1) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

theorem two_n_le_pow (n A : Nat) (h2n : 2 * n ≤ 2 ^ (A ^ 2)) :
    2 * n ≤ 2 ^ (A * A) := by
  rw [show A ^ 2 = A * A by rw [Nat.pow_succ, Nat.pow_one]] at h2n
  exact h2n

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
