/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Abstract bracket-transport lemma for the sqrt-log class bound

Self-contained combinatorial bracket-transport core under namespace
`Kourovka1531AUniformLinearBoundForClass.SqrtLog.Transport`.
Core-only, no imports.
-/

@[expose] public section

/-!
A compatible marked occurrence in a long chain. W consists of words.
pair i x y means that the functional of slot i is nonzero on [x,y].
Only root Jacobi and moving a stabilizer across the pairing are needed.
The indexing starts at the first slot of the run.
-/
namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog.Transport

variable {W : Type} (br : W → W → W) (wt : W → Nat)
  (pair : Nat → W → W → Prop) (P : Nat → W) (sel : W → Prop)

def right : List W → W → W
  | [], y => y
  | b :: bs, y => br b (right bs y)

def left (x : W) : List W → W
  | [] => x
  | b :: bs => left (br x b) bs

def view (i : Nat) (b : W) (z : Nat) : Prop :=
  ∃ x y, wt y = z ∧ pair i x (br b y)

def route : Nat → W → Nat → Prop
  | 0, b, z => view br wt pair 0 b z
  | i+1, b, z => view br wt pair (i+1) b z ∧
      (route i b z ∨ route i b (z + wt (P i)))

/-- Track the position by a factorization, even for repeated letters. -/
def cut (xs : List W) (y b : W) (z : Nat) : Prop :=
  ∃ us vs, xs = us ++ b :: vs ∧ wt (right br vs y) = z

theorem right_append (us vs : List W) (y : W) :
    right br (us ++ vs) y = right br us (right br vs y) := by
  induction us with
  | nil => rfl
  | cons b us ih => rw [List.cons_append, right, right, ih]

variable (weight : ∀ x y, wt (br x y) = wt x + wt y)
  (move : ∀ i b, sel b → ∀ x y, pair i x (br b y) ↔ pair i (br x b) y)
  (split : ∀ i x y, pair (i+1) x y →
    pair i (br (P i) x) y ∨ pair i x (br (P i) y))

include weight in
theorem offset (us : List W) (x y : W) (d : Nat) (e : wt x = wt y + d) :
    wt (right br us x) = wt (right br us y) + d := by
  induction us with
  | nil => exact e
  | cons b us ih => rw [right, right, weight, weight, ih, Nat.add_assoc]

include move in
theorem shift (i : Nat) (x y : W) (xs : List W) (ok : ∀ b ∈ xs, sel b) :
    pair i x (right br xs y) ↔ pair i (left br x xs) y := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [right, left, move i b (ok b (by simp))]
    exact ih _ (fun c hc => ok c (List.mem_cons_of_mem b hc))

include move in
theorem expose (i : Nat) (x y : W) (xs : List W)
    (ok : ∀ b ∈ xs, sel b) (live : pair i x (right br xs y))
    (b : W) (z : Nat) (atb : cut br wt xs y b z) :
    sel b ∧ view br wt pair i b z := by
  obtain ⟨us, vs, rfl, rfl⟩ := atb
  rw [right_append] at live
  have good := fun c hc => ok c (List.mem_append_left (b :: vs) hc)
  exact ⟨ok b (by simp), left br x us, right br vs y, rfl,
    (shift br pair sel move i x _ us good).mp live⟩

include weight move split in
/-- Each of the two possible parent terms preserves one half. The same
occurrence remains visible in every slot, and only the prescribed
prefix weight may be added to its inner sibling at each transition. -/
theorem compatible (i : Nat) (x y : W) (xs : List W)
    (ok : ∀ b ∈ xs, sel b) (live : pair i x (right br xs y))
    (long : 2^i ≤ xs.length) :
    ∃ b z, sel b ∧ cut br wt xs y b z ∧ route br wt pair P i b z := by
  induction i generalizing x y xs with
  | zero =>
    cases xs with
    | nil => simp at long
    | cons b bs =>
      have h : cut br wt (b :: bs) y b (wt (right br bs y)) :=
        ⟨[], bs, rfl, rfl⟩
      exact ⟨b, _, ok b (by simp), h, by
        rw [route]
        exact (expose br wt pair sel move 0 x y _ ok live _ _ h).2⟩
  | succ i ih =>
    have divide : ∃ us vs, xs = us ++ vs ∧ 2^i ≤ us.length ∧
        2^i ≤ vs.length := by
      refine ⟨xs.take (2^i), xs.drop (2^i), (List.take_append_drop _ _).symm, ?_⟩
      rw [Nat.pow_succ] at long
      rw [List.length_take, List.length_drop]
      omega
    obtain ⟨us, vs, rfl, hu, hv⟩ := divide
    have oku := fun c hc => ok c (List.mem_append_left vs hc)
    have okv := fun c hc => ok c (List.mem_append_right us hc)
    have middle := live
    rw [right_append, shift br pair sel move _ _ _ us oku] at middle
    rcases split i _ _ middle with hit | hit
    · obtain ⟨b,z,hb,⟨as',bs,e,h⟩,rt⟩ := ih _ y vs okv hit hv
      have a : cut br wt (us ++ vs) y b z :=
        ⟨us ++ as', bs, by rw [e, List.append_assoc], h⟩
      exact ⟨b,z,hb,a,by
        rw [route]
        exact ⟨(expose br wt pair sel move _ _ _ _ ok live _ _ a).2, .inl rt⟩⟩
    · have back := (shift br pair sel move i x _ us oku).mpr hit
      obtain ⟨b,z,hb,⟨as',bs,e,h⟩,rt⟩ := ih _ _ us oku back hu
      let v := wt (right br (bs ++ vs) y)
      have a : cut br wt (us ++ vs) y b v :=
        ⟨as', bs ++ vs, by rw [e, List.append_assoc, List.cons_append], rfl⟩
      have hz : z = v + wt (P i) := by
        dsimp [v]
        rw [← h, right_append]
        apply offset br wt weight
        rw [weight, Nat.add_comm]
      rw [hz] at rt
      exact ⟨b,v,hb,a,by
        rw [route]
        exact ⟨(expose br wt pair sel move _ _ _ _ ok live _ _ a).2, .inr rt⟩⟩

end Kourovka1531AUniformLinearBoundForClass.SqrtLog.Transport

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog.Transport

/-- F and G count candidate endpoints and active degrees strictly below
their argument. Each interval [i,j) certifies its left endpoint.
Reverse the order for the right endpoint version. -/
theorem endpoints (F G : Nat → Nat) (Q N : Nat)
    (mono : ∀ i j, i ≤ j → G i ≤ G j)
    (step : ∀ i, F (i+1) ≤ F i + 1)
    (dense : ∀ i < N, F i < F (i+1) →
      ∃ j, i < j ∧ j ≤ N ∧ Q * G i + (j - i) ≤ Q * G j) :
    F N + Q * G 0 ≤ F 0 + Q * G N := by
  have inc : ∀ d i, F (i+d) ≤ F i + d := by
    intro d
    induction d with
    | zero => intro i; simp
    | succ d ih =>
      intro i
      rw [← Nat.add_assoc]
      have lim := step (i+d)
      have := ih i
      omega
  suffices aux : ∀ d i, i+d=N → F N + Q * G i ≤ F i + Q * G N from
    aux N 0 (Nat.zero_add _)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i len
    by_cases stop : i = N
    · rw [stop]; exact Nat.le_refl _
    have lt : i < N := by omega
    by_cases more : F i < F (i+1)
    · obtain ⟨j,hj,hn,pay⟩ := dense i lt more
      have later := ih (N-j) (by omega) j (by omega)
      have bound := inc (j-i) i
      rw [Nat.add_sub_of_le (Nat.le_of_lt hj)] at bound
      omega
    · have later := ih (N-(i+1)) (by omega) (i+1) (by omega)
      have := Nat.mul_le_mul_left Q (mono i (i+1) (by omega))
      omega

/-- The endpoint can be extended by any earlier slack. -/
theorem extend (hits N t R q : Nat) (good : N ≤ q * hits) (slack : t ≤ R*N) :
    N + t ≤ (1+R)*q*hits := by
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  have := Nat.mul_le_mul_left R good
  omega

/-- Read the mask in time order. The three flags record whether the
last index shrinking the left, right or total offset was charged.
The first shrink of each offset has an allowance of one. A forward
charge sets now to one, a backward charge needs the corresponding flag. -/
inductive Charges : Nat → Nat → Nat → Nat → Nat → Prop
  | done (l r t : Nat) : Charges l r t 0 0
  | first {l r t now k m : Nat} (ok : 1 ≤ now+l+t)
      (tail : Charges now r now k m) : Charges l r t (k+1) (m+now)
  | second {l r t now k m : Nat} (ok : 1 ≤ now+r+t)
      (tail : Charges l now now k m) : Charges l r t (k+1) (m+now)

theorem charge_count {l r t k m : Nat} (h : Charges l r t k m) :
    k ≤ 3*m+l+r+t := by
  induction h with
  | done => omega
  | first _ _ ih => omega
  | second _ _ ih => omega

theorem many_inputs {A m : Nat} (a : 8 ≤ A)
    (h : Charges 1 1 1 (2*A) m) : A ≤ 2*m := by
  have := charge_count h
  omega

/-- Clear denominators in the per-mark union bound. -/
theorem prescription_bound (A m n : Nat) (a : 8 ≤ A)
    (h : Charges 1 1 1 (2*A) m) (hn : n ≤ 2^(A*A)) :
    n * 8^(2*A) * 2^(4*A) ≤ (2^(5*A-3))^m := by
  have c := many_inputs a h
  have c1 := Nat.mul_le_mul_right (5*A-3) c
  have c2 := Nat.mul_le_mul_right A (show 2*A+20 ≤ 5*A-3 by omega)
  rw [Nat.mul_comm A (5*A-3), Nat.mul_assoc,
      Nat.mul_comm m (5*A-3)] at c1
  rw [Nat.add_mul, Nat.mul_assoc] at c2
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn))
  rw [show 8 = 2^3 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add,
      ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_factor (A : Nat) (a : 8 ≤ A) :
    16*A*(A+2) ≤ 2^(2*A) := by
  induction A with
  | zero => omega
  | succ A ih =>
    by_cases low : A < 8
    · have e : A = 7 := by omega
      subst A
      decide
    specialize ih (by omega)
    rw [Nat.mul_succ 2, Nat.pow_add]
    have h := Nat.mul_le_mul (show 16*(A+1) ≤ 16*A*2 by omega)
      (show A+1+2 ≤ (A+2)*2 by omega)
    rw [Nat.mul_mul_mul_comm (16*A) 2 (A+2) 2] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right 4 ih)

/-- If each of the two exceptional sets has size at most c₀/R²
and R exceeds 16, the unit-weight product bound forces length R.
Use R = 2^(2A). -/
theorem force_length (R k s D c : Nat) (large : 16 < R) (pos : 0 < c)
    (slot : c ≤ 4*k) (few : s * R * R ≤ 2*c)
    (product : k ≤ (2*s-3)*D + 2*s-2) : R ≤ D := by
  apply Classical.byContradiction
  intro short
  have cap := Nat.mul_le_mul (show 2*s-3 ≤ 2*s by omega)
    (show D ≤ D by omega)
  have bound := Nat.mul_le_mul_left (2*s) (show D+1 ≤ R by omega)
  rw [Nat.mul_succ] at bound
  have h : c ≤ 8*(s*R) := by
    rw [Nat.mul_assoc 2 s D] at cap
    rw [Nat.mul_assoc 2 s D, Nat.mul_assoc 2 s R] at bound
    omega
  have p := Nat.mul_le_mul_right R h
  rw [Nat.mul_assoc] at p
  have q := Nat.mul_le_mul_left c (show 17 ≤ R by omega)
  omega


end Kourovka1531AUniformLinearBoundForClass.SqrtLog.Transport

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog.Transport

/-- ACTIONS reserves one terminal occurrence and the remaining nonzero
product needs a second one to act first. The Nat inequality used by
force_length also rules out zero and one, even with truncated subtraction. -/
theorem two_unselected (k s D : Nat) (pos : 0 < k)
    (product : k ≤ (2*s-3)*D + 2*s-2) : 2 ≤ s := by
  by_cases h : 2 ≤ s
  · exact h
  rw [show 2*s-3 = 0 by omega, Nat.zero_mul] at product
  omega

end Kourovka1531AUniformLinearBoundForClass.SqrtLog.Transport
