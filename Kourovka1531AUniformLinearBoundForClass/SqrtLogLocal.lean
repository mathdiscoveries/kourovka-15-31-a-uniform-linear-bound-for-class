/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Local per-block payment charging for the sqrt-log class bound

Self-contained per-block payment charging core under namespace
`Kourovka1531AUniformLinearBoundForClass.SqrtLog.LocalTransport`.
Core-only, no imports.
-/

@[expose] public section

/-!
Local payments for the sibling-path charging step of the transport bound.
Each bit names a side. A channel includes neither, one or both sides.
The test at a paid input sees its entire past and the input itself.
-/
namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog.LocalTransport

structure Block where
  a : Bool
  b : Bool
  c : Bool
  includes : Bool → Bool

/-- Witness step two when the first sides agree, otherwise step three.
If the channel shrinks, bill its last shrink before the witness. -/
def bill (v : Block) : List Bool :=
  if v.a = v.b then
    if v.includes v.b then [true,false,false] else [false,true,false]
  else if v.includes v.c then
    if v.includes v.b then [false,true,false] else [true,false,false]
  else [false,false,true]

/-- A forward payment needs no shrink at the witness. A backward
payment has a shrink at both ends and none strictly in between. -/
theorem local_rule (v : Block) :
    let x := v.includes v.a
    let y := v.includes v.b
    let z := v.includes v.c
    if v.a = v.b then
      (y = false ∧ bill v = [false,true,false]) ∨
      (y = true ∧ x = true ∧ bill v = [true,false,false])
    else
      (z = false ∧ bill v = [false,false,true]) ∨
      (z = true ∧ y = true ∧ bill v = [false,true,false]) ∨
      (z = true ∧ y = false ∧ x = true ∧ bill v = [true,false,false]) := by
  rcases v with ⟨a,b,c,f⟩
  cases a <;> cases b <;> cases c <;> cases h : f true <;>
    cases k : f false <;> simp [bill,h,k]

/-- In the application L and R test dense left and right endpoints.
The latter allows a bounded extension from the witness. -/
def evidence (L R : Nat → Prop) (ratio x p t : Nat) : Prop :=
  L (1 + x + p) ∧ ∀ u ≤ ratio * (t+1), R (1 + x + p + t + u)

def test (L R : Nat → Prop) (back : Bool) (x p : Nat) : Prop :=
  if back then p ≤ x ∧ R (1+x-p) else L (1+x+p)

theorem earlier {L R : Nat → Prop} {ratio x p t y q u z : Nat}
    (old : x = y + (p+t)) (now : y = z + (q+u))
    (hit : evidence L R ratio z q u) (small : t ≤ ratio * (u+1)) :
    test L R true x p := by
  have h := hit.2 t small
  have eq : 1+x-p = 1+z+q+u+t := by omega
  exact ⟨by omega, eq.symm ▸ h⟩

/-- In both directions the test sees just the offset before the
billed input and the input itself. No comparison spans two blocks. -/
theorem local_endpoint (v : Block) (L R : Nat → Prop) (ratio : Nat)
    (x y z w p q r t u k : Nat)
    (one : x = y + (if v.includes v.a then p+t else 0))
    (two : y = z + (if v.includes v.b then q+u else 0))
    (three : z = w + (if v.includes v.c then r+k else 0))
    (witness : if v.a = v.b then
      evidence L R ratio z q u ∧ t ≤ ratio * (u+1)
    else evidence L R ratio w r k ∧ t ≤ ratio * (k+1) ∧ u ≤ ratio * (k+1)) :
    let back := v.includes (if v.a = v.b then v.b else v.c)
    (bill v = [true,false,false] ∧ test L R back x p) ∨
    (bill v = [false,true,false] ∧ test L R back y q) ∨
    (bill v = [false,false,true] ∧ test L R back z r) := by
  have rule := local_rule v
  by_cases ab : v.a = v.b
  · rw [ite_eq_left ab] at witness
    simp only [ab,ite_true] at rule ⊢
    rcases rule with ⟨h,e⟩ | ⟨h,_,e⟩
    · simp only [h,Bool.false_eq_true,ite_false,Nat.add_zero] at two
      exact .inr (.inl ⟨e,by rw [h,two]; exact witness.1.1⟩)
    · simp only [ab,h,ite_true] at one two ⊢
      exact .inl ⟨e,earlier one two witness.1 witness.2⟩
  · rw [ite_eq_right ab] at witness
    simp only [ab,ite_false] at rule ⊢
    rcases rule with ⟨h,e⟩ | ⟨h,j,e⟩ | ⟨h,j,i,e⟩
    · simp only [h,Bool.false_eq_true,ite_false,Nat.add_zero] at three
      exact .inr (.inr ⟨e,by rw [h,three]; exact witness.1.1⟩)
    · simp only [h,j,ite_true] at two three ⊢
      exact .inr (.inl ⟨e,earlier two three witness.1 witness.2.2⟩)
    · simp only [h,i,ite_true] at one three ⊢
      simp only [j,Bool.false_eq_true,ite_false,Nat.add_zero] at two
      rw [two] at one
      exact .inl ⟨e,earlier one three witness.1 witness.2.1⟩

/-- Distinct paid inputs inject into the list of admissible endpoints.
For right endpoints the guard p ≤ x prevents truncated subtraction. -/
theorem endpoint_cap (left right ps : List Nat) (back : Bool) (x K : Nat)
    (hl : left.length ≤ K) (hr : right.length ≤ K) (distinct : ps.Nodup)
    (ok : ∀ p ∈ ps, test (· ∈ left) (· ∈ right) back x p) : ps.length ≤ K := by
  let e := fun p => if back then 1+x-p else 1+x+p
  let target := if back then right else left
  have nodup : (ps.map e).Nodup := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
      apply List.nodup_cons.mpr
      refine ⟨?_, ih rest (fun q h => ok q (by simp [h]))⟩
      intro h
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
      have hp := ok p (by simp)
      have hq' := ok q (by simp [hq])
      have same : p = q := by
        cases back <;> simp [test,e] at eq hp hq' <;> omega
      exact fresh (same.symm ▸ hq)
  have subset : ps.map e ⊆ target := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    have h := ok p hp
    cases back <;> simp [target,test,e] at h ⊢
    · exact h
    · exact h.2
  have size : target.length ≤ K := by cases back <;> assumption
  simpa using Nat.le_trans (nodup.length_le_of_subset subset) size

def flags (bs : List Block) := bs.flatMap bill

theorem bill_size (bs : List Block) :
    (flags bs).length = 3 * bs.length ∧ (flags bs).count true = bs.length := by
  induction bs with
  | nil => simp [flags]
  | cons v bs ih =>
    have one : (bill v).length = 3 ∧ (bill v).count true = 1 := by
      unfold bill
      split <;> repeat' first | split | decide
    change ((bill v ++ flags bs).length = _ ∧ (bill v ++ flags bs).count true = _)
    rw [List.length_append, List.count_append, one.1, one.2, ih.1, ih.2,
      List.length_cons, Nat.mul_succ]
    omega

variable {S Y : Type}

/-- Scale before summing so that no truncation or division occurs. -/
theorem sum_cap (xs : List S) (f : S → List Y) (m q : Nat)
    (cap : ∀ x ∈ xs, (f x).length * m ≤ q) :
    (xs.flatMap f).length * m ≤ xs.length * q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, Nat.add_mul, List.length_cons,
      Nat.succ_mul, Nat.add_comm (_ * q)]
    exact Nat.add_le_add (cap x (by simp)) (ih fun y hy => cap y (by simp [hy]))

variable (children : S → List S) (eligible : S → Bool)

/-- Each child represents a separate input. Its state can retain the
full prefix. Unbilled steps after the blocks run without a filter. -/
def walk : List Nat → List Bool → S → List S
  | [], _, s => [s]
  | d :: ds, pay, s =>
    let xs := (children s).take d
    let ys := if pay.headD false then xs.filter eligible else xs
    ys.flatMap (walk ds pay.tail)

/-- If a filter costs a factor m at each parent, it costs m^k
over k preselected levels, even with arbitrary adaptive children. -/
theorem walk_cap (m K : Nat)
    (rare : ∀ s, ((children s).filter eligible).length ≤ K)
    (ds : List Nat) (wide : ∀ d ∈ ds, K * m ≤ d)
    (pay : List Bool) (fits : pay.length ≤ ds.length) (s : S) :
    (walk children eligible ds pay s).length * m ^ pay.count true ≤ ds.prod := by
  induction ds generalizing pay s with
  | nil =>
    have : pay = [] := List.eq_nil_of_length_eq_zero (by simpa using fits)
    simp [this,walk]
  | cons d ds ih =>
    let xs := (children s).take d
    let ys := if pay.headD false then xs.filter eligible else xs
    have here : ys.length * m ^ (if pay.headD false then 1 else 0) ≤ d := by
      by_cases h : pay.headD false = true
      · have sub := (List.take_sublist d (children s)).filter eligible
        simp only [ys,h,ite_true,Nat.pow_one]
        exact Nat.le_trans (Nat.mul_le_mul_right m
          (Nat.le_trans sub.length_le (rare s))) (wide d (by simp))
      · simp only [ys, h, Bool.false_eq_true, ite_false, Nat.pow_zero, Nat.mul_one]
        exact List.length_take_le d (children s)
    have count : pay.count true = pay.tail.count true +
        (if pay.headD false then 1 else 0) := by
      cases pay with
      | nil => rfl
      | cons b bs => cases b <;> simp
    have tail := sum_cap ys (walk children eligible ds pay.tail)
      (m ^ pay.tail.count true) ds.prod fun t _ =>
        ih (fun e he => wide e (by simp [he])) pay.tail
          (by simp only [List.length_tail]; simp only [List.length_cons] at fits; omega) t
    rw [walk, count, Nat.pow_add, ← Nat.mul_assoc, List.prod_cons]
    apply Nat.le_trans (Nat.mul_le_mul_right _ tail)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ here

def alphabet : List Block :=
  [false,true].flatMap fun a =>
  [false,true].flatMap fun b =>
  [false,true].flatMap fun c =>
  [false,true].flatMap fun x =>
  [false,true].map fun y => ⟨a,b,c,fun t => if t then y else x⟩

theorem full (v : Block) : v ∈ alphabet := by
  rcases v with ⟨a,b,c,f⟩
  have bit (t : Bool) : t ∈ [false,true] := by cases t <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨a,bit a,List.mem_flatMap.mpr ⟨b,bit b,List.mem_flatMap.mpr
    ⟨c,bit c,List.mem_flatMap.mpr ⟨f false,bit _,List.mem_map.mpr
      ⟨f true,bit _,?_⟩⟩⟩⟩⟩
  congr
  funext t
  cases t <;> rfl

def codes : Nat → List (List Block)
  | 0 => [[]]
  | r+1 => alphabet.flatMap fun v => (codes r).map (v :: ·)

theorem all_codes (r : Nat) (bs : List Block) : bs ∈ codes r ↔ bs.length = r := by
  induction r generalizing bs with
  | zero => simp [codes]
  | succ r ih =>
    cases bs with
    | nil => simp [codes]
    | cons v bs => simp [codes, List.mem_flatMap, full, ih]

theorem code_cap (r : Nat) : (codes r).length ≤ 32^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h := sum_cap alphabet (fun v => (codes r).map (v :: ·)) 1 (32^r)
      (fun v _ => by simpa using ih)
    rw [Nat.mul_one, show alphabet.length = 32 by decide, Nat.mul_comm 32,
      ← Nat.pow_succ] at h
    exact h

theorem width (A n : Nat) (a : 8 ≤ A) :
    4*(1+2^A)*n * 2^(5*A-3) ≤ n * 2^(6*A) := by
  have h : 1 + 2^A ≤ 2 * 2^A := by
    have : 0 < 2^A := Nat.pow_pos (by decide)
    omega
  rw [Nat.mul_comm _ n,Nat.mul_assoc n]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h))
  rw [← Nat.mul_assoc 4, show 4 * 2 = 2^3 by decide, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem budget (A n r : Nat) (a : 8 ≤ A) (enough : A ≤ 2*r)
    (hn : n ≤ 2^(A*A)) :
    n * 32^r * 2^(4*A) ≤ (2^(5*A-3))^r := by
  have h := Nat.mul_le_mul_right (A+4) enough
  rw [Nat.mul_add A, Nat.mul_comm A 4, Nat.mul_assoc 2,
    Nat.mul_left_comm 2 r] at h
  have k := Nat.mul_le_mul_left r (show 2*(A+4)+5 ≤ 5*A-3 by omega)
  rw [Nat.mul_add r, Nat.mul_comm r 5, Nat.mul_comm r (5*A-3)] at k
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn))
  rw [show 32 = 2^5 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add,
    ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {I : Type}

/-- Distinct successful histories are covered by filtered walks.
Projection can forget the plan and all auxiliary data. The cover
may choose different witnesses retrospectively for different histories. -/
theorem path_bound (A n : Nat) (a : 8 ≤ A) (hn : n ≤ 2^(A*A))
    (ds : List Nat) (levels : ds.length = 2*A)
    (wide : ∀ d ∈ ds, n * 2^(6*A) ≤ d)
    (rare : ∀ s, ((children s).filter eligible).length ≤ 4*(1+2^A)*n)
    (starts : List I) (hs : starts.length ≤ n)
    (init : I → List Block → S) (observe : S → Y)
    (good : List Y) (distinct : good.Nodup)
    (cover : ∀ y ∈ good, ∃ i ∈ starts, ∃ bs : List Block,
      bs.length = 2*A/3 ∧ y ∈
        (walk children eligible ds (flags bs) (init i bs)).map observe) :
    good.length * 2^(4*A) ≤ ds.prod := by
  let r := 2*A/3
  let m := 2^(5*A-3)
  let run (i : I) (bs : List Block) :=
    (walk children eligible ds (flags bs) (init i bs)).map observe
  let unionAt (i : I) := (codes r).flatMap (run i)
  have counted : good.length ≤ (starts.flatMap unionAt).length := by
    apply distinct.length_le_of_subset
    intro y hy
    obtain ⟨i,hi,bs,len,hit⟩ := cover y hy
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr
      ⟨bs,(all_codes r bs).mpr len,hit⟩⟩
  have per (i : I) : (unionAt i).length * m^r ≤ 32^r * ds.prod := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right ds.prod (code_cap r))
    apply sum_cap (codes r) (run i)
    intro bs hb
    have len := (all_codes r bs).mp hb
    have size := bill_size bs
    have fit : (flags bs).length ≤ ds.length := by unfold r at len; omega
    have cap := walk_cap children eligible m _ rare ds
      (fun d hd => Nat.le_trans (width A n a) (wide d hd)) (flags bs) fit (init i bs)
    rw [size.2,len] at cap
    simpa only [run,List.length_map] using cap
  have all := sum_cap starts unionAt (m^r) (32^r * ds.prod) (fun i _ => per i)
  have calc₁ := Nat.le_trans (Nat.mul_le_mul_right (m^r) counted)
    (Nat.le_trans all (Nat.mul_le_mul_right _ hs))
  have enough : A ≤ 2*r := by unfold r; omega
  have calc₂ : n * 32^r * 2^(4*A) ≤ m^r := budget A n r a enough hn
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^r from
    Nat.pow_pos (Nat.pow_pos (by decide)))
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ calc₁)
  rw [← Nat.mul_assoc n, Nat.mul_comm _ ds.prod, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ calc₂

/- Equality example. Append one bit per step. A billed step accepts
only a copy of the previous bit, which depends on the prefix.
The two bills select steps one and five and leave step seven free. -/
example :
    let bs : List Block :=
      [⟨true,false,true,id⟩,⟨true,true,false,fun _ => false⟩]
    let next := fun s : Nat => [2*s,2*s+1]
    let same := fun s : Nat => s%4 == 0 || s%4 == 3
    flags bs = [true,false,false,false,true,false] ∧
      (walk next same [2,2,2,2,2,2,2] (flags bs) 1).length * 2^2 = 2^7 := by
  decide


end Kourovka1531AUniformLinearBoundForClass.SqrtLog.LocalTransport
