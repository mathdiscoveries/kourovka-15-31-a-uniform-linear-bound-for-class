/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
The backwards reuse counting inequalities on root-partitioned histories.
Histories and stacks are newest first. The arbitrary selected list below
is the union of indices under a chosen subset of roots. No assumption
on the order in which the root partition was obtained is needed.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.Reuse

structure Step where
  idx : Nat
  bin : Nat
  shift : Nat → Nat
  slack : Nat

/-- The variable is chosen before popping, even on the last step. -/
inductive Trace : List Step → List Step → Prop where
  | empty : Trace [] []
  | push {history popped kept : List Step}
      (old : Trace history (popped ++ kept)) (e : Step)
      (free : ∀ z ∈ popped ++ kept, z.idx ≠ e.idx)
      (discard : ∀ z ∈ popped, z.bin < e.bin)
      (retain : ∀ z ∈ kept, e.bin ≤ z.bin) :
      Trace (e :: history) (e :: kept)

theorem distinct {history stack} (t : Trace history stack) :
    (stack.map Step.idx).Nodup := by
  induction t with
  | empty => simp
  | @push history popped kept old e free discard retain ih =>
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨z, hz, he⟩ := List.mem_map.mp h
      exact free z (List.mem_append.mpr (.inr hz)) he
    · rw [List.map_append] at ih
      exact ih.sublist (List.sublist_append_right _ _)

/-- Includes discarded positions in the history after every survivor. -/
theorem isolation {history stack} (t : Trace history stack)
    (above : List Step) (p : Step) (below : List Step)
    (hs : stack = above ++ p :: below) :
    ∃ later past, history = later ++ p :: past ∧
      ∀ e ∈ later, e.bin ≤ p.bin ∧ e.idx ∉ (p :: below).map Step.idx := by
  induction t generalizing above with
  | empty =>
    cases above <;> simp at hs
  | @push history popped kept old e free discard retain ih =>
    cases above with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hs
      exact ⟨[], history, by simp [hs.1], by simp⟩
    | cons z rest =>
      simp only [List.cons_append, List.cons.injEq] at hs
      have hp : p ∈ kept := by simp [hs.2]
      have hprev : popped ++ kept = (popped ++ rest) ++ p :: below := by
        rw [hs.2, List.append_assoc]
      obtain ⟨later, past, hm, h⟩ := ih (popped ++ rest) hprev
      refine ⟨e :: later, past, by rw [hm, List.cons_append], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨retain p hp, ?_⟩
        intro bad
        obtain ⟨u, hu, he⟩ := List.mem_map.mp bad
        exact free u (by rw [hprev]; exact List.mem_append.mpr (.inr hu)) he
      · exact h a ha

/-- At a full stop the previously decoded coordinates cover all later steps. -/
theorem later_indices {history stack} (t : Trace history stack)
    (full : ∀ e ∈ history, e.idx ∈ stack.map Step.idx)
    (above : List Step) (p : Step) (below : List Step)
    (hs : stack = above ++ p :: below) :
    ∃ later past, history = later ++ p :: past ∧
      ∀ e ∈ later, e.bin ≤ p.bin ∧ e.idx ∈ above.map Step.idx := by
  obtain ⟨later, past, he, h⟩ := isolation t above p below hs
  refine ⟨later, past, he, ?_⟩
  intro e hm
  have hmem := full e (by rw [he]; exact List.mem_append.mpr (.inl hm))
  rw [hs, List.map_append, List.mem_append] at hmem
  exact ⟨(h e hm).1, hmem.resolve_right (h e hm).2⟩

def dot (coords : List Nat) (d x : Nat → Nat) : Nat :=
  (coords.map (fun i => d i * x i)).sum

theorem dot_add (coords : List Nat) (d e x : Nat → Nat) :
    dot coords (fun i => d i + e i) x = dot coords d x + dot coords e x := by
  induction coords with
  | nil => rfl
  | cons i coords ih =>
    simp only [dot, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    omega

def unitAt (j i : Nat) : Nat := if i = j then 1 else 0

theorem dot_unit (coords : List Nat) (j : Nat) (x : Nat → Nat)
    (hd : coords.Nodup) (hj : j ∈ coords) :
    dot coords (unitAt j) x = x j := by
  induction coords with
  | nil => simp at hj
  | cons i coords ih =>
    rw [List.nodup_cons] at hd
    rcases List.mem_cons.mp hj with he | h
    · subst i
      have zero : ∀ l : List Nat, j ∉ l → dot l (unitAt j) x = 0 := by
        intro l
        induction l with
        | nil => simp [dot]
        | cons a l hrec =>
          intro h
          have ha : a ≠ j := fun eq => h (by simp [eq])
          have hl : j ∉ l := fun hm => h (List.mem_cons.mpr (.inr hm))
          change unitAt j a * x a + dot l (unitAt j) x = 0
          rw [hrec hl]
          simp [unitAt, ha]
      change unitAt j j * x j + dot coords (unitAt j) x = x j
      rw [zero coords hd.1]
      simp [unitAt]
    · have hij : i ≠ j := fun eq => hd.1 (eq.symm ▸ h)
      change unitAt j i * x i + dot coords (unitAt j) x = x j
      rw [ih hd.2 h]
      simp [unitAt, hij]

def weight (coords : List Nat) (x y : Nat → Nat) (a : Step) : Nat :=
  x a.idx + dot coords a.shift y + a.slack

/-- One choice of coefficients works for all placements and all X,Y. -/
theorem encode (ids coords : List Nat) (selected : List Step) (L H : Nat)
    (hd : ids.Nodup)
    (hv : ∀ a ∈ selected, a.idx ∈ ids ∧
      (∀ i, a.shift i ≤ L) ∧ a.slack < H) :
    ∃ (d e : Nat → Nat) (s : Nat),
      (∀ i, d i ≤ selected.length) ∧
      (∀ i, e i ≤ selected.length * L) ∧ s ≤ selected.length * H ∧
      ∀ x y : Nat → Nat, (selected.map (weight coords x y)).sum =
        dot ids d x + dot coords e y + s := by
  induction selected with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, 0, by simp, by simp, by simp, ?_⟩
    intro x y
    have zero : ∀ l : List Nat, ∀ z, dot l (fun _ => 0) z = 0 := by
      intro l z
      induction l with
      | nil => rfl
      | cons i l ih =>
          simp only [dot, List.map_cons, List.sum_cons, Nat.zero_mul, Nat.zero_add] at ih ⊢
          exact ih
    rw [zero, zero]
    rfl
  | cons a tail ih =>
    obtain ⟨idmem, shift, slack⟩ := hv a (by simp)
    obtain ⟨d, e, s, h₁, h₂, h₃, heq⟩ :=
      ih (fun b hb => hv b (List.mem_cons.mpr (.inr hb)))
    refine ⟨fun i => unitAt a.idx i + d i, fun i => a.shift i + e i,
      a.slack + s, ?_, ?_, ?_, ?_⟩
    · intro i
      have := h₁ i
      rw [List.length_cons]
      simp only [unitAt]
      split <;> omega
    · intro i
      rw [List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (tail.length * L)]
      exact Nat.add_le_add (shift i) (h₂ i)
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · intro x y
      rw [List.map_cons, List.sum_cons, heq, dot_add, dot_add,
        dot_unit ids a.idx x hd idmem]
      unfold weight
      omega

theorem reconstruct (ids coords : List Nat) (selected : List Step)
    (p : Step) (K L H : Nat) (hd : ids.Nodup) (hlen : selected.length ≤ K)
    (hp : ∀ i, p.shift i ≤ L)
    (hv : ∀ a ∈ selected, a.idx ∈ ids ∧
      (∀ i, a.shift i ≤ L) ∧ a.slack < H) :
    ∃ (d e : Nat → Nat), (∀ i, d i ≤ K) ∧ (∀ i, e i ≤ (K+1)*L) ∧
      ∀ r < H, ∃ u < (K+1)*H, ∀ (x y : Nat → Nat) (bit : Nat),
        1 + x p.idx + dot coords p.shift y + r +
          (selected.map (weight coords x y)).sum + bit =
        1 + x p.idx + dot ids d x + dot coords e y + bit + u := by
  obtain ⟨d, e, s, h₁, h₂, h₃, heq⟩ := encode ids coords selected L H hd hv
  refine ⟨d, fun i => p.shift i + e i, fun i => Nat.le_trans (h₁ i) hlen, ?_, ?_⟩
  · intro i
    rw [Nat.succ_mul, Nat.add_comm (K*L)]
    exact Nat.add_le_add (hp i) (Nat.le_trans (h₂ i) (Nat.mul_le_mul_right L hlen))
  · intro r hr
    refine ⟨r+s, ?_, ?_⟩
    · have := Nat.le_trans h₃ (Nat.mul_le_mul_right H hlen)
      rw [Nat.succ_mul]
      omega
    · intro x y bit
      rw [heq, dot_add]
      omega

/-- The subset and its partition may vary from one completion to the next. -/
theorem backwards {history stack} (t : Trace history stack)
    (full : ∀ a ∈ history, a.idx ∈ stack.map Step.idx)
    (above : List Step) (p : Step) (below : List Step)
    (hs : stack = above ++ p :: below)
    (coords : List Nat) (K L R : Nat) (hr : 1 ≤ R)
    (input : ∀ a ∈ history, (∀ i, a.shift i ≤ L) ∧ a.slack < R ^ a.bin) :
    ∃ later past, history = later ++ p :: past ∧
      ∀ selected : List Step, selected.length ≤ K →
        (∀ a ∈ selected, a ∈ later) →
        ∃ (d e : Nat → Nat), (∀ i, d i ≤ K) ∧ (∀ i, e i ≤ (K+1)*L) ∧
          ∀ r ≤ p.slack, ∃ u < (K+1)*R^p.bin, ∀ (x y : Nat → Nat) (bit : Nat),
            1 + x p.idx + dot coords p.shift y + r +
              (selected.map (weight coords x y)).sum + bit =
            1 + x p.idx + dot (above.map Step.idx) d x + dot coords e y + bit + u := by
  obtain ⟨later, past, he, h⟩ := later_indices t full above p below hs
  refine ⟨later, past, he, ?_⟩
  intro selected hlen hsub
  have hd := distinct t
  rw [hs, List.map_append] at hd
  have hp := input p (by simp [he])
  have hv : ∀ a ∈ selected, a.idx ∈ above.map Step.idx ∧
      (∀ i, a.shift i ≤ L) ∧ a.slack < R ^ p.bin := by
    intro a ha
    have hm := hsub a ha
    have hl := input a (by rw [he]; exact List.mem_append.mpr (.inl hm))
    exact ⟨(h a hm).2, hl.1,
      Nat.lt_of_lt_of_le hl.2 (Nat.pow_le_pow_right hr (h a hm).1)⟩
  obtain ⟨d, e, h₁, h₂, hw⟩ := reconstruct (above.map Step.idx) coords selected
    p K L (R ^ p.bin) (hd.sublist (List.sublist_append_left _ _)) hlen hp.1 hv
  exact ⟨d, e, h₁, h₂, fun r hle => hw r (Nat.lt_of_le_of_lt hle hp.2)⟩


end Kourovka1531AUniformLinearBoundForClass.Reuse
