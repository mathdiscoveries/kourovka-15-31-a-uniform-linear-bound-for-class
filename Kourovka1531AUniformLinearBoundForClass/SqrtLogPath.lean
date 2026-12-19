/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogPathHit

/-!
The path event is rare under the transport argument with per-block local charging.

For every fixed prefix `u` of length `6A`, the suffixes `y` of length `2A` for which `pathEv`
holds on `u ++ y` are covered by the filtered walks of `LocalTransport.path_bound`. A state of
the walk keeps the block plan, the index prefix, the current right weight `z` and the outcome of
the endpoint test at its last input. Summing over `u` gives `path_count`.

Core-only Lean 4, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-! ## Block plans and their flags -/

/-- Default block for `List.getD`. -/
def path_dflt : LocalTransport.Block := ⟨false, false, false, fun _ => false⟩

/-- Direction of the endpoint test of a block. -/
def path_back (b : LocalTransport.Block) : Bool :=
  b.includes (if b.a = b.b then b.b else b.c)

/-- Side taken at step `m` of a block. -/
def path_pick (b : LocalTransport.Block) (m : Nat) : Bool :=
  if m = 0 then b.a else if m = 1 then b.b else b.c

theorem path_bill_len (v : LocalTransport.Block) : (LocalTransport.bill v).length = 3 := by
  unfold LocalTransport.bill
  split <;> repeat' first | split | decide

theorem path_flags_cons (v : LocalTransport.Block) (bs : List LocalTransport.Block) :
    LocalTransport.flags (v :: bs) = LocalTransport.bill v ++ LocalTransport.flags bs := by
  unfold LocalTransport.flags
  rw [List.flatMap_cons]

theorem path_flags_getD : ∀ (bs : List LocalTransport.Block) (j : Nat), j < 3 * bs.length →
    (LocalTransport.flags bs).getD j false =
      (LocalTransport.bill (bs.getD (j / 3) path_dflt)).getD (j % 3) false
  | [], j, hj => by simp at hj
  | v :: bs, j, hj => by
    rw [List.length_cons] at hj
    rw [path_flags_cons]
    by_cases h3 : j < 3
    · have e1 : j / 3 = 0 := by omega
      have e2 : j % 3 = j := by omega
      have hl : j < (LocalTransport.bill v).length := by rw [path_bill_len]; exact h3
      rw [e1, e2, List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hl]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      have e1 : (k + 3) / 3 = k / 3 + 1 := by omega
      have e2 : (k + 3) % 3 = k % 3 := by omega
      have hl : (LocalTransport.bill v).length ≤ k + 3 := by rw [path_bill_len]; omega
      rw [e1, e2, List.getD_cons_succ, ← path_flags_getD bs k (by omega),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hl, path_bill_len, Nat.add_sub_cancel]

theorem path_flags_out (bs : List LocalTransport.Block) (j : Nat) (h : 3 * bs.length ≤ j) :
    (LocalTransport.flags bs).getD j false = false := by
  have hl : (LocalTransport.flags bs).length ≤ j := by
    rw [(LocalTransport.bill_size bs).1]; exact h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
  rfl

theorem path_head_getD (pay : List Bool) : pay.headD false = pay.getD 0 false := by
  cases pay <;> simp

theorem path_tail_getD (pay : List Bool) (j : Nat) :
    pay.tail.getD j false = pay.getD (j + 1) false := by
  cases pay <;> simp

/-- A chain of states that follows the children and passes every billed test lies in the walk. -/
theorem path_chain {S : Type} (children : S → List S) (eligible : S → Bool) :
    ∀ (ds : List Nat) (pay : List Bool) (σ : Nat → S),
      (∀ j, j < ds.length → σ (j + 1) ∈ (children (σ j)).take (ds.getD j 0) ∧
        (pay.getD j false = true → eligible (σ (j + 1)) = true)) →
      σ ds.length ∈ LocalTransport.walk children eligible ds pay (σ 0)
  | [], _, _, _ => by simp [LocalTransport.walk]
  | e :: ds, pay, σ, h => by
    have ih := path_chain children eligible ds pay.tail (fun j => σ (j + 1)) (by
      intro j hj
      have hh := h (j + 1) (by rw [List.length_cons]; omega)
      rw [List.getD_cons_succ, ← path_tail_getD] at hh
      exact hh)
    have h0 := h 0 (by rw [List.length_cons]; omega)
    rw [List.getD_cons_zero, ← path_head_getD] at h0
    simp only [LocalTransport.walk]
    rw [List.mem_flatMap]
    refine ⟨σ 1, ?_, ih⟩
    by_cases hp : pay.headD false = true
    · rw [ite_eq_left hp]
      exact List.mem_filter.mpr ⟨h0.1, h0.2 hp⟩
    · rw [ite_eq_right hp]
      exact h0.1

/-! ## One step of a channel -/

theorem path_step_arith (inc : Bool → Bool) (zj zj1 kj kj1 p w : Nat) (hk : kj1 + w = kj)
    (hpw : p ≤ w) (hzj1 : 1 + zj1 ≤ kj1) (hz : zj = zj1 ∨ zj = zj1 + w) :
    chan inc zj (kj - 1 - zj) = chan inc zj1 (kj1 - 1 - zj1) +
      (if inc (decide (zj ≠ zj1)) then p + (w - p) else 0) := by
  unfold chan
  by_cases hd : zj = zj1
  · have e : decide (zj ≠ zj1) = false := decide_eq_false (fun h => h hd)
    rw [e]
    cases inc true <;> cases inc false <;>
      simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · have e : decide (zj ≠ zj1) = true := decide_eq_true hd
    rw [e]
    cases inc true <;> cases inc false <;>
      simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-! ## The plan of a successful path -/

def path_mk (side : Nat → Bool) (g : Nat → Bool → Bool) (K : Nat) : List LocalTransport.Block :=
  (List.range K).map fun β => ⟨side (3 * β), side (3 * β + 1), side (3 * β + 2), g β⟩

theorem path_mk_len (side : Nat → Bool) (g : Nat → Bool → Bool) (K : Nat) :
    (path_mk side g K).length = K := by
  unfold path_mk
  rw [List.length_map, List.length_range]

theorem path_mk_getD (side : Nat → Bool) (g : Nat → Bool → Bool) (K β : Nat) (h : β < K) :
    (path_mk side g K).getD β path_dflt =
      ⟨side (3 * β), side (3 * β + 1), side (3 * β + 2), g β⟩ := by
  unfold path_mk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- Block plan of a path: every billed step passes the endpoint test of its block. -/
theorem path_blocks (Lp Rp : Nat → Prop) (ratio M : Nat) (Z Qv P W : Nat → Nat)
    (side : Nat → Bool)
    (hstep : ∀ (inc : Bool → Bool) (j : Nat), j < M →
      chan inc (Z j) (Qv j) = chan inc (Z (j + 1)) (Qv (j + 1)) +
        (if inc (side j) then P (j + 1) + (W (j + 1) - P (j + 1)) else 0))
    (hslack : ∀ j s, 1 ≤ j → j < s → s ≤ M → W j - P j ≤ ratio * (W s - P s + 1))
    (hevid : ∀ j, j ≤ M → ∃ inc : Bool → Bool,
      LocalTransport.evidence Lp Rp ratio (chan inc (Z j) (Qv j)) (P j) (W j - P j)) :
    ∃ bs : List LocalTransport.Block, bs.length = M / 3 ∧
      (∀ j, j < 3 * (M / 3) → path_pick (bs.getD (j / 3) path_dflt) (j % 3) = side j) ∧
      (∀ j, (LocalTransport.flags bs).getD j false = true → j < 3 * (M / 3) ∧
        LocalTransport.test Lp Rp (path_back (bs.getD (j / 3) path_dflt))
          (chan (bs.getD (j / 3) path_dflt).includes (Z j) (Qv j)) (P (j + 1))) := by
  have hch : ∀ β : Nat, ∃ inc : Bool → Bool, β < M / 3 →
      (side (3 * β) = side (3 * β + 1) →
        LocalTransport.evidence Lp Rp ratio
          (chan inc (Z (3 * β + 2)) (Qv (3 * β + 2))) (P (3 * β + 2))
          (W (3 * β + 2) - P (3 * β + 2))) ∧
      (side (3 * β) ≠ side (3 * β + 1) →
        LocalTransport.evidence Lp Rp ratio
          (chan inc (Z (3 * β + 3)) (Qv (3 * β + 3))) (P (3 * β + 3))
          (W (3 * β + 3) - P (3 * β + 3))) := by
    intro β
    by_cases hβ : β < M / 3
    · by_cases hs : side (3 * β) = side (3 * β + 1)
      · obtain ⟨inc, hi⟩ := hevid (3 * β + 2) (by omega)
        exact ⟨inc, fun _ => ⟨fun _ => hi, fun h => absurd hs h⟩⟩
      · obtain ⟨inc, hi⟩ := hevid (3 * β + 3) (by omega)
        exact ⟨inc, fun _ => ⟨fun h => absurd h hs, fun _ => hi⟩⟩
    · exact ⟨fun _ => false, fun h => absurd h hβ⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hch
  refine ⟨path_mk side g (M / 3), path_mk_len _ _ _, ?_, ?_⟩
  · intro j hj
    obtain ⟨β, m, hm, rfl⟩ : ∃ β m, m < 3 ∧ j = 3 * β + m :=
      ⟨j / 3, j % 3, Nat.mod_lt _ (by decide), by omega⟩
    have h1 : (3 * β + m) / 3 = β := by omega
    have h2 : (3 * β + m) % 3 = m := by omega
    rw [h1, h2, path_mk_getD side g _ β (by omega)]
    unfold path_pick
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> rfl
  · intro j hj
    by_cases hjM : j < 3 * (M / 3)
    · refine ⟨hjM, ?_⟩
      have hjl : j < 3 * (path_mk side g (M / 3)).length := by rw [path_mk_len]; exact hjM
      rw [path_flags_getD _ _ hjl] at hj
      obtain ⟨β, m, hm, rfl⟩ : ∃ β m, m < 3 ∧ j = 3 * β + m :=
        ⟨j / 3, j % 3, Nat.mod_lt _ (by decide), by omega⟩
      have h1 : (3 * β + m) / 3 = β := by omega
      have h2 : (3 * β + m) % 3 = m := by omega
      have hβ : β < M / 3 := by omega
      rw [h1, h2, path_mk_getD side g _ β hβ] at hj
      rw [h1, path_mk_getD side g _ β hβ]
      have hle := LocalTransport.local_endpoint
        ⟨side (3 * β), side (3 * β + 1), side (3 * β + 2), g β⟩ Lp Rp ratio
        (chan (g β) (Z (3 * β)) (Qv (3 * β)))
        (chan (g β) (Z (3 * β + 1)) (Qv (3 * β + 1)))
        (chan (g β) (Z (3 * β + 2)) (Qv (3 * β + 2)))
        (chan (g β) (Z (3 * β + 3)) (Qv (3 * β + 3)))
        (P (3 * β + 1)) (P (3 * β + 2)) (P (3 * β + 3))
        (W (3 * β + 1) - P (3 * β + 1)) (W (3 * β + 2) - P (3 * β + 2))
        (W (3 * β + 3) - P (3 * β + 3))
        (hstep (g β) (3 * β) (by omega))
        (hstep (g β) (3 * β + 1) (by omega))
        (hstep (g β) (3 * β + 2) (by omega))
        (by
          split
          · next hs =>
            exact ⟨(hg β hβ).1 hs, hslack _ _ (by omega) (by omega) (by omega)⟩
          · next hs =>
            exact ⟨(hg β hβ).2 hs, hslack _ _ (by omega) (by omega) (by omega),
              hslack _ _ (by omega) (by omega) (by omega)⟩)
      dsimp only at hle
      unfold path_back
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
        rcases hle with ⟨hb, ht⟩ | ⟨hb, ht⟩ | ⟨hb, ht⟩ <;>
        first
          | exact ht
          | (rw [hb] at hj; exact absurd hj (by decide))
    · have hjl : 3 * (path_mk side g (M / 3)).length ≤ j := by rw [path_mk_len]; omega
      rw [path_flags_out _ _ hjl] at hj
      exact absurd hj (by decide)

/-! ## Branching degrees of the last `2A` stages -/

def path_ds (n A : Nat) : List Nat := (List.range' (1 + 6 * A) (2 * A)).map (dD n)

theorem path_ds_len (n A : Nat) : (path_ds n A).length = 2 * A := by
  unfold path_ds
  rw [List.length_map, List.length_range']

theorem path_ds_getD (n A j : Nat) (h : j < 2 * A) :
    (path_ds n A).getD j 0 = dD n (1 + 6 * A + j) := by
  unfold path_ds
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' h, Nat.one_mul]
  rfl

theorem path_range_prod (D : Nat → Nat) :
    ∀ s l : Nat, ((List.range' s l).map D).prod = SubexpLie.prodD D s l
  | _, 0 => rfl
  | s, l + 1 => by
    rw [List.range'_succ, List.map_cons, List.prod_cons, path_range_prod D (s + 1) l]
    rfl

theorem path_wide (n A : Nat) : ∀ x ∈ path_ds n A, n * 2 ^ (6 * A) ≤ x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hi' := (List.mem_range'_1.mp hi).1
  show n * 2 ^ (6 * A) ≤ 2 ^ (i - 1) * n
  rw [Nat.mul_comm n]
  exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## The endpoint test is sparse -/

theorem path_test_sparse (Q : Nat) (hQ : 1 ≤ Q) (T : List Nat) (back : Bool) (X : Nat) :
    Sparse (fun p => LocalTransport.test (isLeftEnd Q T) (isRightEnd Q T) back X p)
      (Q * T.length) := by
  intro ps hnd hps
  cases back
  · have hnd' : (ps.map fun p => 1 + X + p).Nodup := nodup_map_on (by
      intro x _ y _ hxy
      have h' : 1 + X + x = 1 + X + y := hxy
      omega) hnd
    have h := leftEnd_sparse Q hQ T _ hnd' (by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      exact hps p hp)
    rw [List.length_map] at h
    exact h
  · have hnd' : (ps.map fun p => 1 + X - p).Nodup := nodup_map_on (by
      intro x hx y hy hxy
      have h' : 1 + X - x = 1 + X - y := hxy
      have h1 : x ≤ X := (hps x hx).1
      have h2 : y ≤ X := (hps y hy).1
      omega) hnd
    have h := rightEnd_sparse Q hQ T _ hnd' (by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      exact (hps p hp).2)
    rw [List.length_map] at h
    exact h

/-! ## List helpers -/

theorem path_sum_le {α : Type} (f : α → Nat) (c B : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x * c ≤ B) → (l.map f).sum * c ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul,
      Nat.add_comm (l.length * B)]
    exact Nat.add_le_add (h x (by simp)) (path_sum_le f c B l fun y hy => h y (by simp [hy]))

theorem path_append_mem (D : Nat → Nat) (l1 l2 : Nat) (u y : List Nat)
    (hu : u ∈ SubexpLie.idxSpace D 1 l1) (hy : y ∈ SubexpLie.idxSpace D (1 + l1) l2) :
    u ++ y ∈ SubexpLie.idxSpace D 1 (l1 + l2) := by
  obtain ⟨hul, hub⟩ := (SubexpLie.idxSpace_spec D 1 l1 u).mp hu
  obtain ⟨hyl, hyb⟩ := (SubexpLie.idxSpace_spec D (1 + l1) l2 y).mp hy
  refine (SubexpLie.idxSpace_spec D 1 (l1 + l2) (u ++ y)).mpr
    ⟨by rw [List.length_append, hul, hyl], ?_⟩
  intro t ht
  have ht' := ht
  rw [List.length_append] at ht'
  by_cases h : t < u.length
  · rw [List.getElem_append_left h]
    exact hub t h
  · have hle : u.length ≤ t := by omega
    rw [List.getElem_append_right hle]
    have hb := hyb (t - u.length) (by omega)
    have e : 1 + l1 + (t - u.length) = 1 + t := by omega
    rw [e] at hb
    exact hb

theorem path_getD_lt (D : Nat → Nat) (s l : Nat) (y : List Nat)
    (hy : y ∈ SubexpLie.idxSpace D s l) (j : Nat) (hj : j < l) : y.getD j 0 < D (s + j) := by
  obtain ⟨hyl, hyb⟩ := (SubexpLie.idxSpace_spec D s l y).mp hy
  have hj' : j < y.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  exact hyb j hj'

/-! ## The walk over index suffixes -/

/-- State of the walk: block plan, index prefix, current right weight, outcome of the last
endpoint test. -/
structure path_state where
  code : List LocalTransport.Block
  pre : List Nat
  z : Nat
  flag : Bool

/-- Current block of a state. -/
def path_blk (A : Nat) (s : path_state) : LocalTransport.Block :=
  s.code.getD ((s.pre.length - 6 * A) / 3) path_dflt

section Run

variable {d : Nat} (L : GradedLieRing d) (n A : Nat)
  (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)

/-- Child of a state at input `x`. -/
noncomputable def path_child (st0 : StageState L) (T : List Nat) (s : path_state) (x : Nat) :
    path_state where
  code := s.code
  pre := s.pre ++ [x]
  z := if path_pick (path_blk A s) ((s.pre.length - 6 * A) % 3) then
      s.z - nodeW L n A hDegRank (runFrom L n A hDegRank st0 1 s.pre) (s.pre.length + 1) x
    else s.z
  flag := SubexpLie.propBool (LocalTransport.test
    (isLeftEnd (4 * (1 + 2 ^ A)) T) (isRightEnd (4 * (1 + 2 ^ A)) T) (path_back (path_blk A s))
    (chan (path_blk A s).includes s.z ((runFrom L n A hDegRank st0 1 s.pre).k - 1 - s.z))
    (nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 s.pre) (s.pre.length + 1) x))

/-- Children of a valid state, in input order; an invalid state has none. -/
noncomputable def path_children (st0 : StageState L) (T : List Nat) (s : path_state) :
    List path_state :=
  if SubexpLie.propBool
      (s.pre ∈ SubexpLie.idxSpace (dD n) 1 s.pre.length ∧ s.pre.length < 8 * A) then
    (List.range (dD n (s.pre.length + 1))).map (path_child L n A hDegRank st0 T s)
  else []

/-- The states along a fixed suffix `y`. -/
noncomputable def path_iter (st0 : StageState L) (T : List Nat) (s0 : path_state)
    (y : List Nat) : Nat → path_state
  | 0 => s0
  | j + 1 => path_child L n A hDegRank st0 T (path_iter st0 T s0 y j) (y.getD j 0)

theorem path_rare (hA : 1 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (T : List Nat) (hT : T.length ≤ n) (s : path_state) :
    ((path_children L n A hDegRank st0 T s).filter fun t => t.flag).length ≤
      4 * (1 + 2 ^ A) * n := by
  have hQ : 1 ≤ 4 * (1 + 2 ^ A) := Nat.mul_pos (by decide) (Nat.add_pos_left (by decide) _)
  unfold path_children
  split
  · next hc =>
    have hc' := (SubexpLie.propBool_eq_true _).mp hc
    rw [List.filter_map, List.length_map]
    exact Nat.le_trans
      (count_range_inj_sparse (dD n (s.pre.length + 1)) _
        (nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 s.pre) (s.pre.length + 1))
        (fun p => LocalTransport.test (isLeftEnd (4 * (1 + 2 ^ A)) T)
          (isRightEnd (4 * (1 + 2 ^ A)) T) (path_back (path_blk A s))
          (chan (path_blk A s).includes s.z
            ((runFrom L n A hDegRank st0 1 s.pre).k - 1 - s.z)) p)
        (path_test_sparse (4 * (1 + 2 ^ A)) hQ T _ _)
        (fun x y hx hy hxy => run_inj L n A hDegRank hA h2n st0 hk0 s.pre s.pre.length
          hc'.1 hc'.2 x y hx hy hxy))
      (Nat.mul_le_mul_left _ hT)
  · simp

theorem path_pair_weight (st : StageState L) (U V : Tree d) (c : Fin d)
    (h : pairAt st.ctx st.U.content U (Tree.node (Tree.leaf c) V)) :
    U.weight + (1 + V.weight) = st.k := by
  have e := congrArg cDeg h.1
  rw [cDeg_add, Tree.cDeg_content, Tree.cDeg_content, Tree.cDeg_content,
    StageState.U_weight] at e
  exact e

/-- The suffix of a successful path is covered by a filtered walk. -/
theorem path_cover (hn : 1 ≤ n) (hA : 8 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A)) (st0 : StageState L)
    (hk0 : c0 n A ≤ st0.k) (c : Fin d) (T : List Nat) (hT : ∀ deg, L.ActiveDeg c deg → deg ∈ T)
    (u y : List Nat) (hu : u ∈ SubexpLie.idxSpace (dD n) 1 (6 * A))
    (hy : y ∈ SubexpLie.idxSpace (dD n) (1 + 6 * A) (2 * A))
    (hev : pathEv L n A hDegRank st0 c (u ++ y)) :
    ∃ i ∈ T.map (· - 1), ∃ bs : List LocalTransport.Block, bs.length = 2 * A / 3 ∧
      y ∈ (LocalTransport.walk (path_children L n A hDegRank st0 T) (fun s => s.flag)
        (path_ds n A) (LocalTransport.flags bs) ⟨bs, u, i, false⟩).map
          (fun s => s.pre.drop (6 * A)) := by
  have hA1 : 1 ≤ A := by omega
  have hul := ((SubexpLie.idxSpace_spec (dD n) 1 (6 * A) u).mp hu).1
  have hyl := ((SubexpLie.idxSpace_spec (dD n) (1 + 6 * A) (2 * A) y).mp hy).1
  have hv : u ++ y ∈ SubexpLie.idxSpace (dD n) 1 (8 * A) := by
    have h := path_append_mem (dD n) (6 * A) (2 * A) u y hu hy
    rw [show 6 * A + 2 * A = 8 * A by omega] at h
    exact h
  have htake : ∀ j, (u ++ y).take (6 * A + j) = u ++ y.take j := by
    intro j
    rw [← hul]
    exact List.take_length_add_append j
  have hst : ∀ j, runFrom L n A hDegRank st0 1 (u ++ y.take j) =
      stAt L n A hDegRank st0 (u ++ y) (6 * A + j) := by
    intro j
    unfold stAt
    rw [htake]
  have hgetD : ∀ j, (u ++ y).getD (6 * A + j) 0 = y.getD j 0 := by
    intro j
    have hl : u.length ≤ 6 * A + j := by omega
    have e : 6 * A + j - u.length = j := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl, e,
      ← List.getD_eq_getElem?_getD]
  have hP : ∀ j, nodeP L n A hDegRank (runFrom L n A hDegRank st0 1 (u ++ y.take j))
      (6 * A + j + 1) (y.getD j 0) = pAt L n A hDegRank st0 (u ++ y) (6 * A + (j + 1)) := by
    intro j
    rw [hst, ← hgetD j]
    rfl
  have hW : ∀ j, nodeW L n A hDegRank (runFrom L n A hDegRank st0 1 (u ++ y.take j))
      (6 * A + j + 1) (y.getD j 0) = wAt L n A hDegRank st0 (u ++ y) (6 * A + (j + 1)) := by
    intro j
    rw [hst, ← hgetD j]
    rfl
  have hlen : ∀ j, j ≤ 2 * A → (u ++ y.take j).length = 6 * A + j := by
    intro j hj
    rw [List.length_append, List.length_take, hyl, hul, Nat.min_eq_left hj]
  obtain ⟨z, hz, hzs⟩ := hev
  have hkz : ∀ j, j ≤ 2 * A →
      1 + z j ≤ (stAt L n A hDegRank st0 (u ++ y) (6 * A + j)).k := by
    intro j hj
    obtain ⟨U, V, hV, hp⟩ := hz j hj
    have h := path_pair_weight L _ U V c hp
    omega
  have hwz : ∀ j, j < 2 * A → z j = z (j + 1) ∨
      z j = z (j + 1) + wAt L n A hDegRank st0 (u ++ y) (6 * A + (j + 1)) := hzs
  obtain ⟨bs, hbl, hpick, hflag⟩ := path_blocks
    (isLeftEnd (4 * (1 + 2 ^ A)) T) (isRightEnd (4 * (1 + 2 ^ A)) T) (2 ^ A) (2 * A) z
    (fun j => (stAt L n A hDegRank st0 (u ++ y) (6 * A + j)).k - 1 - z j)
    (fun j => pAt L n A hDegRank st0 (u ++ y) (6 * A + j))
    (fun j => wAt L n A hDegRank st0 (u ++ y) (6 * A + j))
    (fun j => decide (z j ≠ z (j + 1)))
    (by
      intro inc j hj
      obtain ⟨-, -, h3, -, h5, -, -, -, -⟩ := run_step L n A hDegRank hA1 h2n st0 hk0 (u ++ y)
        (8 * A) hv (Nat.le_refl _) (6 * A + (j + 1)) (by omega) (by omega)
      exact path_step_arith inc _ _ _ _ _ _ h5 h3 (hkz (j + 1) (by omega)) (hwz j hj))
    (by
      intro j s hj hjs hs
      exact run_slack L n A hDegRank hA1 h2n st0 hk0 (u ++ y) (8 * A) hv (Nat.le_refl _)
        (6 * A + j) (6 * A + s) (by omega) (by omega) (by omega))
    (by
      intro j hj
      obtain ⟨U, V, hV, hp⟩ := hz j hj
      obtain ⟨inc, hi⟩ := path_stage_evidence L n A hDegRank hn hA h2n st0 hk0 (u ++ y) hv c T hT
        (6 * A + j) (by omega) (by omega) U V hp
      have h := path_pair_weight L _ U V c hp
      have e : U.weight = (stAt L n A hDegRank st0 (u ++ y) (6 * A + j)).k - 1 - z j := by omega
      rw [hV, e] at hi
      exact ⟨inc, hi⟩)
  refine ⟨z 0, ?_, bs, hbl, ?_⟩
  · obtain ⟨U, V, hV, hp⟩ := hz 0 (by omega)
    have h := hT _ (hit_initial L _ U V c hp.2)
    rw [hV] at h
    exact List.mem_map.mpr ⟨z 0 + 1, h, Nat.add_sub_cancel (n := z 0) (m := 1)⟩
  · have inv : ∀ j, j ≤ 2 * A →
        (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre = u ++ y.take j ∧
        (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).code = bs ∧
        (j ≤ 3 * (2 * A / 3) →
          (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).z = z j) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨?_, rfl, fun _ => rfl⟩
        rw [List.take_zero, List.append_nil]
        rfl
      | succ j ih =>
        intro hj
        obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
        refine ⟨?_, ih2, ?_⟩
        · show (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre ++ [y.getD j 0] = _
          rw [ih1, walk_take_succ y j (by omega), List.append_assoc]
        · intro hjz
          show (if path_pick (List.getD
                (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).code
                (((path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length
                  - 6 * A) / 3) path_dflt)
              (((path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length
                  - 6 * A) % 3) then
              (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).z -
                nodeW L n A hDegRank (runFrom L n A hDegRank st0 1
                  (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre)
                  ((path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length + 1)
                  (y.getD j 0)
            else (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).z) = z (j + 1)
          rw [ih1, ih2, ih3 (by omega), hlen j (by omega), Nat.add_sub_cancel_left,
            hpick j (by omega), hW]
          by_cases hd : z j = z (j + 1)
          · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact fun h => h hd)]
            exact hd
          · rw [ite_eq_left (decide_eq_true hd)]
            rcases hwz j (by omega) with h | h
            · exact absurd h hd
            · omega
    have hchain := path_chain (path_children L n A hDegRank st0 T) (fun s => s.flag)
      (path_ds n A) (LocalTransport.flags bs)
      (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y) (by
        intro j hj
        rw [path_ds_len] at hj
        obtain ⟨i1, i2, i3⟩ := inv j (by omega)
        have hl := hlen j (by omega)
        constructor
        · have hmem : u ++ y.take j ∈ SubexpLie.idxSpace (dD n) 1 (6 * A + j) := by
            rw [← htake]
            exact idxSpace_take (dD n) 1 (8 * A) (6 * A + j) _ hv (by omega)
          have hcond : SubexpLie.propBool
              ((path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre ∈
                SubexpLie.idxSpace (dD n) 1
                  (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length ∧
              (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length < 8 * A) =
                true := by
            rw [SubexpLie.propBool_eq_true, i1, hl]
            exact ⟨hmem, by omega⟩
          have hlp : (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length + 1 =
              1 + 6 * A + j := by rw [i1, hl]; omega
          unfold path_children
          rw [ite_eq_left hcond, path_ds_getD n A j hj, hlp, List.take_of_length_le (by
            rw [List.length_map, List.length_range]; exact Nat.le_refl _)]
          exact List.mem_map.mpr ⟨y.getD j 0,
            List.mem_range.mpr (path_getD_lt (dD n) (1 + 6 * A) (2 * A) y hy j hj), rfl⟩
        · intro hf
          obtain ⟨hj3, ht⟩ := hflag j hf
          show SubexpLie.propBool (LocalTransport.test
            (isLeftEnd (4 * (1 + 2 ^ A)) T) (isRightEnd (4 * (1 + 2 ^ A)) T)
            (path_back (List.getD
              (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).code
              (((path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length
                - 6 * A) / 3) path_dflt))
            (chan (List.getD
              (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).code
              (((path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length
                - 6 * A) / 3) path_dflt).includes
              (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).z
              ((runFrom L n A hDegRank st0 1
                (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre).k - 1 -
                (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).z))
            (nodeP L n A hDegRank (runFrom L n A hDegRank st0 1
              (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre)
              ((path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y j).pre.length + 1)
              (y.getD j 0))) = true
          rw [SubexpLie.propBool_eq_true, i1, i2, i3 (by omega), hl, Nat.add_sub_cancel_left,
            hP, hst]
          exact ht)
    rw [path_ds_len] at hchain
    refine List.mem_map.mpr ⟨_, hchain, ?_⟩
    show (path_iter L n A hDegRank st0 T ⟨bs, u, z 0, false⟩ y (2 * A)).pre.drop (6 * A) = y
    rw [(inv (2 * A) (Nat.le_refl _)).1, List.drop_left' hul,
      List.take_of_length_le (Nat.le_of_eq hyl)]

end Run

/-! ## The count -/

/-- Sibling-path rarity: at most a `2^(-4A)` fraction of the index vectors carries the path event of a
fixed leaf `c`. -/
theorem path_count {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧ ∀ deg, L.ActiveDeg b deg → deg ∈ Tb)
    (hn : 1 ≤ n) (hA : 8 ≤ A) (h2n : 2 * n ≤ 2 ^ (A * A))
    (st0 : StageState L) (hk0 : c0 n A ≤ st0.k) (c : Fin d) :
    ((SubexpLie.idxSpace (dD n) 1 (8 * A)).filter fun v =>
        SubexpLie.propBool (pathEv L n A hDegRank st0 c v)).length * 2 ^ (4 * A) ≤
      SubexpLie.prodD (dD n) 1 (8 * A) := by
  obtain ⟨T, hTn, hT⟩ := hDegRank c
  rw [show 8 * A = 6 * A + 2 * A by omega, SubexpLie.filter_idxSpace_split,
    SubexpLie.prodD_add, ← SubexpLie.idxSpace_length (dD n) 1 (6 * A)]
  apply path_sum_le
  intro u hu
  rw [← path_range_prod (dD n) (1 + 6 * A) (2 * A)]
  exact LocalTransport.path_bound (path_children L n A hDegRank st0 T) (fun s => s.flag) A n hA
    (by omega) (path_ds n A) (path_ds_len n A) (path_wide n A)
    (path_rare L n A hDegRank (by omega) h2n st0 hk0 T hTn)
    (T.map (· - 1)) (by rw [List.length_map]; exact hTn)
    (fun i bs => ⟨bs, u, i, false⟩) (fun s => s.pre.drop (6 * A)) _
    (nodup_filter _ (SubexpLie.idxSpace_nodup _ _ _))
    (fun y hy => by
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      exact path_cover L n A hDegRank hn hA h2n st0 hk0 c T hT u y hu hy1
        ((SubexpLie.propBool_eq_true _).mp hy2))

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
