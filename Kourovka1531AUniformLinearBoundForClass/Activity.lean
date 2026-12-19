/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.Spec

/-! The generator budget directly in the group. At index i, activity
means a nonzero commutator from degree i+1 to degree i+2. -/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass

open Subgroup commutatorElement

variable {G : Type*} [Group G] {p n : ℕ}

/-- A degree detected before tensoring the integral lower central factors. -/
def Active (x : G) (i : ℕ) : Prop :=
  ∃ g ∈ (⊤ : Subgroup G).lowerCentralSeries i,
    ⁅g, x⁆ ∉ (⊤ : Subgroup G).lowerCentralSeries (i + 2)

/-- Joining the centralizer to successive terms gives one descending chain. -/
def layer (x : G) (i : ℕ) : Subgroup G :=
  centralizer {x} ⊔ (⊤ : Subgroup G).lowerCentralSeries i

theorem layer_anti (x : G) : Antitone (layer x) :=
  fun _ _ hij => sup_le_sup_left ((⊤ : Subgroup G).lowerCentralSeries_antitone hij) _

theorem active_drop {x : G} {i : ℕ} (h : Active x i) :
    layer x (i + 1) < layer x i := by
  obtain ⟨g, hg, hn⟩ := h
  refine lt_of_le_not_ge (layer_anti x (Nat.le_succ _)) ?_
  intro he
  have hinc : (⊤ : Subgroup G).lowerCentralSeries i ≤ layer x i := le_sup_right
  have hm : g ∈ layer x (i + 1) := he (hinc hg)
  unfold layer at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hm
  have hac : ⁅a, x⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_singleton_iff.mp ha)
  apply hn
  rw [commutatorElement_mul_left_eq_conj_mul, hac, mul_one]
  have hc : ⁅b, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (i + 2) :=
    commutator_mem_commutator hb (mem_top x)
  exact Subgroup.Normal.conj_mem inferInstance _ hc a

variable [Finite G]

/-- A strict subgroup inclusion costs a factor of at least p. -/
theorem index_step (hp : p.Prime) (hG : IsPGroup p G) {H K : Subgroup G}
    (h : H < K) : K.index * p ≤ H.index := by
  obtain ⟨m, hm⟩ := isPGroup_iff_card_dvd_pow.mp hG
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (K.index_dvd_card.trans hm)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (H.index_dvd_card.trans hm)
  have hlt := index_strictAnti h
  rw [hi, hj] at hlt
  have hij : i < j := by
    by_contra! hji
    exact hlt.not_ge (Nat.pow_le_pow_right hp.pos hji)
  rw [hi, hj, ← pow_succ]
  exact Nat.pow_le_pow_right hp.pos hij

open scoped Classical in
theorem activity_cost (hp : p.Prime) (hG : IsPGroup p G) (x : G) (m : ℕ) :
    p ^ ((Finset.range m).filter (Active x)).card ≤ (layer x m).index := by
  induction m with
  | zero => simp [layer]
  | succ i ih =>
    rw [Finset.range_add_one]
    by_cases ha : Active x i
    · rw [Finset.filter_insert, ite_eq_left ha, Finset.card_insert_of_notMem, pow_succ]
      · exact le_trans (Nat.mul_le_mul_right p ih) (index_step hp hG (active_drop ha))
      · simp
    · rw [Finset.filter_insert, ite_eq_right ha]
      exact ih.trans (index_antitone (layer_anti x (Nat.le_succ i)))

open scoped Classical in
theorem activity_budget (hp : p.Prime) (hG : IsPGroup p G)
    {S : Set G} (hS : SmallGenerators p n S) {x : G} (hx : x ∈ S) (m : ℕ) :
    ((Finset.range m).filter (Active x)).card ≤ n := by
  have hle : centralizer {x} ≤ layer x m := le_sup_left
  have hpow := (activity_cost hp hG x m).trans ((index_antitone hle).trans (hS.2 x hx))
  exact (pow_le_pow_iff_right₀ hp.one_lt).mp hpow

end Kourovka1531AUniformLinearBoundForClass
