/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.PGroupBounds
public import Kourovka1531AUniformLinearBoundForClass.NearLinearLie
import Mathlib.Tactic.Ring

/-!
# Quarter-Square Class Bound (`4 * c ≤ (n + 2)^2`) for Finite `p`-Groups

Sums the pivot-charge multiplicity bound `wordContent word x + d ≤ n + 2` over the `d`
generators to obtain `word.length ≤ d * (n + 2 - d)` and hence `4 * word.length ≤ (n + 2)^2`,
then carries the bound to finite `p`-groups via `PGroupBridge.pgroup_to_gradedLieRing`.
Beats Mann's `n^2 - n + 1` for every `n ≥ 3` (and holds unconditionally for all `n : ℕ`).
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.QuarterSquare

open Kourovka1531AUniformLinearBoundForClass

theorem quarter_square_lie {d : ℕ} (L : NearLinearLie.GradedLieRing d)
    (n : ℕ)
    (hRank : ∀ b : Fin d, ∃ Hb : List (NearLinearLie.Content d),
      Hb.length ≤ n ∧ ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (hall : ∀ b : Fin d, b ∈ word)
    (hnz : NearLinearLie.evalWord L word ≠ L.zero) :
    4 * word.length ≤ (n + 2) ^ 2 := by
  have hmult :=
    NearLinearLie.content_multiplicity_bound L n hRank word hall hnz
  have hsum : ((List.finRange d).map (NearLinearLie.wordContent word)).sum
      = word.length := NearLinearLie.cDeg_wordContent word
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    have : word.length = 0 := by rw [← hsum]; simp
    rw [this]; exact Nat.zero_le _
  · have hdn : d ≤ n + 2 := by
      have := hmult ⟨0, hd⟩
      omega
    obtain ⟨b, hb⟩ : ∃ b, n + 2 = d + b := ⟨n + 2 - d, by omega⟩
    have hle : ∀ i : Fin d, NearLinearLie.wordContent word i ≤ b := by
      intro i; have := hmult i; omega
    have hgen : ∀ l : List (Fin d),
        (l.map (NearLinearLie.wordContent word)).sum ≤ l.length * b := by
      intro l
      induction l with
      | nil => simp
      | cons z zs ih =>
        have hz := hle z
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    have hlen : word.length ≤ d * b := by
      rw [← hsum]
      simpa [List.length_finRange] using hgen (List.finRange d)
    rw [hb]
    have h4 : 4 * (d * b) ≤ (d + b) ^ 2 := by
      rcases le_total d b with hdb | hbd
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdb
        have hsq : (d + (d + k)) ^ 2 = 4 * (d * (d + k)) + k ^ 2 := by ring
        omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbd
        have hsq : ((b + k) + b) ^ 2 = 4 * ((b + k) * b) + k ^ 2 := by ring
        omega
    exact le_trans (Nat.mul_le_mul_left 4 hlen) h4

theorem pgroup_quarter_square {p n : ℕ} (hp : p.Prime)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (S : Set G) (hS : SmallGenerators p n S) :
    4 * Group.nilpotencyClass G ≤ (n + 2) ^ 2 := by
  by_cases hc : 1 ≤ Group.nilpotencyClass G
  · obtain ⟨d, L, word, hlen, hall, hnz, hRank⟩ :=
      PGroupBridge.pgroup_to_gradedLieRing hp G hG S hS hc
    have hnz' : NearLinearLie.evalWord (PGroupBounds.toNearLinear L) word
        ≠ (PGroupBounds.toNearLinear L).zero := by
      rw [PGroupBounds.evalWord_toNearLinear]; exact hnz
    have hres := quarter_square_lie (PGroupBounds.toNearLinear L) n
      hRank word hall hnz'
    rwa [hlen] at hres
  · have hc0 : Group.nilpotencyClass G = 0 := by omega
    rw [hc0]; exact Nat.zero_le _

end Kourovka1531AUniformLinearBoundForClass.QuarterSquare
