/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Kourovka1531AUniformLinearBoundForClass.SqrtLogTerm
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogPath
public import Kourovka1531AUniformLinearBoundForClass.SqrtLogCore

/-!
Lie-ring side of the sqrt-log transport class bound:

For every `n ≥ 1`, every `A ≥ 8` with `2 * n ≤ 2 ^ (A ^ 2)`, and every content-graded alternating
Lie ring `L : GradedLieRing d` with per-generator active output budgets `|H_b| ≤ n` (`hRank`),
every nonzero left-normed word `word : List (Fin d)` using all `d` generators
(`_hall : ∀ b : Fin d, b ∈ word`, `hnz : evalWord L word ≠ L.zero`) satisfies
`word.length < n * 2 ^ (19 * A)`.

With `A = max(8, ⌈√(log₂ (2n))⌉)` this is `c ≤ n · exp(O(√(log n)))` as `n` grows
(asymptotic corollary remark; not a Lean statement).

Proof: a word of length `≥ n · 2^(19A) ≥ c₀` gives an initial stage state; the terminal count
(`SqrtLogTerm.term_count`, §2) and the path count (`SqrtLogPath.path_count`, §3) bound the bad
index vectors of every letter, and `core_contra` (§4: averaging, forest bound, halving) turns
those bounds into a contradiction.

Core-only Lean 4, 0 sorry, 0 native_decide, standard axioms only.
-/

@[expose] public section

namespace Kourovka1531AUniformLinearBoundForClass.SqrtLog

open Kourovka1531AUniformLinearBoundForClass.RecordsLie

/-- TRANSPORT Lie bound: `word.length < n * 2 ^ (19 * A)` for `n ≥ 1`, `A ≥ 8`,
`2 * n ≤ 2 ^ (A ^ 2)`. The full-support hypothesis `_hall` is not needed by this route; it is
kept so the statement matches the frozen `PGroupBridge` output. -/
theorem sqrtlog_lie {d : Nat} (L : GradedLieRing d) (n A : Nat)
    (hn : 1 ≤ n) (hA : 8 ≤ A) (h2n : 2 * n ≤ 2 ^ (A ^ 2))
    (hRank : ∀ b : Fin d, ∃ Hb : List (Content d), Hb.length ≤ n ∧
      ∀ α, L.ActiveOutput b α → α ∈ Hb)
    (word : List (Fin d)) (_hall : ∀ b : Fin d, b ∈ word)
    (hnz : evalWord L word ≠ L.zero) :
    word.length < n * 2 ^ (19 * A) := by
  by_cases hlt : word.length < n * 2 ^ (19 * A)
  · exact hlt
  · exfalso
    have hbig : n * 2 ^ (19 * A) ≤ word.length := by omega
    have hc0 : c0 n A ≤ word.length := Nat.le_trans (c0_le n A hA) hbig
    have h2n' : 2 * n ≤ 2 ^ (A * A) := two_n_le_pow n A h2n
    have hDegRank : ∀ b : Fin d, ∃ Tb : List Nat, Tb.length ≤ n ∧
        ∀ deg, L.ActiveDeg b deg → deg ∈ Tb := by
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
      have hk0 : c0 n A ≤ st0.k := by rw [hst0_k]; exact hc0
      exact core_contra L n A hDegRank hn hA h2n' st0 hk0
        (fun c => term_count L n A hDegRank hn hA h2n' st0 hk0 c)
        (fun c => path_count L n A hDegRank hn hA h2n' st0 hk0 c)

end Kourovka1531AUniformLinearBoundForClass.SqrtLog
