/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Lemma

/-!
# The threshold for the final iteration

The three size conditions in the final iteration admit an explicit bound in terms of
the covering parameters and the absorber size. Bounds for these inputs in terms of the
clique size are still needed to obtain an explicit threshold for Wilson's theorem.

## Main statements

* `absorber_lt_mul_and_le_floor_of_le_max`: explicit size conditions for placing the absorber and
  starting the nested cliques.
-/

public section

namespace SimpleGraph

/-- Explicit size conditions for placing the absorber and starting the nested cliques. -/
lemma absorber_lt_mul_and_le_floor_of_le_max {τ ε : ℚ} (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hε : 0 < ε) (a m₀ : ℕ) {n : ℕ}
    (hn : max (⌊(a : ℚ) / (1 - τ)⌋₊ + 1)
      (max (⌊(a : ℚ) / ε⌋₊ + 1) ⌈(m₀ : ℚ) / τ⌉₊) ≤ n) :
    (a : ℚ) < (1 - τ) * n ∧ (a : ℚ) < ε * n ∧ m₀ ≤ ⌊τ * n⌋₊ := by
  obtain ⟨ha, hεa, hm⟩ := (max_le_iff.mp hn).imp_right max_le_iff.mp
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm, ← div_lt_iff₀ (sub_pos.mpr hτ₁)]
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast ha)
  · rw [mul_comm, ← div_lt_iff₀ hε]
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hεa)
  · apply Nat.le_floor
    rw [mul_comm, ← div_le_iff₀ hτ]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hm)

end SimpleGraph
