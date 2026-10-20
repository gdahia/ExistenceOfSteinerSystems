/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPlacementPermutations

/-! # Power estimates for local permutation placement probabilities -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform

lemma choose_ratio_le_power (C N j : ℕ) (hN : 0 < N) (hj : 2 * j ≤ N) :
    (C.choose j : ℝ) / N.choose j ≤ (2 * (C : ℝ) / N) ^ j := by
  have hfact : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have ha : (0 : ℝ) < (N + 1 - j : ℕ) := by
    exact_mod_cast (show 0 < N + 1 - j by omega)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hchoose : (0 : ℝ) < N.choose j := by
    exact_mod_cast Nat.choose_pos (show j ≤ N by omega)
  have hupper : (C.choose j : ℝ) ≤ (C : ℝ) ^ j / j.factorial :=
    Nat.choose_le_pow_div j C
  have hlower : ((N + 1 - j : ℕ) : ℝ) ^ j / j.factorial ≤ (N.choose j : ℝ) :=
    Nat.pow_le_choose j N
  have hhalf : (N : ℝ) ≤ 2 * ((N + 1 - j : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 2 * (N + 1 - j) by omega)
  calc
    _ ≤ ((C : ℝ) ^ j / j.factorial) /
        (((N + 1 - j : ℕ) : ℝ) ^ j / j.factorial) := by
      apply div_le_div₀ (by positivity) hupper (by positivity) hlower
    _ = ((C : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ j := by
      rw [div_div_div_cancel_right₀ (ne_of_gt hfact), div_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_iff₀ ha hN').mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) C]

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem perm_pattern_probability_le_power (s : Finset α) (H : Finset (Finset α))
    (C : ℕ) (hC : ∀ b ∈ H, b.card ≤ C)
    (hN : 0 < Fintype.card α) (hs : 2 * s.card ≤ Fintype.card α) :
    (((univ : Finset (Equiv.Perm α)).filter
      (fun σ => ∃ b ∈ H, s ⊆ b.map σ.toEmbedding)).card : ℝ) /
        Fintype.card (Equiv.Perm α) ≤
      H.card * (2 * (C : ℝ) / Fintype.card α) ^ s.card := by
  calc
    _ ≤ ((H.card * C.choose s.card : ℕ) : ℝ) /
        (Fintype.card α).choose s.card := perm_pattern_probability_le s H C hC
    _ = (H.card : ℝ) * ((C.choose s.card : ℝ) /
        (Fintype.card α).choose s.card) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (choose_ratio_le_power C (Fintype.card α) s.card hN hs) (Nat.cast_nonneg _)

end ExistenceOfDesigns.Uniform
