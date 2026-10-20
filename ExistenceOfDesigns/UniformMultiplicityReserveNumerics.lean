/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformReserveNumerics

/-! # Reserve budgets for repeated demands and forbidden blocks -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter

lemma exists_multiplicity_reserve_covering_tolerance (r k ℓ C : ℕ) (hrk : r < k)
    (p : ℝ) (hp : 0 < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d : ℕ, (d : ℝ) ≤ η * n →
        (((2 * k.choose r - 3) * (ℓ * (2 ^ r * d * n ^ (k - r - 1))) : ℕ) : ℝ) + C <
          ((n - r).choose (k - r) : ℝ) * p / 2 := by
  obtain ⟨η₀, hη₀, htol⟩ := exists_reserve_covering_tolerance r k hrk (p / 2) (half_pos hp)
  let η : ℝ := η₀ / ((ℓ : ℝ) + 1)
  have hη : 0 < η := div_pos hη₀ (by positivity)
  have hscale : (ℓ : ℝ) * η ≤ η₀ := by
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)).mpr
    nlinarith
  refine ⟨η, hη, ?_⟩
  filter_upwards [htol,
    (ExistenceOfDesigns.tendsto_shifted_choose_atTop r (k - r) (by omega)).eventually_gt_atTop
      (4 * (C : ℝ) / p)] with n hn hlarge
  intro d hd
  have hscaled : ((ℓ * d : ℕ) : ℝ) ≤ η₀ * n := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg ℓ)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n))
  have hload := hn (ℓ * d) hscaled
  have hload' : (((2 * k.choose r - 3) * (ℓ * (2 ^ r * d * n ^ (k - r - 1))) : ℕ) : ℝ) <
      ((n - r).choose (k - r) : ℝ) * p / 4 := by
    convert hload using 1 <;> push_cast <;> ring
  have hconstant : (C : ℝ) < ((n - r).choose (k - r) : ℝ) * p / 4 := by
    have hh := (div_lt_iff₀ hp).mp hlarge
    linarith
  linarith

end ExistenceOfDesigns.Uniform
