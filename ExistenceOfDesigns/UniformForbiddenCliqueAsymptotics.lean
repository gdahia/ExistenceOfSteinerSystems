/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRegularityAsymptotics

/-! # Vanishing fractional weight lost to bounded-incidence forbidden blocks -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter Asymptotics
open scoped Topology

lemma tendsto_forbidden_template_error (r k : ℕ) (hk : r < k) (C R : ℝ) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ r * (2 / (((n - r).choose k : ℝ) * R))) atTop (𝓝 0) := by
  have hlittle : (fun n : ℕ => (n : ℝ) ^ r) =o[atTop]
      (fun n : ℕ => ((n - r).choose k : ℝ)) := by
    apply (show (fun n : ℕ => (n : ℝ) ^ r) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ k) from ?_).trans_isTheta
      (isTheta_shifted_choose r k).symm
    simpa only [Real.rpow_natCast] using
      (isLittleO_nat_rpow (p := (r : ℝ)) (q := (k : ℝ)) (by exact_mod_cast hk))
  have hh := hlittle.tendsto_div_nhds_zero.const_mul (2 * C / R)
  simp only [mul_zero] at hh
  convert hh using 1
  funext n
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The original rounding error and the forbidden-block loss can be made
simultaneously small, with a fixed positive deleted-edge tolerance. -/
theorem eventually_forbidden_boost_bounds (r k C : ℕ) (hr : 0 < r) (hk : r < k)
    (Δ₀ η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℝ := k.choose r
      let A : ℝ := (k + r).choose r
      let δ : ℝ := 1 / (2 * ((k : ℝ) + (r : ℝ)))
      let a : ℝ := δ / (50 * (R + 1) ^ 2)
      let Δ : ℝ := (n : ℝ) ^ (k + r)
      let D : ℝ := (n - r).choose k
      let ζ : ℝ := C * (n : ℝ) ^ r * (2 / (D * R))
      1 ≤ Δ ∧ Δ₀ ≤ Δ ∧ 0 < D ∧ 0 ≤ ζ ∧ ζ + R * D / Δ ≤ 1 / 2 ∧
      Δ * (2 / (D * R)) * A * ((n - (r + 1)).choose (k - 1) : ℝ) ≤ Δ ^ (1 - δ) ∧
      Δ * (2 / (D * R)) * A * (n.choose (k + r) : ℝ) ≤ Real.exp (Δ ^ (a ^ 2)) ∧
      (n : ℝ) ^ (r - 1) ≤ Real.exp (Δ ^ (a ^ 2)) ∧
      (R + 1) * Δ ^ δ ≤ (n : ℝ) / 4 ∧ ζ + R * D / Δ + Δ ^ (-a) ≤ η := by
  let η' : ℝ := min (η / 2) (1 / 4)
  have hη' : 0 < η' := lt_min (half_pos hη) (by norm_num)
  have hsmall := (tendsto_forbidden_template_error r k hk (C : ℝ) (k.choose r : ℝ)).eventually
    (gt_mem_nhds hη')
  filter_upwards [eventually_regularity_boost_bounds r k hr (by omega) Δ₀ η' hη', hsmall]
    with n hn hζsmall
  dsimp only at hn ⊢
  obtain ⟨hΔ1, hΔ, hD, _, hcode, hsize, hnsize, hmass, herr⟩ := hn
  refine ⟨hΔ1, hΔ, hD, by positivity, ?_, hcode, hsize, hnsize, hmass, ?_⟩
  · have hp := Real.rpow_nonneg (show 0 ≤ (n : ℝ) ^ (k + r) by positivity)
      (-(1 / (2 * ((k : ℝ) + (r : ℝ))) / (50 * ((k.choose r : ℝ) + 1) ^ 2)))
    have hquarter : η' ≤ 1 / 4 := min_le_right _ _
    linarith
  · have hhalf : η' ≤ η / 2 := min_le_left _ _
    linarith

end ExistenceOfDesigns.Uniform
