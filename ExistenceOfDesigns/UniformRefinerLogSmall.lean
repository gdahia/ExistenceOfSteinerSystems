/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLogBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic multiplicity errors are negligible compared with the order -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter Asymptotics

lemma eventually_refinerLogBudget_le (C L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (refinerLogBudget C L n : ℝ) ≤ ε * n := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hsmall : (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ L) =o[atTop]
      (fun n : ℕ => (n : ℝ) + 1) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop (L : ℝ) (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hlim
  let A : ℝ := (C : ℝ) * 2 ^ L + C + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let δ : ℝ := ε / (4 * A)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log ((n : ℝ) + 1) :=
    (Real.tendsto_log_atTop.comp hlim).eventually_ge_atTop 1
  have hnlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.def hδ, hlog, eventually_ge_atTop 1,
    hnlim.eventually_ge_atTop (1 / δ)] with n hn hlog hn1 hnδ
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hδn : 1 ≤ δ * n := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hnδ
  have hlnonneg : 0 ≤ Real.log ((n : ℝ) + 1) := by linarith
  have hpower : (1 + Real.log ((n : ℝ) + 1)) ^ L ≤
      2 ^ L * Real.log ((n : ℝ) + 1) ^ L := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hsmall' : Real.log ((n : ℝ) + 1) ^ L ≤ δ * ((n : ℝ) + 1) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlnonneg _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)] using hn
  have hceil : (⌈(1 + Real.log ((n : ℝ) + 1)) ^ L⌉₊ : ℝ) ≤
      (1 + Real.log ((n : ℝ) + 1)) ^ L + 1 :=
    (Nat.ceil_lt_add_one (pow_nonneg (by positivity) _)).le
  have hbudget : (refinerLogBudget C L n : ℝ) ≤ (C : ℝ) *
      (2 ^ L * (δ * ((n : ℝ) + 1)) + 1) := by
    unfold refinerLogBudget
    push_cast
    have ht := hpower.trans (mul_le_mul_of_nonneg_left hsmall' (by positivity : (0 : ℝ) ≤ 2 ^ L))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hδeq : 4 * A * δ = ε := by dsimp [δ]; field_simp
  have hC : (C : ℝ) ≤ A := by dsimp [A]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) L]
  have hCL : (C : ℝ) * 2 ^ L ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) C]
  nlinarith [mul_le_mul_of_nonneg_left hδn (Nat.cast_nonneg C),
    mul_le_mul_of_nonneg_right hC (mul_nonneg hδ.le hnnonneg),
    mul_le_mul_of_nonneg_right hCL (mul_nonneg hδ.le hnnonneg)]

end ExistenceOfDesigns.Uniform
