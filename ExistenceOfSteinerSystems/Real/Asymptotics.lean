/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma

/-!
# Explicit inequalities between real powers and logarithms

Each statement says that an inequality between real powers of `D` and its logarithm holds as soon
as `D` is at least an explicit exponential. They are used to choose the degree thresholds of the
nibble and of the pseudorandom matching theorem.

Adapted from `PseudorandomLib/Asymptotics.lean` in Juan Pablo Traverso Gianini's formalization of
Ehard, Glock and Joos, *Pseudorandom hypergraph matchings*, commit
`3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f` (Apache-2.0):
https://github.com/jtraverso/pseudorandom-hypergraph-matchings/tree/3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f

## Main statements

* `Pseudorandom.exp_le_rpow`: `Real.exp x ≤ D ^ c` for `Real.exp (x / c) ≤ D` and `0 < c`.
* `Pseudorandom.exp_mul_log_le_rpow`: `Real.exp x * Real.log D ≤ D ^ c` for
  `Real.exp (2 * x / c + 8 / c ^ 2) ≤ D`, `0 ≤ x` and `0 < c`.
* `Pseudorandom.rpow_le_mul_rpow`: `D ^ σ ≤ c * D ^ γ` for `Real.exp (-Real.log c / (γ - σ)) ≤ D`,
  `σ < γ` and `0 < c`.
-/

public section

namespace Pseudorandom

/-- `Real.exp x ≤ D ^ c` for `Real.exp (x / c) ≤ D` and `0 < c`. -/
lemma exp_le_rpow {x c D : ℝ} (hc : 0 < c) (hD : Real.exp (x / c) ≤ D) :
    Real.exp x ≤ D ^ c := by
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  rw [← Real.le_log_iff_exp_le hD0, div_le_iff₀ hc] at hD
  rwa [Real.rpow_def_of_pos hD0, Real.exp_le_exp]

/-- `Real.exp x * Real.log D ≤ D ^ c` for `Real.exp (2 * x / c + 8 / c ^ 2) ≤ D`, `0 ≤ x` and
`0 < c`. -/
lemma exp_mul_log_le_rpow {x c D : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hD : Real.exp (2 * x / c + 8 / c ^ 2) ≤ D) : Real.exp x * Real.log D ≤ D ^ c := by
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  rw [← Real.le_log_iff_exp_le hD0] at hD
  have h1 : 2 * x ≤ c * Real.log D := by
    rw [← div_le_iff₀' hc]; linarith [(by positivity : (0 : ℝ) ≤ 8 / c ^ 2)]
  have h2 : 8 ≤ c ^ 2 * Real.log D := by
    rw [← div_le_iff₀' (by positivity)]; linarith [(by positivity : (0 : ℝ) ≤ 2 * x / c)]
  have hL : 0 ≤ Real.log D := by nlinarith
  have h3 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c * Real.log D / 2)
  rw [Real.rpow_def_of_pos hD0,
    (by ring : Real.log D * c = c * Real.log D / 2 + c * Real.log D / 2), Real.exp_add]
  gcongr
  · linarith
  · nlinarith

/-- `D ^ σ ≤ c * D ^ γ` for `Real.exp (-Real.log c / (γ - σ)) ≤ D`, `σ < γ` and `0 < c`. -/
lemma rpow_le_mul_rpow {σ γ c D : ℝ} (hσγ : σ < γ) (hc : 0 < c)
    (hD : Real.exp (-Real.log c / (γ - σ)) ≤ D) : D ^ σ ≤ c * D ^ γ := by
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  have h := exp_le_rpow (sub_pos.mpr hσγ) hD
  rw [Real.exp_neg, Real.exp_log hc, inv_le_iff_one_le_mul₀ hc] at h
  rw [← sub_add_cancel γ σ, Real.rpow_add hD0]
  nlinarith [Real.rpow_pos_of_pos hD0 σ]

end Pseudorandom
