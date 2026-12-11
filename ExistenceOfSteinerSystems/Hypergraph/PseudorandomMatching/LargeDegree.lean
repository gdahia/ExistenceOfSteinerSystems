/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.PseudorandomMatching.FixedDegree
import ExistenceOfSteinerSystems.Real.Asymptotics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

/-!
# The numerical conditions hold for large degree bounds

Adapted from `PseudorandomLib/Theorem12Facts.lean` in Juan Pablo Traverso Gianini's
formalization of Ehard, Glock and Joos, *Pseudorandom hypergraph matchings*, commit
`3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f` (Apache-2.0):
https://github.com/jtraverso/pseudorandom-hypergraph-matchings/tree/3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f

## Main statements

* `Pseudorandom.matchingFacts_of_exp_le`: the numerical conditions `MatchingFacts` hold for
  `Real.exp (8 / ε ^ 2 + 2 ^ 16 * r ^ 2 / ε) ≤ D` and `2 * D₀ ≤ D ^ a`.
-/

public section

namespace Pseudorandom

/-- `C * D ^ α ≤ D ^ β` for `C ≤ D ^ c`, `α + c ≤ β` and `1 ≤ D`. -/
private lemma mul_rpow_le_rpow {C D α β c : ℝ} (hD : 1 ≤ D) (hC : C ≤ D ^ c)
    (h : α + c ≤ β) : C * D ^ α ≤ D ^ β := by
  grw [hC, ← Real.rpow_add (by linarith),
    Real.rpow_le_rpow_of_exponent_le hD (by linarith : c + α ≤ β)]

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← mul_one (n : ℝ), Real.exp_natCast_mul]
  gcongr
  linarith [Real.add_one_le_exp 1]

private lemma two_rpow_le_two {x : ℝ} (hx : x ≤ 1) : (2 : ℝ) ^ x ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx

private lemma two_mul_rpow_pow {D : ℝ} (hD : 0 < D) (b : ℝ) (n : ℕ) :
    (2 * D ^ b) ^ n = 2 ^ n * D ^ (b * n) := by
  rw [mul_pow, ← Real.rpow_natCast (D ^ b), ← Real.rpow_mul hD.le]

private lemma rpow_div_two_rpow {D : ℝ} (hD : 0 < D) (a κ : ℝ) :
    (D ^ a / 2) ^ κ = D ^ (a * κ) / 2 ^ κ := by
  rw [Real.div_rpow (Real.rpow_pos_of_pos hD _).le (by norm_num), ← Real.rpow_mul hD.le]

/-- The numerical conditions hold for `Real.exp (8 / ε ^ 2 + 2 ^ 16 * r ^ 2 / ε) ≤ D` and
`2 * D₀ ≤ D ^ a`. -/
lemma matchingFacts_of_exp_le {r : ℕ} (hr : 2 ≤ r) {δ ε a b ρ κ σ D₀ D : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (ha : 0 < a) (e2 : b * ((r - 1 : ℕ) : ℝ) + ε ≤ 1 - a)
    (e3 : b * ((r - 1 : ℕ) : ℝ) + a ≤ δ) (e5 : b * ((2 * r : ℕ) : ℝ) + 6 * ε ≤ δ)
    (e8 : 3 * ε ≤ 2 * (a * κ)) (e9 : 3 * ε ^ 2 ≤ 2 * (a * σ)) (e10 : 3 * ε ≤ 2 * (a * ρ))
    (hρ : ρ ≤ 1) (hκ : κ ≤ 1) (hσ : σ ≤ 1) (hD : Real.exp (8 / ε ^ 2 + 2 ^ 16 * r ^ 2 / ε) ≤ D)
    (hD₀ : 2 * D₀ ≤ D ^ a) : MatchingFacts r δ ε a b ρ κ σ D₀ D := by
  have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 32 ≤ 8 / ε ^ 2 + 2 ^ 16 * r ^ 2 / ε := by
    have : 32 ≤ 8 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [(by positivity : (0 : ℝ) ≤ 2 ^ 16 * r ^ 2 / ε)]
  have hD1 : 1 ≤ D := (Real.one_le_exp (by linarith)).trans hD
  have hD0 : 0 < D := by linarith
  have hE : Real.exp (2 ^ 15 * r ^ 2) ≤ D ^ (ε / 2) := by
    refine exp_le_rpow (by positivity) ((Real.exp_le_exp.2 ?_).trans hD)
    rw [div_div_eq_mul_div, (by ring : 2 ^ 15 * (r : ℝ) ^ 2 * 2 = 2 ^ 16 * r ^ 2)]
    linarith [(by positivity : (0 : ℝ) ≤ 8 / ε ^ 2)]
  have hE1 : 2 ^ 15 * r ^ 2 + 1 ≤ D ^ (ε / 2) := (Real.add_one_le_exp _).trans hE
  have hK : ∀ {x : ℝ}, x ≤ 2 ^ 15 * r ^ 2 → Real.exp x ≤ D ^ (ε / 2) :=
    fun hx ↦ (Real.exp_le_exp.2 hx).trans hE
  have hεε : D ^ (ε / 2) ≤ D ^ ε := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have h16 : 16 ≤ D ^ (ε / 2) := by nlinarith
  have h2r : (2 : ℝ) ^ (2 * r) ≤ Real.exp (2 * r) := by exact_mod_cast two_pow_le_exp (2 * r)
  have h2r1 : 2 * (2 : ℝ) ^ (r - 1) ≤ 2 ^ (2 * r) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨by linarith [(Real.add_one_le_exp (8 / ε ^ 2 + 2 ^ 16 * r ^ 2 / ε)).trans hD], ?_, ?_,
    ?_, ?_, ?_, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [two_mul_rpow_pow hD0]
    refine mul_rpow_le_rpow (c := ε) hD1
      ((le_trans ?_ (hK (x := 2 * r) (by nlinarith))).trans hεε) (by linarith)
    grw [← h2r, ← h2r1]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (r - 1)]
  · rw [two_mul_rpow_pow hD0, mul_assoc (2 : ℝ), mul_assoc, ← Real.rpow_add hD0, ← mul_assoc]
    refine mul_rpow_le_rpow (c := ε / 2) hD1 (le_trans ?_ (hK (x := 2 * r) (by nlinarith)))
      (by linarith)
    grw [← h2r, h2r1]
  · rw [Real.rpow_neg hD0.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hD0 _)
      (by norm_num)]
    linarith [Real.rpow_le_rpow_of_exponent_le hD1 (by linarith : ε / 2 ≤ 2 * ε)]
  · rw [two_mul_rpow_pow hD0]
    calc 128 * (r + 1) * (2 ^ (2 * r) * D ^ (b * ((2 * r : ℕ) : ℝ))) * D ^ ε =
        128 * (r + 1) * 2 ^ (2 * r) * D ^ (b * ((2 * r : ℕ) : ℝ) + ε) := by
          rw [Real.rpow_add hD0]; ring
      _ ≤ _ := by
        refine mul_rpow_le_rpow (c := ε / 2) hD1
          (le_trans ?_ (hK (x := 7 + 3 * r) (by nlinarith))) (by linarith)
        rw [Real.exp_add, (by ring : 3 * (r : ℝ) = r + 2 * r), Real.exp_add, ← mul_assoc]
        gcongr ?_ * ?_ * ?_
        · exact_mod_cast two_pow_le_exp 7
        · linarith [Real.add_one_le_exp r]
  · have hlog : 0 ≤ Real.log D := Real.log_nonneg hD1
    have f6a : 512 * D ^ (ε ^ 2) ≤ D ^ ε :=
      mul_rpow_le_rpow (c := ε / 2) hD1 (by nlinarith) (by nlinarith)
    have f6b : 512 * Real.log (64 * r ^ 2) ≤ D ^ ε := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 64 * r ^ 2)
      linarith
    have f6c : 1024 * Real.log D ≤ D ^ ε := by
      grw [← exp_mul_log_le_rpow (x := 10) (by norm_num) hε ((Real.exp_le_exp.2 ?_).trans hD)]
      · gcongr
        exact_mod_cast two_pow_le_exp 10
      · linarith [div_le_div_of_nonneg_right (by nlinarith : (2 : ℝ) * 10 ≤ 2 ^ 16 * r ^ 2) hε.le]
    have hsum : Real.log (64 * r ^ 2) + 2 * Real.log D + (2 * D ^ (ε ^ 2) - D ^ ε / 64) < 0 := by
      linarith [Real.rpow_pos_of_pos hD0 ε]
    have hr0 : (0 : ℝ) < 64 * r ^ 2 := by positivity
    have : 64 * r ^ 2 * D ^ 2 * Real.exp (2 * D ^ (ε ^ 2) - D ^ ε / 64) =
        Real.exp (Real.log (64 * r ^ 2) + 2 * Real.log D + (2 * D ^ (ε ^ 2) - D ^ ε / 64)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hr0,
        (by rw [Real.log_pow]; norm_num : 2 * Real.log D = Real.log (D ^ 2)),
        Real.exp_log (by positivity)]
    rw [this]
    calc _ < Real.exp 0 := Real.exp_lt_exp.mpr hsum
      _ = 1 := Real.exp_zero
  · rw [rpow_div_two_rpow hD0, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_comm]
    exact mul_rpow_le_rpow (c := ε / 2) hD1 (by linarith [two_rpow_le_two hκ]) (by linarith)
  · rw [rpow_div_two_rpow hD0, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_comm]
    have hE2 : Real.exp 1 ≤ D ^ (ε ^ 2 / 2) := by
      refine exp_le_rpow (by positivity) ((Real.exp_le_exp.2 ?_).trans hD)
      rw [one_div_div]
      linarith [(by positivity : (0 : ℝ) ≤ 2 ^ 16 * r ^ 2 / ε),
        div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (by positivity : 0 ≤ ε ^ 2)]
    exact mul_rpow_le_rpow (c := ε ^ 2 / 2) hD1
      (by linarith [two_rpow_le_two hσ, Real.add_one_le_exp 1]) (by linarith)
  · have e : (D ^ a / 2) ^ (-ρ) = 2 ^ ρ * D ^ (-(a * ρ)) := by
      rw [rpow_div_two_rpow hD0, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
        mul_comm, mul_neg]
    have f10a : 4 * 2 ^ ρ * D ^ (-(a * ρ)) ≤ D ^ (-ε) :=
      mul_rpow_le_rpow (c := ε / 2) hD1 (by linarith [two_rpow_le_two hρ]) (by linarith)
    have f10b : 16 * D ^ (-(2 * ε)) ≤ D ^ (-ε) :=
      mul_rpow_le_rpow (c := ε / 2) hD1 h16 (by linarith)
    rw [e]
    linarith
  · have hεa : ε / 2 ≤ a := by linarith [mul_le_mul_of_nonneg_left hρ ha.le]
    linarith [Real.rpow_le_rpow_of_exponent_le hD1 hεa]

end Pseudorandom
