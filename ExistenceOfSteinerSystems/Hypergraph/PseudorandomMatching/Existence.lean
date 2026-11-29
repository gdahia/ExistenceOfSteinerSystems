/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.Hypergraph.Nibble.Marginal
import ExistenceOfSteinerSystems.Hypergraph.PseudorandomMatching.LargeDegree
import ExistenceOfSteinerSystems.Real.Asymptotics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

/-!
# Pseudorandom hypergraph matchings

Let `0 < δ < 1`, `2 ≤ r`, `ε = δ / (50 * r ^ 2)` and `Real.exp (2 ^ 24 * r ^ 4 / δ ^ 2) ≤ Δ`.
Every `r`-uniform hypergraph `H` with degrees at most `Δ`, codegrees at most `Δ ^ (1 - δ)` and at
most `Real.exp (Δ ^ (ε ^ 2))` edges has a matching `M` such that
`|weight w M - weight w H / Δ| ≤ Δ ^ (-ε) * (weight w H / Δ)` for each of at most
`Real.exp (Δ ^ (ε ^ 2))` nonnegative weight functions `w` with
`w e * Δ ^ (1 + δ) ≤ weight w H` for every edge `e` of `H`. This is Theorem 1.2 of Ehard, Glock
and Joos, with an explicit degree threshold.

The weight functions form an indexed family over a finite type, and they only need to be
nonnegative on the edges of `H`.

Adapted from `PseudorandomLib/Theorem12.lean` in Juan Pablo Traverso Gianini's formalization of
Ehard, Glock and Joos, *Pseudorandom hypergraph matchings*, commit
`3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f` (Apache-2.0):
https://github.com/jtraverso/pseudorandom-hypergraph-matchings/tree/3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f

## Main statements

* `Pseudorandom.exists_pseudorandom_matching`: Theorem 1.2 of Ehard, Glock and Joos, for
  `Real.exp (2 ^ 24 * r ^ 4 / δ ^ 2) ≤ Δ`.
-/

public section

namespace Pseudorandom

open Finset

/-- The degree threshold of `matchingFacts_of_exp_le` for `ε = δ / (50 * r ^ 2)` is at most
`2 ^ 24 * r ^ 4 / δ ^ 2`. -/
private lemma matching_threshold_le {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 2 ≤ r) :
    8 / (δ / (50 * r ^ 2)) ^ 2 + 2 ^ 16 * r ^ 2 / (δ / (50 * r ^ 2)) ≤
      2 ^ 24 * r ^ 4 / δ ^ 2 := by
  have e1 : 8 / (δ / (50 * r ^ 2)) ^ 2 = 20000 * r ^ 4 / δ ^ 2 := by field_simp; ring
  have e2 : 2 ^ 16 * r ^ 2 / (δ / (50 * r ^ 2)) = 3276800 * r ^ 4 * δ / δ ^ 2 := by
    field_simp; ring
  rw [e1, e2, ← add_div]
  gcongr
  nlinarith [pow_pos (by linarith : (0 : ℝ) < r) 4]

/-- Twice the nibble threshold for `ρ = 3 / (20 * r)` and slack `1 / 4` is at most `Δ ^ a`, where
`a = 10 * r * (δ / (50 * r ^ 2))`. -/
private lemma two_mul_nibble_threshold_le {δ r Δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 2 ≤ r)
    (hΔ : Real.exp (2 ^ 24 * r ^ 4 / δ ^ 2) ≤ Δ) :
    2 * Real.exp (16 * r / (3 / (20 * r) * (1 / 4) ^ 2)) ≤ Δ ^ (10 * r * (δ / (50 * r ^ 2))) := by
  have e1 : 16 * r / (3 / (20 * r) * (1 / 4) ^ 2) = 5120 * r ^ 2 / 3 := by field_simp; ring
  have e2 : 10 * r * (δ / (50 * r ^ 2)) = δ / (5 * r) := by field_simp; ring
  rw [e1, e2]
  grw [← exp_le_rpow (x := 5120 * r ^ 2 / 3 + 1) (by positivity)
    ((Real.exp_le_exp.2 ?_).trans hΔ), Real.exp_add, mul_comm]
  · gcongr
    linarith [Real.add_one_le_exp 1]
  · rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (5120 * r ^ 2 / 3 + 1) * (5 * r) ≤ 2 ^ 14 * r ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg δ), pow_pos (by linarith : (0 : ℝ) < r) 3,
      mul_pos hδ0 (pow_pos (by linarith : (0 : ℝ) < r) 3)]

/-- **Pseudorandom hypergraph matchings** (Ehard, Glock and Joos, Theorem 1.2). -/
theorem exists_pseudorandom_matching (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : ℕ) (hr : 2 ≤ r)
    {Δ : ℝ} (hΔ : Real.exp (2 ^ 24 * r ^ 4 / δ ^ 2) ≤ Δ) (V : Type) [Finite V] [DecidableEq V]
    (H : Finset (Finset V)) (huni : IsUniform H r) (hdeg : ∀ v, degree H v ≤ Δ)
    (hcod : ∀ u v, u ≠ v → codegree H u v ≤ Δ ^ (1 - δ))
    (hcard : H.card ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2))) (ι : Type) [Fintype ι]
    (W : ι → Finset V → ℝ) (hW0 : ∀ k, ∀ e ∈ H, 0 ≤ W k e)
    (hι : Fintype.card ι ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2))) :
    ∃ M ⊆ H, IsMatching M ∧
      ∀ k, (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) →
        |weight (W k) M - weight (W k) H / Δ| ≤
          Δ ^ (-(δ / (50 * r ^ 2))) * (weight (W k) H / Δ) := by
  set ε : ℝ := δ / (50 * r ^ 2) with hεdef
  have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < r := by linarith
  have hεδ : ε * (50 * r ^ 2) = δ := by rw [hεdef]; field_simp
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 / 2 := by nlinarith
  set a : ℝ := 10 * r * ε with ha
  set b : ℝ := 2 * a + 3 * ε with hb
  set ρ : ℝ := 3 / (20 * r) with hρ
  set σ : ℝ := 3 * ε / (20 * r) with hσ
  have ha0 : 0 < a := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hσ0 : 0 ≤ σ := by positivity
  have haρ : a * ρ = 3 / 2 * ε := by rw [ha, hρ]; field_simp; ring
  have haσ : a * σ = 3 / 2 * ε ^ 2 := by rw [ha, hσ]; field_simp; ring
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr2 : ((2 * r : ℕ) : ℝ) = 2 * r := by push_cast; ring
  have hsum : (2 * r + 4) * ρ + ρ + σ + 1 / 4 ≤ 1 := by
    have : (2 * r + 4) * ρ + ρ + σ = (6 * r + 15 + 3 * ε) / (20 * r) := by
      rw [hρ, hσ]; field_simp; ring
    rw [this, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith
  have hr2' : (20 * r + 3 : ℝ) ≤ 50 * r ^ 2 := by nlinarith
  have hb1 : b ≤ 1 := by
    calc b = (20 * r + 3) * ε := by rw [hb, ha]; ring
      _ ≤ 50 * r ^ 2 * ε := mul_le_mul_of_nonneg_right hr2' hε.le
      _ = δ := by rw [← hεδ]; ring
      _ ≤ 1 := hδ1.le
  have ha5 : 5 * ε ≤ a := by
    have := mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ 10 * r) hε.le
    rw [ha]; linarith
  have hδa : a + 4 * ε ≤ δ := by
    have h1 : (10 * r + 4 : ℝ) ≤ 50 * r ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hε.le
    rw [ha, ← hεδ]; linarith
  have e2 : b * ((r - 1 : ℕ) : ℝ) + ε ≤ 1 - a := by
    rw [hr1, hb, ha]
    nlinarith [mul_pos hε hR0, mul_pos (mul_pos hε hR0) hR0]
  have e3 : b * ((r - 1 : ℕ) : ℝ) + a ≤ δ := by
    rw [hr1, hb, ha, ← hεδ]
    nlinarith [mul_pos hε hR0, mul_pos (mul_pos hε hR0) hR0]
  have e5 : b * ((2 * r : ℕ) : ℝ) + 6 * ε ≤ δ := by
    rw [hr2, hb, ha, ← hεδ]
    nlinarith [mul_pos hε hR0, mul_pos (mul_pos hε hR0) hR0]
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; linarith
  have F := matchingFacts_of_exp_le hr hε hε1 ha0 e2 e3 e5 (by rw [haρ]; linarith)
    (by rw [haσ]; linarith) (by rw [haρ]; linarith) hρ1 hρ1
    (by rw [hσ, div_le_one (by positivity)]; linarith)
    ((Real.exp_le_exp.2 (matching_threshold_le hδ0 hδ1 hR)).trans hΔ)
    (two_mul_nibble_threshold_le hδ0 hδ1 hR hΔ)
  exact exists_matching_of_matchingFacts r hr δ ε a b ρ ρ σ _ hε ha0 rfl hb1 ha5 hδa hρ0.le
    hρ0.le hσ0 (fun D hD V _ _ H => Nibble.nibble_marginal r hr hρ0 hρ0.le hσ0 (by norm_num)
      hsum hD V H) Δ F V H huni hdeg hcod hcard ι W hW0 hι

end Pseudorandom
