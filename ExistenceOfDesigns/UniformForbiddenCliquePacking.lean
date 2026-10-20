/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformForbiddenCliqueMatching
public import ExistenceOfDesigns.UniformForbiddenCliqueAsymptotics
public import ExistenceOfDesigns.UniformForbiddenTemplateWeights
public import ExistenceOfDesigns.UniformForbiddenCliqueInterface

/-! # Robust approximate clique packings avoiding prescribed blocks -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- A fixed deleted-edge tolerance permits arbitrarily accurate local packing,
even after excluding a block family with bounded incidence at each `r`-edge. -/
theorem has_forbidden_robust_clique_packings (r k : ℕ) (hr : 2 ≤ r) (hk : r < k)
    (C : ℕ) : HasForbiddenRobustCliquePackings r k C := by
  obtain ⟨ε, hε, hεquarter, hboost⟩ := exists_fractional_clique_boost r k (by omega) hk.le
  refine ⟨ε, hε, ?_⟩
  intro η hη
  let δ : ℝ := 1 / (2 * ((k : ℝ) + (r : ℝ)))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    apply (div_lt_one (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + (r : ℝ)))).mpr
    have hkR := Nat.cast_nonneg (α := ℝ) k
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  obtain ⟨Δ₀, hmatching⟩ :=
    exists_cliquePacking_of_fractional_boost_slack δ hδ0 hδ1 r k (by omega) hk.le
  filter_upwards [eventually_forbidden_boost_bounds r k C (by omega) hk Δ₀ η hη,
    eventually_ge_atTop (max (2 * (k + r)) (4 * r))] with n hbounds hn
  obtain ⟨hΔ1, hΔ, hD, hζ, hround, hcode, hsize, hnsize, hmass, herr⟩ := hbounds
  have hnk : 2 * (k + r) ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 * r ≤ n := (le_max_right _ _).trans hn
  intro F hF hdeg Z hZ
  obtain ⟨w, hw, hmax, hexact⟩ := hboost n hnk (by omega) F hF hdeg
  let w' := forbiddenTemplateWeight Z w
  let W : ℝ := 2 / (((n - r).choose k : ℝ) * (k.choose r : ℝ))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hw' : ∀ i, 0 ≤ w' i ∧ w' i ≤ W := by
    intro i
    have hh := forbiddenTemplateWeight_bounds Z w (fun i => (hw i).1) i
    exact ⟨hh.1, hh.2.trans (hw i).2⟩
  have hmax' : ∀ e, (∑ i, if e ∈ templateLabel r (cliqueTemplates univ r k F) i
      then w' i else 0) ≤ 1 := by
    intro e
    apply le_trans _ (hmax e)
    apply sum_le_sum
    intro i _
    split_ifs
    · exact (forbiddenTemplateWeight_bounds Z w (fun i => (hw i).1) i).2
    · exact le_rfl
  have hnear : ∀ e ∈ univ.powersetCard r \ F,
      1 - (C : ℝ) * (n : ℝ) ^ r * W ≤ ∑ i,
        if e ∈ templateLabel r (cliqueTemplates univ r k F) i then w' i else 0 := by
    intro e he
    exact forbiddenTemplate_incidence_lower Z w hW (fun i => (hw i).2) e C
      (hZ e (mem_powersetCard.mp (mem_sdiff.mp he).1).2) (hexact e he)
  have hdeg' : HasCodegreeBound r F ((n : ℝ) / 4) := by
    intro s hs
    calc
      _ ≤ ε * n := hdeg s hs
      _ ≤ (1 / 4 : ℝ) * n := mul_le_mul_of_nonneg_right hεquarter (Nat.cast_nonneg n)
      _ = _ := by ring
  obtain ⟨P, B, hP, hB, hBZ, hleave⟩ :=
    hmatching n hn4 ((n : ℝ) ^ (k + r)) ((C : ℝ) * (n : ℝ) ^ r * W)
      hΔ hΔ1 hζ hD hround hcode hsize hnsize hmass F hF hdeg' w' hw' hmax' hnear
      Z (fun i hi => forbiddenTemplateWeight_pos hi)
  refine ⟨P, B, hP, hB, hBZ, ?_⟩
  intro s hs
  exact (hleave s hs).trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg n))

end ExistenceOfDesigns.Uniform
