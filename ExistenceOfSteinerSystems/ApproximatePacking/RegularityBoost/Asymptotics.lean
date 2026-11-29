/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.ApproximatePacking.CliqueAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Lemma

/-!
# Asymptotic bounds for repeated clique templates

Polynomial degree and codegree bounds are negligible at the scales used to
round a fractional decomposition and apply weighted hypergraph matching.

## Main statements

* `eventually_regularity_boost_bounds`: the numerical hypotheses of the repeated-template matching
  hold eventually.
-/

public section

namespace ExistenceOfSteinerSystems

open Filter Asymptotics
open scoped Topology

private lemma isLittleO_pow_choose_div_choose (p a b d e : ℕ) (q : ℝ)
    (h : (p : ℝ) + b - e < q) :
    (fun n : ℕ => (n : ℝ)^p * ((n-a).choose b : ℝ) / ((n-d).choose e : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ)^q) := by
  have ht := ((isTheta_refl (fun n : ℕ => (n : ℝ)^p) atTop).mul
    (isTheta_shifted_choose a b)).div (isTheta_shifted_choose d e)
  have heq : (fun n : ℕ => (n : ℝ)^p * (n : ℝ)^b / (n : ℝ)^e)
      =ᶠ[atTop] (fun n : ℕ => (n : ℝ)^((p : ℝ)+b-e)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Real.rpow_sub hn0, Real.rpow_add hn0]
    simp only [Real.rpow_natCast]
  exact (ht.trans heq.isTheta).trans_isLittleO (isLittleO_nat_rpow h)

private lemma eventually_scaled_pow_choose_div_choose_le (p a b d e : ℕ) (c q : ℝ)
    (h : (p : ℝ) + b - e < q) :
    ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ)^p * ((n-a).choose b : ℝ) / ((n-d).choose e : ℝ)) ≤
        (n : ℝ)^q := by
  have hh := ((isLittleO_pow_choose_div_choose p a b d e q h).const_mul_left c).eventuallyLE
  filter_upwards [hh] with n hn
  apply (le_abs_self _).trans
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) q)] using hn

private lemma eventually_pow_le_exp_nat_rpow (p : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^p ≤ Real.exp ((n : ℝ)^q) := by
  have h := (((isLittleO_log_rpow_atTop hq).comp_tendsto
    tendsto_natCast_atTop_atTop).const_mul_left (p : ℝ)).eventuallyLE
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  simp only [Function.comp_def, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) hlogpos),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) q)] at hn
  calc
    (n : ℝ)^p = Real.exp ((p : ℝ) * Real.log n) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hnpos, Real.rpow_natCast]
    _ ≤ _ := Real.exp_le_exp.mpr hn

private lemma eventually_boost_codegree (k : ℕ) (hk : 3 ≤ k) (r s : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(k+2) * (2 / (((n-2).choose k : ℝ)*r)) * s *
        ((n-3).choose (k-1) : ℝ) ≤
          ((n : ℝ)^(k+2))^(1 - 1/(2*((k : ℝ)+2))) := by
  have hk1 : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hδ : ((k : ℝ)+2) * (1/(2*((k : ℝ)+2))) = 1/2 := by
    field_simp
  have he : ((k+2 : ℕ) : ℝ) + (k-1 : ℕ) - k <
      ((k+2 : ℕ) : ℝ)*(1-1/(2*((k : ℝ)+2))) := by
    push_cast
    rw [hk1]
    nlinarith
  filter_upwards [eventually_scaled_pow_choose_div_choose_le (k+2) 3 (k-1) 2 k
    (2*s/r) (((k+2 : ℕ) : ℝ)*(1-1/(2*((k : ℝ)+2)))) he] with n hn
  rw [Real.rpow_natCast_mul (Nat.cast_nonneg n)] at hn
  convert hn using 1; ring

private lemma eventually_boost_size (k : ℕ) (r s a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(k+2) * (2 / (((n-2).choose k : ℝ)*r)) * s *
        (n.choose (k+2) : ℝ) ≤ Real.exp (((n : ℝ)^(k+2))^(a^2)) ∧
      (n : ℝ) ≤ Real.exp (((n : ℝ)^(k+2))^(a^2)) := by
  have he : ((k+2 : ℕ) : ℝ) + (k+2 : ℕ) - k < ((k+5 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hq : 0 < ((k+2 : ℕ) : ℝ)*(a^2) := by positivity
  filter_upwards [eventually_scaled_pow_choose_div_choose_le (k+2) 0 (k+2) 2 k
    (2*s/r) ((k+5 : ℕ) : ℝ) he,
    eventually_pow_le_exp_nat_rpow (k+5) hq,
    eventually_pow_le_exp_nat_rpow 1 hq] with n hn hexp hexp1
  rw [Real.rpow_natCast_mul (Nat.cast_nonneg n)] at hexp hexp1
  constructor
  · apply le_trans _ hexp
    simpa only [Nat.sub_zero, Real.rpow_natCast] using
      (show (n : ℝ)^(k+2) * (2 / (((n-2).choose k : ℝ)*r)) * s *
        ((n-0).choose (k+2) : ℝ) ≤ (n : ℝ)^((k+5 : ℕ) : ℝ) by
        convert hn using 1; ring)
  · simpa only [pow_one] using hexp1

private lemma tendsto_boost_rounding_error (k : ℕ) (r : ℝ) :
    Tendsto (fun n : ℕ => r * ((n-2).choose k : ℝ) / (n : ℝ)^(k+2)) atTop (𝓝 0) := by
  have h := (isTheta_shifted_choose 2 k).trans_isLittleO
    (show (fun n : ℕ => (n : ℝ)^k) =o[atTop] (fun n : ℕ => (n : ℝ)^(k+2)) by
      simpa only [Real.rpow_natCast] using
        (isLittleO_nat_rpow (p := (k : ℝ)) (q := ((k+2 : ℕ) : ℝ)) (by push_cast; linarith)))
  exact (h.const_mul_left r).tendsto_div_nhds_zero

private lemma eventually_boost_vertex_mass (k : ℕ) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (r+1) * ((n : ℝ)^(k+2))^(1/(2*((k : ℝ)+2))) ≤ (n : ℝ)/4 := by
  have hδ : ((k+2 : ℕ) : ℝ) * (1/(2*((k : ℝ)+2))) = 1/2 := by
    push_cast
    field_simp
  have h := ((isLittleO_nat_rpow (p := (1/2 : ℝ)) (q := 1) (by norm_num)).const_mul_left
    (4*(r+1))).eventuallyLE
  filter_upwards [h] with n hn
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), hδ]
  have hn' : 4*(r+1)*(n : ℝ)^(1/2 : ℝ) ≤ (n : ℝ) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hn
  linarith

/-- All numerical hypotheses for the repeated-template matching hold eventually. -/
theorem eventually_regularity_boost_bounds (k : ℕ) (hk : 3 ≤ k)
    (Δ₀ η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let r : ℝ := k.choose 2
      let s : ℝ := (k+2).choose 2
      let δ : ℝ := 1/(2*((k : ℝ)+2))
      let a : ℝ := δ/(50*(r+1)^2)
      let Δ : ℝ := (n : ℝ)^(k+2)
      let D : ℝ := (n-2).choose k
      let C : ℝ := (n-3).choose (k-1)
      1 ≤ Δ ∧ Δ₀ ≤ Δ ∧ 0 < D ∧ r*D/Δ ≤ 1/2 ∧
      Δ*(2/(D*r))*s*C ≤ Δ^(1-δ) ∧
      Δ*(2/(D*r))*s*(n.choose (k+2) : ℝ) ≤ Real.exp (Δ^(a^2)) ∧
      (n : ℝ) ≤ Real.exp (Δ^(a^2)) ∧
      (r+1)*Δ^δ ≤ (n : ℝ)/4 ∧ r*D/Δ + Δ^(-a) ≤ η := by
  let r : ℝ := k.choose 2
  let s : ℝ := (k+2).choose 2
  let δ : ℝ := 1/(2*((k : ℝ)+2))
  let a : ℝ := δ/(50*(r+1)^2)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have ha : 0 < a := by dsimp [a, δ]; positivity
  have hΔ : Tendsto (fun n : ℕ => (n : ℝ)^(k+2)) atTop atTop :=
    (tendsto_pow_atTop (by omega : k+2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hround := tendsto_boost_rounding_error k r
  have herror := hround.add ((tendsto_rpow_neg_atTop ha).comp hΔ)
  simp only [zero_add] at herror
  filter_upwards [hΔ.eventually_ge_atTop 1, hΔ.eventually_ge_atTop Δ₀,
    (tendsto_shifted_choose_atTop 2 k (by omega)).eventually_gt_atTop 0,
    hround.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    eventually_boost_codegree k hk r s, eventually_boost_size k r s a ha,
    eventually_boost_vertex_mass k r, herror.eventually (gt_mem_nhds hη)]
    with n h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4.le, h5, h6.1, h6.2, h7, h8.le⟩

end ExistenceOfSteinerSystems
