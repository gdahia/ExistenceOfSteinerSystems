/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.RegularityBoostAsymptotics

/-! # Asymptotic bounds for uniform clique regularization -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter Asymptotics
open scoped Topology

lemma eventually_boost_codegree (t k : ℕ) (ht : 0 < t) (hk : 0 < k) (r s : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(k + t) * (2 / (((n - t).choose k : ℝ)*r)) * s *
        ((n - (t+1)).choose (k - 1) : ℝ) ≤
          ((n : ℝ)^(k + t))^(1 - 1/(2*((k : ℝ)+(t : ℝ)))) := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hδ : ((k : ℝ)+(t : ℝ)) * (1/(2*((k : ℝ)+(t : ℝ)))) = 1/2 := by
    field_simp
  have he : ((k + t : ℕ) : ℝ) + (k - 1 : ℕ) - k <
      ((k + t : ℕ) : ℝ)*(1-1/(2*((k : ℝ)+(t : ℝ)))) := by
    push_cast
    rw [hk1]
    nlinarith
  filter_upwards [eventually_scaled_pow_choose_div_choose_le (k + t) (t+1) (k - 1) t k
    (2*s/r) (((k + t : ℕ) : ℝ)*(1-1/(2*((k : ℝ)+(t : ℝ))))) he] with n hn
  rw [Real.rpow_natCast_mul (Nat.cast_nonneg n)] at hn
  convert hn using 1; ring

lemma eventually_boost_size (t k : ℕ) (ht : 0 < t) (r s a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^(k + t) * (2 / (((n - t).choose k : ℝ)*r)) * s *
        (n.choose (k + t) : ℝ) ≤ Real.exp (((n : ℝ)^(k + t))^(a^2)) ∧
      (n : ℝ)^(t - 1) ≤ Real.exp (((n : ℝ)^(k + t))^(a^2)) := by
  have he : ((k + t : ℕ) : ℝ) + (k + t : ℕ) - k < ((k+2*t+1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hq : 0 < ((k + t : ℕ) : ℝ)*(a^2) := by positivity
  filter_upwards [eventually_scaled_pow_choose_div_choose_le (k + t) 0 (k + t) t k
    (2*s/r) ((k+2*t+1 : ℕ) : ℝ) he,
    eventually_pow_le_exp_nat_rpow (k+2*t+1) hq,
    eventually_pow_le_exp_nat_rpow (t - 1) hq] with n hn hexp hexp1
  rw [Real.rpow_natCast_mul (Nat.cast_nonneg n)] at hexp hexp1
  constructor
  · apply le_trans _ hexp
    simpa only [Nat.sub_zero, Real.rpow_natCast] using
      (show (n : ℝ)^(k + t) * (2 / (((n - t).choose k : ℝ)*r)) * s *
        ((n - 0).choose (k + t) : ℝ) ≤ (n : ℝ)^((k+2*t+1 : ℕ) : ℝ) by
        convert hn using 1; ring)
  · simpa only [pow_one] using hexp1

lemma tendsto_boost_rounding_error (t k : ℕ) (ht : 0 < t) (r : ℝ) :
    Tendsto (fun n : ℕ => r * ((n - t).choose k : ℝ) / (n : ℝ)^(k + t)) atTop (𝓝 0) := by
  have h := (isTheta_shifted_choose t k).trans_isLittleO
    (show (fun n : ℕ => (n : ℝ)^k) =o[atTop] (fun n : ℕ => (n : ℝ)^(k + t)) by
      simpa only [Real.rpow_natCast] using
        (isLittleO_nat_rpow (p := (k : ℝ)) (q := ((k + t : ℕ) : ℝ)) (by
          have htR : (0 : ℝ) < t := by exact_mod_cast ht
          push_cast
          linarith)))
  exact (h.const_mul_left r).tendsto_div_nhds_zero

lemma eventually_boost_vertex_mass (t k : ℕ) (ht : 0 < t) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (r + 1) * ((n : ℝ)^(k + t))^(1/(2*((k : ℝ)+(t : ℝ)))) ≤ (n : ℝ)/4 := by
  have hδ : ((k + t : ℕ) : ℝ) * (1/(2*((k : ℝ)+(t : ℝ)))) = 1/2 := by
    push_cast
    field_simp
  have h := ((isLittleO_nat_rpow (p := (1/2 : ℝ)) (q := 1) (by norm_num)).const_mul_left
    (4*(r + 1))).eventuallyLE
  filter_upwards [h] with n hn
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), hδ]
  have hn' : 4*(r + 1)*(n : ℝ)^(1/2 : ℝ) ≤ (n : ℝ) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hn
  linarith

/-- All numerical hypotheses for the repeated-template matching hold eventually. -/
theorem eventually_regularity_boost_bounds (t k : ℕ) (ht : 0 < t) (hk : 0 < k)
    (Δ₀ η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let r : ℝ := k.choose t
      let s : ℝ := (k + t).choose t
      let δ : ℝ := 1/(2*((k : ℝ)+(t : ℝ)))
      let a : ℝ := δ/(50*(r + 1)^2)
      let Δ : ℝ := (n : ℝ)^(k + t)
      let D : ℝ := (n - t).choose k
      let C : ℝ := (n - (t+1)).choose (k - 1)
      1 ≤ Δ ∧ Δ₀ ≤ Δ ∧ 0 < D ∧ r*D/Δ ≤ 1/2 ∧
      Δ*(2/(D*r))*s*C ≤ Δ^(1-δ) ∧
      Δ*(2/(D*r))*s*(n.choose (k + t) : ℝ) ≤ Real.exp (Δ^(a^2)) ∧
      (n : ℝ)^(t - 1) ≤ Real.exp (Δ^(a^2)) ∧
      (r + 1)*Δ^δ ≤ (n : ℝ)/4 ∧ r*D/Δ + Δ^(-a) ≤ η := by
  let r : ℝ := k.choose t
  let s : ℝ := (k + t).choose t
  let δ : ℝ := 1/(2*((k : ℝ)+(t : ℝ)))
  let a : ℝ := δ/(50*(r + 1)^2)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have ha : 0 < a := by dsimp [a, δ]; positivity
  have hΔ : Tendsto (fun n : ℕ => (n : ℝ)^(k + t)) atTop atTop :=
    (tendsto_pow_atTop (by omega : k + t ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hround := tendsto_boost_rounding_error t k ht r
  have herror := hround.add ((tendsto_rpow_neg_atTop ha).comp hΔ)
  simp only [zero_add] at herror
  filter_upwards [hΔ.eventually_ge_atTop 1, hΔ.eventually_ge_atTop Δ₀,
    (tendsto_shifted_choose_atTop t k (by omega)).eventually_gt_atTop 0,
    hround.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    eventually_boost_codegree t k ht hk r s, eventually_boost_size t k ht r s a ha,
    eventually_boost_vertex_mass t k ht r, herror.eventually (gt_mem_nhds hη)]
    with n h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4.le, h5, h6.1, h6.2, h7, h8.le⟩

end ExistenceOfDesigns.Uniform
