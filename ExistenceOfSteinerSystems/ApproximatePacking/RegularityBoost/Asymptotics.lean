/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma

/-!
# Explicit bounds for repeated clique templates

Polynomial degree and codegree bounds are negligible at the scale `n ^ (k + 2)` used to round a
fractional decomposition and apply weighted hypergraph matching. Every numerical hypothesis holds
from the explicit order `robustPackingThreshold k η` on. The exact ratio
`(n - 2) * (n - 3).choose (k - 1) = k * (n - 2).choose k` controls the codegrees, and the bound
`B * y ≤ Real.exp y` for `2 * B ≤ Real.exp (y / 2)` controls the number of templates.

## Main definitions

* `robustPackingThreshold`: the order from which robust clique packings with leftover tolerance `η`
  exist.

## Main statements

* `regularity_boost_bounds`: the numerical hypotheses of the repeated-template matching hold for
  `robustPackingThreshold k η ≤ n`.
* `robustPackingThreshold_le_exp`: `robustPackingThreshold k η` is at most
  `Real.exp (2 ^ 28 * k ^ 10 * (1 + Real.log (1 / η)))` for `0 < η ≤ 1`.
-/

public section

namespace ExistenceOfSteinerSystems

/-- The order from which robust clique packings with leftover tolerance `η` exist,
`max (Real.exp (2 ^ 28 * k ^ 10)) ((2 / η) ^ (100 * (k.choose 2 + 1) ^ 2))`. -/
noncomputable def robustPackingThreshold (k : ℕ) (η : ℝ) : ℝ :=
  max (Real.exp (2 ^ 28 * k ^ 10)) ((2 / η) ^ (100 * (k.choose 2 + 1) ^ 2))

private lemma choose_two_add_one_le_sq {k : ℕ} (hk : 2 ≤ k) : (k.choose 2 : ℝ) + 1 ≤ k ^ 2 := by
  have h := Nat.choose_le_pow_div (α := ℝ) 2 k
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  norm_num [Nat.factorial] at h
  nlinarith

private lemma choose_two_add_two_le {k : ℕ} (hk : 2 ≤ k) :
    ((k + 2).choose 2 : ℝ) ≤ 2 * k ^ 2 := by
  have h := Nat.choose_le_pow_div (α := ℝ) 2 (k + 2)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  norm_num [Nat.factorial] at h
  nlinarith

/-- `c * k ^ j ≤ x` for `2 ^ 28 * k ^ 10 ≤ x`, `c ≤ 2 ^ 28` and `j ≤ 10`. -/
private lemma mul_pow_le_of_le {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ 10) {c x : ℝ} (hc : c ≤ 2 ^ 28)
    (hx : 2 ^ 28 * k ^ 10 ≤ x) : c * k ^ j ≤ x :=
  (mul_le_mul hc (pow_le_pow_right₀ (by exact_mod_cast hk) hj) (by positivity)
    (by norm_num)).trans hx

private lemma add_six_le {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ 28 * k ^ 10 ≤ (n : ℝ)) : k + 6 ≤ n := by
  have h := mul_pow_le_of_le (j := 1) (c := 3) (by omega) (by norm_num) (by norm_num) hn
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [pow_one] at h
  exact_mod_cast (by linarith : (k : ℝ) + 6 ≤ n)

/-- `B * y ≤ Real.exp y` for `0 ≤ y` and `2 * B ≤ Real.exp (y / 2)`. -/
private lemma mul_le_exp_of_le_exp_half {B y : ℝ} (hy : 0 ≤ y)
    (hB : 2 * B ≤ Real.exp (y / 2)) : B * y ≤ Real.exp y := by
  have h := Real.add_one_le_exp (y / 2)
  have he : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [he]
  nlinarith [mul_nonneg (sub_nonneg.2 hB) hy,
    mul_nonneg (Real.exp_pos (y / 2)).le (by linarith : 0 ≤ Real.exp (y / 2) - y / 2)]

/-- `(2 * k + 5) * L ≤ Real.exp (L * c)` for `c' * c = 1`, `c' ≤ 2 * 10 ^ 4 * k ^ 9` and
`2 ^ 28 * k ^ 10 ≤ L`. -/
private lemma mul_le_exp_mul {k : ℕ} (hk : 3 ≤ k) {c c' L : ℝ} (hc : 0 < c) (hc'0 : 0 ≤ c')
    (hcc : c' * c = 1) (hc' : c' ≤ 2 * 10 ^ 4 * k ^ 9) (hL : 2 ^ 28 * k ^ 10 ≤ L) :
    ((2 * k + 5 : ℕ) : ℝ) * L ≤ Real.exp (L * c) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : 80 * k ≤ L * c :=
    calc
      (80 : ℝ) * k = 80 * k * c' * c := by linear_combination (-(80 * k : ℝ)) * hcc
      _ ≤ 80 * k * (2 * 10 ^ 4 * (k : ℝ) ^ 9) * c := by gcongr
      _ = 1600000 * (k : ℝ) ^ 10 * c := by ring
      _ ≤ 2 ^ 28 * (k : ℝ) ^ 10 * c := by gcongr; norm_num
      _ ≤ L * c := by gcongr
  have hB : 2 * (((2 * k + 5 : ℕ) : ℝ) * c') ≤ Real.exp (L * c / 2) := by
    rw [(by push_cast; ring : L * c / 2 = (10 : ℕ) * (L * c / 20)), Real.exp_natCast_mul]
    calc
      _ ≤ 2 * ((4 * (k : ℝ)) * (2 * 10 ^ 4 * (k : ℝ) ^ 9)) := by push_cast; gcongr; linarith
      _ = 160000 * (k : ℝ) ^ 10 := by ring
      _ ≤ 4 ^ 10 * (k : ℝ) ^ 10 := by gcongr; norm_num
      _ = (4 * (k : ℝ)) ^ 10 := by ring
      _ ≤ (L * c / 20) ^ 10 := by gcongr; linarith
      _ ≤ _ := by gcongr <;> linarith [Real.add_one_le_exp (L * c / 20)]
  calc
    _ = ((2 * k + 5 : ℕ) : ℝ) * c' * (L * c) := by
      linear_combination (-(((2 * k + 5 : ℕ) : ℝ) * L)) * hcc
    _ ≤ _ := mul_le_exp_of_le_exp_half (by linarith) hB

private lemma pow_rpow_one_div_two_mul {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ (k + 2)) ^ (1 / (2 * ((k : ℝ) + 2))) = √x := by
  rw [← Real.rpow_natCast_mul hx, Real.sqrt_eq_rpow]
  congr 1
  push_cast
  field_simp

private lemma choose_sub_three_mul {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ((n - 3).choose (k - 1) : ℝ) * (n - 2 : ℕ) = (n - 2).choose k * k := by
  have h := Nat.add_one_mul_choose_eq (n - 3) (k - 1)
  rw [(by omega : n - 3 + 1 = n - 2), (by omega : k - 1 + 1 = k)] at h
  rw [mul_comm]
  exact_mod_cast h

/-- The degree threshold `Real.exp (2 ^ 24 * (k.choose 2 + 1) ^ 4 / δ ^ 2)` of the weighted
matching theorem is at most `n ^ (k + 2)`. -/
private lemma exp_matching_threshold_le_pow {k n : ℕ} (hk : 3 ≤ k)
    (hn : Real.exp (2 ^ 28 * k ^ 10) ≤ n) :
    Real.exp (2 ^ 24 * (k.choose 2 + 1 : ℕ) ^ 4 / (1 / (2 * ((k : ℝ) + 2))) ^ 2) ≤
      (n : ℝ) ^ (k + 2) := by
  have hc := choose_two_add_one_le_sq (by omega : 2 ≤ k)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ Real.exp (2 ^ 28 * k ^ 10) := by
      gcongr
      rw [one_div, inv_pow, div_inv_eq_mul]
      push_cast
      calc
        _ ≤ 2 ^ 24 * ((k : ℝ) ^ 2) ^ 4 * (2 * (2 * k)) ^ 2 := by gcongr; linarith
        _ = 2 ^ 28 * k ^ 10 := by ring
    _ ≤ n := hn
    _ ≤ (n : ℝ) ^ (k + 2) := le_self_pow₀ ((Real.one_le_exp (by positivity)).trans hn) (by omega)

/-- The rounding error `k.choose 2 * (n - 2).choose k / n ^ (k + 2)` is at most `1 / n`. -/
private lemma choose_mul_choose_div_pow_le {k n : ℕ} (hk : 2 ≤ k) (hn : (k : ℝ) ^ 2 ≤ n)
    (hn0 : 0 < n) : (k.choose 2 : ℝ) * (n - 2).choose k / (n : ℝ) ^ (k + 2) ≤ 1 / n := by
  have hr : (k.choose 2 : ℝ) ≤ n := by linarith [choose_two_add_one_le_sq hk]
  have hD : ((n - 2).choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast (Nat.choose_le_pow (n - 2) k).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) k)
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  calc
    _ ≤ (n : ℝ) * n ^ k / n ^ (k + 2) := by gcongr
    _ = 1 / n := by field_simp; ring

private lemma two_mul_choose_mul_sqrt_le {k n : ℕ} (hk : 3 ≤ k)
    (hn : 2 ^ 28 * k ^ 10 ≤ (n : ℝ)) :
    2 * ((k + 2).choose 2 : ℝ) * k * √n ≤ k.choose 2 * (n - 2 : ℕ) := by
  have hn6 := add_six_le hk hn
  have hn6' : (k : ℝ) + 6 ≤ n := by exact_mod_cast hn6
  have ht8 : 8 * (k : ℝ) ^ 3 ≤ √n := by
    rw [Real.le_sqrt (by positivity) n.cast_nonneg]
    calc
      _ = 64 * (k : ℝ) ^ 6 := by ring
      _ ≤ n := mul_pow_le_of_le (by omega) (by norm_num) (by norm_num) hn
  calc
    _ ≤ 2 * (2 * k ^ 2) * k * √n := by gcongr; exact choose_two_add_two_le (by omega)
    _ = (4 * k ^ 3) * √n := by ring
    _ ≤ (√n / 2) * √n := by gcongr; linarith
    _ = n / 2 := by linarith [Real.mul_self_sqrt n.cast_nonneg]
    _ ≤ (n - 2 : ℕ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.choose_pos (by omega))

private lemma two_mul_choose_mul_choose_mul_sqrt_le {k n : ℕ} (hk : 3 ≤ k)
    (hn : 2 ^ 28 * k ^ 10 ≤ (n : ℝ)) :
    2 * ((k + 2).choose 2 : ℝ) * (n - 3).choose (k - 1) * √n ≤ (n - 2).choose k * k.choose 2 := by
  have hn6 := add_six_le hk hn
  apply le_of_mul_le_mul_right _ (by exact_mod_cast (by omega : 0 < n - 2) : (0 : ℝ) < (n - 2 : ℕ))
  calc
    _ = ((n - 2).choose k : ℝ) * (2 * (k + 2).choose 2 * k * √n) := by
      linear_combination (2 * ((k + 2).choose 2 : ℝ) * √n) *
        choose_sub_three_mul (n := n) (k := k) (by omega) (by omega)
    _ ≤ (n - 2).choose k * (k.choose 2 * (n - 2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (two_mul_choose_mul_sqrt_le hk hn) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The weighted codegrees of the repeated templates are at most `Δ ^ (1 - δ)`. -/
private lemma boost_codegree_le {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ 28 * k ^ 10 ≤ (n : ℝ)) :
    (n : ℝ) ^ (k + 2) * (2 / ((n - 2).choose k * k.choose 2)) * (k + 2).choose 2 *
      (n - 3).choose (k - 1) ≤ ((n : ℝ) ^ (k + 2)) ^ (1 - 1 / (2 * ((k : ℝ) + 2))) := by
  have hn6 := add_six_le hk hn
  have hD : (0 : ℝ) < (n - 2).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hr : (0 : ℝ) < k.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  rw [Real.rpow_sub (pow_pos hn0 _), Real.rpow_one, pow_rpow_one_div_two_mul n.cast_nonneg]
  calc
    _ = (n : ℝ) ^ (k + 2) * (2 * ((k + 2).choose 2 : ℝ) * (n - 3).choose (k - 1) * √n /
        ((n - 2).choose k * k.choose 2)) / √n := by field_simp
    _ ≤ (n : ℝ) ^ (k + 2) * 1 / √n := by
      gcongr
      exact (div_le_one (by positivity)).2 (two_mul_choose_mul_choose_mul_sqrt_le hk hn)
    _ = _ := by rw [mul_one]

/-- The total weight of the repeated templates is at most `n ^ (2 * k + 5)`. -/
private lemma boost_size_le {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ 28 * k ^ 10 ≤ (n : ℝ)) :
    (n : ℝ) ^ (k + 2) * (2 / ((n - 2).choose k * k.choose 2)) * (k + 2).choose 2 *
      n.choose (k + 2) ≤ (n : ℝ) ^ (2 * k + 5) := by
  have hn6 := add_six_le hk hn
  have hs : ((k + 2).choose 2 : ℝ) ≤ n / 2 := by
    linarith [choose_two_add_two_le (k := k) (by omega),
      mul_pow_le_of_le (j := 2) (c := 4) (by omega) (by norm_num) (by norm_num) hn]
  have h2 : 2 / ((n - 2).choose k * k.choose 2 : ℝ) ≤ 2 :=
    div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.choose_pos (by omega)) (by exact_mod_cast Nat.choose_pos (by omega)))
  calc
    _ ≤ (n : ℝ) ^ (k + 2) * 2 * (n / 2) * n ^ (k + 2) := by
      gcongr
      exact_mod_cast Nat.choose_le_pow n (k + 2)
    _ = (n : ℝ) ^ (2 * k + 5) := by ring

/-- `n ^ (2 * k + 5) ≤ Real.exp (Δ ^ (a ^ 2))` for the scale `Δ = n ^ (k + 2)` and the exponent
`a = δ / (50 * (k.choose 2 + 1) ^ 2)` of the weighted matching theorem. -/
private lemma pow_le_exp_rpow {k n : ℕ} (hk : 3 ≤ k) (hn : Real.exp (2 ^ 28 * k ^ 10) ≤ n) :
    (n : ℝ) ^ (2 * k + 5) ≤ Real.exp (((n : ℝ) ^ (k + 2)) ^
      ((1 / (2 * ((k : ℝ) + 2)) / (50 * ((k.choose 2 : ℝ) + 1) ^ 2)) ^ 2)) := by
  have hn0 : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hn
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hr := choose_two_add_one_le_sq (k := k) (by omega)
  rw [← Real.exp_log (pow_pos hn0 _), Real.log_pow, ← Real.rpow_natCast_mul n.cast_nonneg,
    Real.rpow_def_of_pos hn0]
  gcongr
  refine mul_le_exp_mul hk (c' := 10 ^ 4 * ((k : ℝ) + 2) * ((k.choose 2 : ℝ) + 1) ^ 4)
    (by positivity) (by positivity) ?_ ?_ ((Real.le_log_iff_exp_le hn0).2 hn)
  · push_cast
    field_simp
    ring
  · calc
      _ ≤ 10 ^ 4 * (2 * (k : ℝ)) * ((k : ℝ) ^ 2) ^ 4 := by gcongr; linarith
      _ = 2 * 10 ^ 4 * k ^ 9 := by ring

/-- The mass `(k.choose 2 + 1) * Δ ^ δ` is at most `n / 4`. -/
private lemma boost_vertex_mass_le {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ 28 * k ^ 10 ≤ (n : ℝ)) :
    ((k.choose 2 : ℝ) + 1) * ((n : ℝ) ^ (k + 2)) ^ (1 / (2 * ((k : ℝ) + 2))) ≤ n / 4 := by
  rw [pow_rpow_one_div_two_mul n.cast_nonneg]
  have h4 : 4 * (k : ℝ) ^ 2 ≤ √n := by
    rw [Real.le_sqrt (by positivity) n.cast_nonneg]
    calc
      _ = 16 * (k : ℝ) ^ 4 := by ring
      _ ≤ n := mul_pow_le_of_le (by omega) (by norm_num) (by norm_num) hn
  calc
    _ ≤ (k : ℝ) ^ 2 * √n := by gcongr; exact choose_two_add_one_le_sq (by omega)
    _ ≤ (√n / 4) * √n := by gcongr; linarith
    _ = n / 4 := by linarith [Real.mul_self_sqrt n.cast_nonneg]

/-- `(x ^ M⁻¹)⁻¹ ≤ η / 2` for `(2 / η) ^ M ≤ x`. -/
private lemma inv_rpow_inv_le {M : ℕ} (hM : M ≠ 0) {η x : ℝ} (hη : 0 < η)
    (hx : (2 / η) ^ M ≤ x) : (x ^ (M : ℝ)⁻¹)⁻¹ ≤ η / 2 := by
  refine (inv_anti₀ (by positivity) ?_).trans_eq (inv_div 2 η)
  calc
    _ = ((2 / η) ^ M) ^ (M : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast (by positivity) hM).symm
    _ ≤ _ := by gcongr

/-- `1 / x ≤ (x ^ M⁻¹)⁻¹` for `1 ≤ x` and `M ≠ 0`. -/
private lemma one_div_le_inv_rpow_inv {M : ℕ} (hM : M ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    1 / x ≤ (x ^ (M : ℝ)⁻¹)⁻¹ := by
  rw [← Real.rpow_neg (by linarith), one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx
    (neg_le_neg (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM)))

/-- The leftover fraction `r * D / Δ + Δ ^ (-a)` is at most `η`. -/
private lemma boost_error_le {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ 28 * k ^ 10 ≤ (n : ℝ)) {η : ℝ}
    (hη : 0 < η) (hnη : (2 / η) ^ (100 * (k.choose 2 + 1) ^ 2) ≤ n) :
    (k.choose 2 : ℝ) * (n - 2).choose k / (n : ℝ) ^ (k + 2) + ((n : ℝ) ^ (k + 2)) ^
      (-(1 / (2 * ((k : ℝ) + 2)) / (50 * ((k.choose 2 : ℝ) + 1) ^ 2))) ≤ η := by
  have hn6 := add_six_le hk hn
  have hM : ((k + 2 : ℕ) : ℝ) * -(1 / (2 * ((k : ℝ) + 2)) / (50 * ((k.choose 2 : ℝ) + 1) ^ 2)) =
      -((100 * (k.choose 2 + 1) ^ 2 : ℕ) : ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  rw [← Real.rpow_natCast_mul n.cast_nonneg, hM, Real.rpow_neg n.cast_nonneg]
  linarith [choose_mul_choose_div_pow_le (k := k) (n := n) (by omega)
    (by simpa using mul_pow_le_of_le (j := 2) (c := 1) (by omega) (by norm_num) (by norm_num) hn)
    (by omega), one_div_le_inv_rpow_inv (M := 100 * (k.choose 2 + 1) ^ 2) (by positivity)
      (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n),
    inv_rpow_inv_le (by positivity) hη hnη]

/-- All numerical hypotheses for the repeated-template matching hold from the order
`robustPackingThreshold k η` on. -/
theorem regularity_boost_bounds {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : robustPackingThreshold k η ≤ n) :
    let r : ℝ := k.choose 2
    let s : ℝ := (k + 2).choose 2
    let δ : ℝ := 1 / (2 * ((k : ℝ) + 2))
    let a : ℝ := δ / (50 * (r + 1) ^ 2)
    let Δ : ℝ := (n : ℝ) ^ (k + 2)
    let D : ℝ := (n - 2).choose k
    let C : ℝ := (n - 3).choose (k - 1)
    k + 6 ≤ n ∧ Real.exp (2 ^ 24 * (k.choose 2 + 1 : ℕ) ^ 4 / δ ^ 2) ≤ Δ ∧ 0 < D ∧
      r * D / Δ ≤ 1 / 2 ∧ Δ * (2 / (D * r)) * s * C ≤ Δ ^ (1 - δ) ∧
      Δ * (2 / (D * r)) * s * n.choose (k + 2) ≤ Real.exp (Δ ^ (a ^ 2)) ∧
      n ≤ Real.exp (Δ ^ (a ^ 2)) ∧ (r + 1) * Δ ^ δ ≤ n / 4 ∧ r * D / Δ + Δ ^ (-a) ≤ η := by
  obtain ⟨hexp, hnη⟩ := max_le_iff.1 hn
  have hnL : 2 ^ 28 * k ^ 10 ≤ (n : ℝ) := by linarith [Real.add_one_le_exp (2 ^ 28 * k ^ 10)]
  have hn6 := add_six_le hk hnL
  have hsize := pow_le_exp_rpow hk hexp
  refine ⟨hn6, exp_matching_threshold_le_pow hk hexp,
    by exact_mod_cast Nat.choose_pos (by omega), ?_, boost_codegree_le hk hnL,
    (boost_size_le hk hnL).trans hsize,
    (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)).trans hsize,
    boost_vertex_mass_le hk hnL, boost_error_le hk hnL hη hnη⟩
  exact (choose_mul_choose_div_pow_le (by omega)
    (by simpa using mul_pow_le_of_le (j := 2) (c := 1) (by omega) (by norm_num) (by norm_num) hnL)
    (by omega)).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega)))

/-- The closed-form bound `robustPackingThreshold k η ≤
Real.exp (2 ^ 28 * k ^ 10 * (1 + Real.log (1 / η)))` for `0 < η ≤ 1`. -/
lemma robustPackingThreshold_le_exp {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    robustPackingThreshold k η ≤ Real.exp (2 ^ 28 * k ^ 10 * (1 + Real.log (1 / η))) := by
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (one_le_one_div hη0 hη1)
  refine max_le (Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) (by linarith))) ?_
  have hM : ((100 * (k.choose 2 + 1) ^ 2 : ℕ) : ℝ) ≤ 2 ^ 28 * k ^ 10 := by
    push_cast
    calc
      _ ≤ 100 * ((k : ℝ) ^ 2) ^ 2 := by gcongr; exact choose_two_add_one_le_sq (by omega)
      _ = 100 * (k : ℝ) ^ 4 := by ring
      _ ≤ _ := mul_pow_le_of_le (by omega) (by norm_num) (by norm_num) le_rfl
  rw [← Real.exp_log (by positivity : 0 < 2 / η), ← Real.exp_natCast_mul, div_eq_mul_one_div 2 η,
    Real.log_mul two_ne_zero (by positivity), Real.exp_le_exp]
  exact mul_le_mul hM (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    (by positivity) (by positivity)

end ExistenceOfSteinerSystems
