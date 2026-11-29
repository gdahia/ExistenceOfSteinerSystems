/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.ApproximatePacking.RegularityBoost.Asymptotics
public import ExistenceOfSteinerSystems.ApproximatePacking.RegularityBoost.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Lemma

/-!
# The threshold of the existence theorem

The existence argument places sparse absorbers of relative maximum degree
`robustPackingTolerance k / 2`, a reserve with the parameter `m = 2 ^ (2 ^ 16 * k ^ 6 + 1)`, and a
robust clique packing with leftover tolerance `1 / (32 * k ^ 4 * m ^ k ^ 2)`. Each of the three
constructions applies on `n ≥ 2 ^ 2 ^ (2 ^ 10 * k ^ 3)` vertices, and the reserve is sparse enough
to be absorbed.

## Main statements

* `two_div_two_pow_le_robustPackingTolerance_div_pow`: the reserve density `2 / m` is at most the
  input density of the sparse absorbers.
* `two_pow_div_robustPackingTolerance_pow_le`: the order condition of the sparse absorbers.
* `mul_two_pow_pow_le`: the order condition of the reserve.
* `robustPackingThreshold_le_of_two_pow_two_pow_le`: the order condition of the robust clique
  packing.
-/

public section

namespace ExistenceOfSteinerSystems

/-- `2 ^ c * k ^ a ≤ 2 ^ b` as soon as `c + a * k ≤ b`. -/
private lemma two_pow_mul_pow_le_two_pow {a b c k : ℕ} (h : c + a * k ≤ b) :
    2 ^ c * k ^ a ≤ 2 ^ b := by
  grw [(Nat.lt_two_pow_self (n := k)).le, ← pow_mul, ← pow_add, mul_comm k a]
  exact Nat.pow_le_pow_right two_pos h

/-- `2 / robustPackingTolerance k ≤ 2 ^ (2 ^ 11 * k ^ 4)`. -/
private lemma two_div_robustPackingTolerance_le {k : ℕ} (hk : 1 ≤ k) :
    2 / robustPackingTolerance k ≤ 2 ^ (2 ^ 11 * k ^ 4) := by
  rw [div_eq_mul_inv]
  grw [inv_robustPackingTolerance_le k, ← pow_succ']
  exact pow_le_pow_right₀ one_le_two
    (by nlinarith [Nat.one_le_pow 4 k hk, Nat.le_self_pow (by norm_num : 4 ≠ 0) k])

/-- The inverse input density of the sparse absorbers at `robustPackingTolerance k / 2` is at most
`2 ^ (2 ^ 16 * k ^ 6)`. -/
private lemma two_pow_div_robustPackingTolerance_pow_le_two_pow {k : ℕ} (hk : 2 ≤ k) :
    (2 ^ (2 ^ 11 * k ^ 4) / (robustPackingTolerance k / 2)) ^ (2 ^ 4 * k ^ 2) ≤
      (2 : ℝ) ^ (2 ^ 16 * k ^ 6) := by
  have hε := robustPackingTolerance_pos hk
  rw [div_div_eq_mul_div, mul_div_assoc]
  grw [two_div_robustPackingTolerance_le (by omega), ← pow_add, ← pow_mul]
  exact le_of_eq (by ring)

/-- The reserve density `2 / 2 ^ (2 ^ 16 * k ^ 6 + 1)` is at most the input density of the sparse
absorbers at `robustPackingTolerance k / 2`. -/
lemma two_div_two_pow_le_robustPackingTolerance_div_pow {k : ℕ} (hk : 2 ≤ k) :
    2 / 2 ^ (2 ^ 16 * k ^ 6 + 1) ≤
      (robustPackingTolerance k / 2 / 2 ^ (2 ^ 11 * k ^ 4)) ^ (2 ^ 4 * k ^ 2) := by
  have hε := robustPackingTolerance_pos hk
  rw [pow_succ (2 : ℝ) (2 ^ 16 * k ^ 6), div_mul_cancel_right₀ two_ne_zero, ← inv_div, inv_pow]
  exact inv_anti₀ (by positivity) (two_pow_div_robustPackingTolerance_pow_le_two_pow hk)

/-- The input density of the sparse absorbers at `robustPackingTolerance k / 2` is at most
`robustPackingTolerance k / 2`. -/
lemma robustPackingTolerance_div_pow_le {k : ℕ} (hk : 2 ≤ k) :
    (robustPackingTolerance k / 2 / 2 ^ (2 ^ 11 * k ^ 4)) ^ (2 ^ 4 * k ^ 2) ≤
      robustPackingTolerance k / 2 := by
  have hε := robustPackingTolerance_pos hk
  have hle : robustPackingTolerance k / 2 / 2 ^ (2 ^ 11 * k ^ 4) ≤ robustPackingTolerance k / 2 :=
    div_le_self (by positivity) (one_le_pow₀ one_le_two)
  grw [pow_le_of_le_one (by positivity) (by linarith [robustPackingTolerance_le hk])
    (by positivity), hle]

/-- The order condition of the sparse absorbers at `robustPackingTolerance k / 2`. -/
lemma two_pow_div_robustPackingTolerance_pow_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : 2 ^ 2 ^ (2 ^ 10 * k ^ 3) ≤ n) :
    (2 ^ (2 ^ 11 * k ^ 4) / (robustPackingTolerance k / 2)) ^ (2 ^ 4 * k ^ 2) ≤ n := by
  have h₃ : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  grw [two_pow_div_robustPackingTolerance_pow_le_two_pow hk]
  exact_mod_cast (Nat.pow_le_pow_right two_pos
    (two_pow_mul_pow_le_two_pow (by nlinarith : 16 + 6 * k ≤ 2 ^ 10 * k ^ 3))).trans hn

/-- The order condition of the reserve with the parameter `2 ^ (2 ^ 16 * k ^ 6 + 1)`. -/
lemma mul_two_pow_pow_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ 2 ^ (2 ^ 10 * k ^ 3) ≤ n) :
    (k * 2 ^ (2 ^ 16 * k ^ 6 + 1)) ^ (4 * k ^ 2) ≤ n := by
  have h₂ : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h₃ : k ^ 3 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h₁ : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  refine le_trans ?_ hn
  rw [mul_pow, ← pow_mul, mul_comm (k ^ _)]
  refine (two_pow_mul_pow_le_two_pow le_rfl).trans (Nat.pow_le_pow_right two_pos ?_)
  grw [(by nlinarith : (2 ^ 16 * k ^ 6 + 1) * (4 * k ^ 2) + 4 * k ^ 2 * k ≤ 2 ^ 19 * k ^ 8)]
  exact two_pow_mul_pow_le_two_pow (by nlinarith)

/-- The packing parameter `32 * k ^ 4 * m ^ k ^ 2` for `m = 2 ^ (2 ^ 16 * k ^ 6 + 1)` is at most
`2 ^ (2 ^ 18 * k ^ 8)`. -/
private lemma packing_parameter_le {k : ℕ} (hk : 1 ≤ k) :
    32 * k ^ 4 * (2 ^ (2 ^ 16 * k ^ 6 + 1)) ^ k ^ 2 ≤ 2 ^ (2 ^ 18 * k ^ 8) := by
  have h₀ : 1 ≤ k ^ 8 := Nat.one_le_pow 8 k hk
  have h₁ : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h₂ : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  rw [← pow_mul, mul_right_comm, (by norm_num : 32 = 2 ^ 5), ← pow_add]
  exact two_pow_mul_pow_le_two_pow (by nlinarith)

/-- `2 ^ 28 * k ^ 10 * (2 + 2 ^ 18 * k ^ 8) ≤ 2 ^ (2 ^ 10 * k ^ 3)`. -/
private lemma two_pow_mul_pow_mul_le {k : ℕ} (hk : 1 ≤ k) :
    2 ^ 28 * k ^ 10 * (2 + 2 ^ 18 * k ^ 8) ≤ 2 ^ (2 ^ 10 * k ^ 3) := by
  have h₁₀ : k ^ 10 ≤ k ^ 18 := Nat.pow_le_pow_right hk (by norm_num)
  have h₀ : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
  have h₁ : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  grw [(by nlinarith [Nat.zero_le (k ^ 18)] :
    2 ^ 28 * k ^ 10 * (2 + 2 ^ 18 * k ^ 8) ≤ 2 ^ 47 * k ^ 18)]
  exact two_pow_mul_pow_le_two_pow (by nlinarith)

/-- The order condition of the robust clique packing with leftover tolerance
`1 / (32 * k ^ 4 * m ^ k ^ 2)` for `m = 2 ^ (2 ^ 16 * k ^ 6 + 1)`. -/
lemma robustPackingThreshold_le_of_two_pow_two_pow_le {k n : ℕ} (hk : 3 ≤ k)
    (hn : 2 ^ 2 ^ (2 ^ 10 * k ^ 3) ≤ n) :
    robustPackingThreshold k (1 / (32 * k ^ 4 * (2 ^ (2 ^ 16 * k ^ 6 + 1)) ^ k ^ 2)) ≤ n := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hM := packing_parameter_le (k := k) (by omega)
  have hlog : Real.log (32 * k ^ 4 * (2 ^ (2 ^ 16 * k ^ 6 + 1)) ^ k ^ 2) ≤
      (2 ^ 18 * k ^ 8 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hM)
  have hM₁ : (1 : ℝ) ≤ 32 * k ^ 4 * (2 ^ (2 ^ 16 * k ^ 6 + 1)) ^ k ^ 2 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  grw [robustPackingThreshold_le_exp hk (by positivity) (div_le_one_of_le₀ hM₁ (by positivity)),
    one_div_one_div]
  refine le_trans ?_ (by exact_mod_cast hn : ((2 ^ 2 ^ (2 ^ 10 * k ^ 3) : ℕ) : ℝ) ≤ n)
  rw [← Real.le_log_iff_exp_le (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    2 ^ 28 * k ^ 10 * (1 + Real.log (32 * k ^ 4 * (2 ^ (2 ^ 16 * k ^ 6 + 1)) ^ k ^ 2)) ≤
        2 ^ 28 * k ^ 10 * ((2 + (2 ^ 18 * k ^ 8 : ℕ)) * Real.log 2) := by
      gcongr
      linarith [Real.log_two_gt_d9]
    _ = (2 ^ 28 * k ^ 10 * (2 + 2 ^ 18 * k ^ 8) : ℕ) * Real.log 2 := by push_cast; ring
    _ ≤ _ := by
      gcongr
      exact_mod_cast two_pow_mul_pow_mul_le (by omega)

end ExistenceOfSteinerSystems
