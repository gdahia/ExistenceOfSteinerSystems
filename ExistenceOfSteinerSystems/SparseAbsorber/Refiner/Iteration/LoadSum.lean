/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

/-!
# Summing the loads of a plain refiner iteration

At an early stage, a load is bounded by a fixed geometric amplification of the initial degree.
At a late stage, it is bounded by a geometrically shrinking ambient vertex count. Splitting the
sum at a cutoff `J` with `4 * B ≤ ε * 2 ^ J` bounds it by `ε * n` when the initial degree is small
compared with `n`.

## Main statements

* `sum_min_geometric_le`: the total load is at most `ε * n`, uniformly over all iteration
  lengths.
* `lt_two_pow_log_ceil_add_one`, `two_pow_log_ceil_add_one_le`: the cutoff
  `J = Nat.log 2 ⌈x⌉₊ + 1` satisfies `x < 2 ^ J ≤ 2 * x + 2`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- Split at a fixed cutoff: use the degree bound before the cutoff and the
shrinking ambient bound after it. The bound is uniform in the number of stages. -/
private lemma sum_min_geometric_le_cutoff {A B n Δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (hΔ : 0 ≤ Δ) (J T : ℕ) :
    (∑ t ∈ range T, min (A ^ t * Δ) (B * n * (1 / 2 : ℝ) ^ t)) ≤
      Δ * (∑ t ∈ range J, A ^ t) + 2 * B * n * (1 / 2 : ℝ) ^ J := by
  let f := fun t : ℕ => min (A ^ t * Δ) (B * n * (1 / 2 : ℝ) ^ t)
  have hf (t : ℕ) : 0 ≤ f t := le_min
    (mul_nonneg (pow_nonneg hA _) hΔ)
    (mul_nonneg (mul_nonneg hB hn) (by positivity))
  have hpad : (∑ t ∈ range T, f t) ≤ ∑ t ∈ range (J + T), f t :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun t _ _ => hf t)
  have hprefix : (∑ t ∈ range J, f t) ≤ Δ * (∑ t ∈ range J, A ^ t) := by
    calc
      _ ≤ ∑ t ∈ range J, A ^ t * Δ := sum_le_sum (fun t _ => min_le_left _ _)
      _ = _ := by rw [← sum_mul]; ring
  have htail : (∑ t ∈ range T, f (J + t)) ≤ 2 * B * n * (1 / 2 : ℝ) ^ J := by
    calc
      _ ≤ ∑ t ∈ range T, B * n * (1 / 2 : ℝ) ^ (J + t) :=
        sum_le_sum (fun t _ => min_le_right _ _)
      _ = (B * n * (1 / 2 : ℝ) ^ J) * (∑ t ∈ range T, (1 / 2 : ℝ) ^ t) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        rw [pow_add]
        ring
      _ ≤ (B * n * (1 / 2 : ℝ) ^ J) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le T) (by positivity)
      _ = _ := by ring
  change (∑ t ∈ range T, f t) ≤ _
  exact hpad.trans (by rw [sum_range_add]; exact add_le_add hprefix htail)

/-- With a cutoff `J` such that `4 * B ≤ ε * 2 ^ J`, an initial load `Δ` with
`2 * Δ * ∑ t ∈ range J, A ^ t ≤ ε * n` makes the total iteration load at most `ε * n`,
uniformly over all iteration lengths. -/
theorem sum_min_geometric_le {A B ε n Δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n)
    (hΔ : 0 ≤ Δ) {J : ℕ} (hJ : 4 * B ≤ ε * 2 ^ J) (hΔJ : 2 * Δ * ∑ t ∈ range J, A ^ t ≤ ε * n)
    (T : ℕ) : ∑ t ∈ range T, min (A ^ t * Δ) (B * n * (1 / 2 : ℝ) ^ t) ≤ ε * n := by
  grw [sum_min_geometric_le_cutoff hA hB hn hΔ J T]
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have hlast : 2 * B / 2 ^ J ≤ ε / 2 := by
    rw [div_le_iff₀ h2J]
    linarith
  have heq : 2 * B * n * (1 / 2 : ℝ) ^ J = 2 * B / 2 ^ J * n := by
    rw [one_div, inv_pow]
    ring
  rw [heq]
  nlinarith

/-- The cutoff `Nat.log 2 ⌈x⌉₊ + 1` exceeds `log₂ x`. -/
lemma lt_two_pow_log_ceil_add_one (x : ℝ) : x < 2 ^ (Nat.log 2 ⌈x⌉₊ + 1) := by
  calc
    x ≤ ⌈x⌉₊ := Nat.le_ceil x
    _ < _ := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two _

/-- The cutoff `Nat.log 2 ⌈x⌉₊ + 1` is at most `log₂ (2 * x + 2)`. -/
lemma two_pow_log_ceil_add_one_le {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (Nat.log 2 ⌈x⌉₊ + 1) ≤ 2 * x + 2 := by
  have hlog : (2 : ℝ) ^ Nat.log 2 ⌈x⌉₊ ≤ ⌈x⌉₊ := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ceil_pos.mpr hx).ne'
  rw [pow_succ]
  linarith [Nat.ceil_lt_add_one hx.le]

end ExistenceOfSteinerSystems
