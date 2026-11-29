/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity -- shake: keep
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma

/-!
# Summing the loads of a plain refiner iteration

At an early stage, a load is bounded by a fixed geometric amplification of
the initial degree. At a late stage, it is bounded by a geometrically shrinking
ambient vertex count. A fixed cutoff makes the sum arbitrarily small relative
to the ambient size when the initial degree is sufficiently small.

## Main statements

* `exists_refiner_iteration_tolerance`: a small initial relative degree makes the total load
  small, uniformly over all iteration lengths.
* `exists_refiner_stage_load_tolerance`: stage loads satisfying both estimates have the same
  uniform total bound.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Filter
open scoped Topology

/-- Split at a fixed cutoff: use the degree bound before the cutoff and the
shrinking ambient bound after it. The bound is uniform in the number of stages. -/
private lemma refiner_iteration_cutoff_bound {A B n Δ : ℝ}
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

/-- A sufficiently small initial relative degree makes the total iteration
load arbitrarily small, uniformly over all finite iteration lengths. -/
theorem exists_refiner_iteration_tolerance {A B : ℝ}
    (hA : 1 ≤ A) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n Δ : ℝ, 0 ≤ n → 0 ≤ Δ → Δ ≤ ρ * n →
      ∀ T : ℕ, (∑ t ∈ range T, min (A ^ t * Δ) (B * n * (1 / 2 : ℝ) ^ t)) ≤ ε * n := by
  have hdecay : Tendsto (fun J : ℕ => 2 * B * (1 / 2 : ℝ) ^ J) atTop (𝓝 0) := by
    convert (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * B) using 1
    simp
  obtain ⟨J, hJ⟩ := (hdecay.eventually (Iio_mem_nhds (half_pos hε))).exists
  let C := ∑ t ∈ range J, A ^ t
  have hC : 0 ≤ C := sum_nonneg (fun t _ => pow_nonneg (by linarith) _)
  let ρ := ε / (2 * (C + 1))
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hρC : ρ * C ≤ ε / 2 := by
    calc
      _ ≤ ρ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
      _ = ε / 2 := by dsimp only [ρ]; field_simp
  refine ⟨ρ, hρ, ?_⟩
  intro n Δ hn hΔ hbound T
  have hfirst : Δ * C ≤ (ε / 2) * n := by
    calc
      _ ≤ (ρ * n) * C := mul_le_mul_of_nonneg_right hbound hC
      _ = (ρ * C) * n := by ring
      _ ≤ (ε / 2) * n := mul_le_mul_of_nonneg_right hρC hn
  have hlast : 2 * B * n * (1 / 2 : ℝ) ^ J ≤ (ε / 2) * n := by
    calc
      _ = (2 * B * (1 / 2 : ℝ) ^ J) * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ.le hn
  exact (refiner_iteration_cutoff_bound (by linarith) hB.le hn hΔ J T).trans (by
    change Δ * C + _ ≤ _
    linarith)

/-- Any stage loads satisfying both iteration estimates inherit the same
uniform total bound. No nonnegativity assumption on the loads is needed. -/
theorem exists_refiner_stage_load_tolerance {A B : ℝ}
    (hA : 1 ≤ A) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n Δ : ℝ, 0 ≤ n → 0 ≤ Δ → Δ ≤ ρ * n →
      ∀ (load : ℕ → ℝ) (T : ℕ),
        (∀ t < T, load t ≤ A ^ t * Δ) →
        (∀ t < T, load t ≤ B * n * (1 / 2 : ℝ) ^ t) →
        (∑ t ∈ range T, load t) ≤ ε * n := by
  obtain ⟨ρ, hρ, hsum⟩ := exists_refiner_iteration_tolerance hA hB ε hε
  refine ⟨ρ, hρ, ?_⟩
  intro n Δ hn hΔ hbound load T hfirst hsecond
  apply le_trans _ (hsum n Δ hn hΔ hbound T)
  apply sum_le_sum
  intro t ht
  exact le_min (hfirst t (mem_range.mp ht)) (hsecond t (mem_range.mp ht))

end ExistenceOfSteinerSystems
