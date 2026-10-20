/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-! # Cancellation of the powers of the ambient order in placement estimates -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

lemma placement_scale_bound {n w c K : ℝ} (hn : 0 < n) (hc : 0 < c)
    (hK : 0 ≤ K) (hw : c * n ≤ w) (j : ℕ) :
    n ^ j * (K / w) ^ j ≤ (K / c) ^ j := by
  have hwpos : 0 < w := lt_of_lt_of_le (mul_pos hc hn) hw
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg hn.le (div_nonneg hK hwpos.le))
  apply (le_div_iff₀ hc).mpr
  calc
    n * (K / w) * c = K * (c * n) / w := by ring
    _ ≤ K * w / w := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK) hwpos.le
    _ = K := mul_div_cancel_right₀ K hwpos.ne'

/-- Eligible centers and compatible patterns contribute complementary powers
of the ambient order, cancelled by the probability of hitting a fixed fresh set. -/
lemma placement_mean_le_of_pattern_counts
    {ι : Type*} [Fintype ι]
    (eligible : Finset ι) (patterns : ι → ℕ)
    (n w c K C D : ℝ) (a b : ℕ)
    (hn : 0 < n) (hc : 0 < c) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hw : c * n ≤ w)
    (hcard : (eligible.card : ℝ) ≤ n ^ b)
    (hpatterns : ∀ i ∈ eligible, (patterns i : ℝ) ≤ C * D * n ^ a)
    (hzero : ∀ i ∉ eligible, patterns i = 0) :
    (∑ i, (patterns i : ℝ) * (K / w) ^ (a + b)) ≤ C * D * (K / c) ^ (a + b) := by
  have hwpos : 0 < w := lt_of_lt_of_le (mul_pos hc hn) hw
  have hsum : (∑ i, (patterns i : ℝ)) ≤ n ^ b * (C * D * n ^ a) := by
    calc
      _ = ∑ i ∈ eligible, (patterns i : ℝ) := by
        symm
        apply sum_subset (subset_univ _)
        intro i hi hnmem
        simp only [hzero i hnmem, Nat.cast_zero]
      _ ≤ ∑ _i ∈ eligible, C * D * n ^ a := sum_le_sum hpatterns
      _ = (eligible.card : ℝ) * (C * D * n ^ a) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    _ = (∑ i, (patterns i : ℝ)) * (K / w) ^ (a + b) := by rw [sum_mul]
    _ ≤ (n ^ b * (C * D * n ^ a)) * (K / w) ^ (a + b) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = C * D * (n ^ (a + b) * (K / w) ^ (a + b)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (placement_scale_bound hn hc hK hw (a + b))
      (mul_nonneg hC hD)

lemma placement_mean_finset_le_of_pattern_counts
    {ι : Type*} (I eligible : Finset ι) (heI : eligible ⊆ I)
    (patterns : ι → ℕ) (n w c K C D : ℝ) (a b : ℕ)
    (hn : 0 < n) (hc : 0 < c) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hw : c * n ≤ w)
    (hcard : (eligible.card : ℝ) ≤ n ^ b)
    (hpatterns : ∀ i ∈ eligible, (patterns i : ℝ) ≤ C * D * n ^ a)
    (hzero : ∀ i ∈ I, i ∉ eligible → patterns i = 0) :
    (∑ i ∈ I, (patterns i : ℝ) * (K / w) ^ (a + b)) ≤ C * D * (K / c) ^ (a + b) := by
  have hwpos : 0 < w := lt_of_lt_of_le (mul_pos hc hn) hw
  have hsum : (∑ i ∈ I, (patterns i : ℝ)) ≤ n ^ b * (C * D * n ^ a) := by
    calc
      _ = ∑ i ∈ eligible, (patterns i : ℝ) := by
        symm
        apply sum_subset heI
        intro i hi hnmem
        simp only [hzero i hi hnmem, Nat.cast_zero]
      _ ≤ ∑ _i ∈ eligible, C * D * n ^ a := sum_le_sum hpatterns
      _ = (eligible.card : ℝ) * (C * D * n ^ a) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    _ = (∑ i ∈ I, (patterns i : ℝ)) * (K / w) ^ (a + b) := by rw [sum_mul]
    _ ≤ (n ^ b * (C * D * n ^ a)) * (K / w) ^ (a + b) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = C * D * (n ^ (a + b) * (K / w) ^ (a + b)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (placement_scale_bound hn hc hK hw (a + b))
      (mul_nonneg hC hD)

lemma placement_mean_finset_le_scaled_counts
    {ι : Type*} (I eligible : Finset ι) (heI : eligible ⊆ I)
    (patterns : ι → ℕ) (n w c K A B : ℝ) (a b : ℕ)
    (hn : 0 < n) (hc : 0 < c) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : c * n ≤ w)
    (hcard : (eligible.card : ℝ) ≤ A * n ^ b)
    (hpatterns : ∀ i ∈ eligible, (patterns i : ℝ) ≤ B * n ^ a)
    (hzero : ∀ i ∈ I, i ∉ eligible → patterns i = 0) :
    (∑ i ∈ I, (patterns i : ℝ) * (K / w) ^ (a + b)) ≤ A * B * (K / c) ^ (a + b) := by
  have hwpos : 0 < w := lt_of_lt_of_le (mul_pos hc hn) hw
  have hsum : (∑ i ∈ I, (patterns i : ℝ)) ≤ (A * n ^ b) * (B * n ^ a) := by
    calc
      _ = ∑ i ∈ eligible, (patterns i : ℝ) := by
        symm
        apply sum_subset heI
        intro i hi hnmem
        simp only [hzero i hi hnmem, Nat.cast_zero]
      _ ≤ ∑ _i ∈ eligible, B * n ^ a := sum_le_sum hpatterns
      _ = (eligible.card : ℝ) * (B * n ^ a) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    _ = (∑ i ∈ I, (patterns i : ℝ)) * (K / w) ^ (a + b) := by rw [sum_mul]
    _ ≤ ((A * n ^ b) * (B * n ^ a)) * (K / w) ^ (a + b) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = A * B * (n ^ (a + b) * (K / w) ^ (a + b)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (placement_scale_bound hn hc hK hw (a + b))
      (mul_nonneg hA hB)

lemma placement_mean_finset_le_scaled_counts_extra
    {ι : Type*} (I eligible : Finset ι) (heI : eligible ⊆ I)
    (patterns : ι → ℕ) (n w c K A B : ℝ) (a b : ℕ)
    (hn : 0 < n) (hc : 0 < c) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : c * n ≤ w)
    (hcard : (eligible.card : ℝ) ≤ A * n ^ b)
    (hpatterns : ∀ i ∈ eligible, (patterns i : ℝ) ≤ B * n ^ a)
    (hzero : ∀ i ∈ I, i ∉ eligible → patterns i = 0) :
    (∑ i ∈ I, (patterns i : ℝ) * (K / w) ^ (a + b + 1)) ≤ A * B * (K / c) ^ (a + b + 1) / n := by
  have hwpos : 0 < w := lt_of_lt_of_le (mul_pos hc hn) hw
  have h := placement_mean_finset_le_scaled_counts I eligible heI patterns n w c K A B
    a b hn hc hK hA hB hw hcard hpatterns hzero
  have hratio : K / w ≤ (K / c) / n := by
    apply (le_div_iff₀ hn).mpr
    simpa only [pow_one, mul_comm] using placement_scale_bound hn hc hK hw 1
  calc
    _ = (∑ i ∈ I, (patterns i : ℝ) * (K / w) ^ (a + b)) * (K / w) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [pow_succ, mul_assoc]
    _ ≤ (A * B * (K / c) ^ (a + b)) * (K / w) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (A * B * (K / c) ^ (a + b)) * ((K / c) / n) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by rw [pow_succ]; ring

end ExistenceOfDesigns.Uniform
