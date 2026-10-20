/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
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

/-! # Constantly many sparse layers for linearly bounded incidence -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter

lemma exists_sparse_layer_budget (b : ℕ) (A γ : ℝ) (hγ : 0 < γ) :
    ∃ L q : ℕ, 0 < L ∧ 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∀ D : ℕ,
      0 < D → (D : ℝ) ≤ A*n →
      0 < D/L+1 ∧ ((D/L+1 : ℕ) : ℝ) ≤ γ*n ∧
      b*D < q*(D/L+1) ∧ D/L+1 ≤ 2*D := by
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (2*A/γ))
  have hLpos : 0 < L := by exact_mod_cast (lt_of_le_of_lt (by norm_num : (0:ℝ) ≤ 1)
    ((le_max_left _ _).trans_lt hL))
  have hAL : 2*A ≤ γ*(L:ℝ) := by
    have hh := (le_max_right 1 (2*A/γ)).trans_lt hL
    have := (div_lt_iff₀ hγ).mp hh
    nlinarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2/γ)
  refine ⟨L, (b+1)*L, hLpos, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro D hD hDsmall
  have hnlarge : (2:ℝ) ≤ γ*n := by
    have hh : 2/γ < (n:ℝ) := hn₀.trans_le (Nat.cast_le.mpr hn)
    have := (div_lt_iff₀ hγ).mp hh
    nlinarith
  have hdivreal : ((D/L:ℕ):ℝ) ≤ (γ/2)*(n:ℝ) := by
    have hle : (D:ℝ) / L ≤ (γ/2)*(n:ℝ) := by
      apply (div_le_iff₀ (by exact_mod_cast hLpos)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hAL (Nat.cast_nonneg n)]
    exact Nat.cast_div_le.trans hle
  have hquot : D < L*(D/L+1) := by
    have hmod := Nat.mod_lt D hLpos
    have hdecomp := Nat.mod_add_div D L
    nlinarith
  refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · have hmul := Nat.mul_le_mul_left b hquot.le
    have hp : 0 < L*(D/L+1) := Nat.mul_pos hLpos (Nat.succ_pos _)
    nlinarith
  · have := Nat.div_le_self D L
    omega

end ExistenceOfDesigns.Uniform
