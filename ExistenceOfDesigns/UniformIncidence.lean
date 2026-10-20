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
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

/-! # Integer incidence for uniform clique decompositions -/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The integer clique-incidence map, with zero coordinates off the `r`-sets. -/
def integralCliqueIncidence (r k : ℕ) : (Finset α → ℤ) →ₗ[ℤ] (Finset α → ℤ) where
  toFun w e := ∑ b ∈ univ.powersetCard k, if e ∈ b.powersetCard r then w b else 0
  map_add' w z := by
    ext e
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    split_ifs <;> simp
  map_smul' c w := by
    ext e
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl
    intro b hb
    split_ifs <;> simp

lemma integralCliqueIncidence_single (r k : ℕ) {b : Finset α} (hb : b.card = k) :
    integralCliqueIncidence r k (Pi.single b 1) = ∑ e ∈ b.powersetCard r, Pi.single e 1 := by
  ext e
  change (∑ c ∈ univ.powersetCard k,
    if e ∈ c.powersetCard r then Pi.single b 1 c else 0) = _
  rw [sum_eq_single b]
  · simp [Pi.single_apply]
  · intro c hc hcb
    simp [hcb]
  · intro h
    exact False.elim (h (mem_powersetCard.mpr ⟨subset_univ _, hb⟩))

end ExistenceOfDesigns.Uniform
