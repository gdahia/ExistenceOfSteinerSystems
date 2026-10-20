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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop

/-! # Mixed incidence loads for simultaneous rooted embeddings -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Count copies with the prescribed old vertices and prescribed new vertices. -/
def mixedDegree (I : Finset ι) (root fresh : ι → Finset α)
    (J U : Finset α) : ℕ :=
  (I.filter (fun i => J ⊆ root i ∧ U ⊆ fresh i)).card

lemma mixedDegree_insert {I : Finset ι} {i : ι} (hi : i ∉ I)
    (root fresh : ι → Finset α) (J U : Finset α) :
    mixedDegree (insert i I) root fresh J U = mixedDegree I root fresh J U +
      if J ⊆ root i ∧ U ⊆ fresh i then 1 else 0 := by
  simp only [mixedDegree, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hmem => hi (mem_filter.mp hmem).1)]
  · simp

omit [DecidableEq ι] in
lemma mixedDegree_mono {I K : Finset ι} (hIK : I ⊆ K)
    (root fresh : ι → Finset α) (J U : Finset α) :
    mixedDegree I root fresh J U ≤ mixedDegree K root fresh J U :=
  card_le_card (filter_subset_filter _ hIK)

omit [DecidableEq ι] in
/-- Double-count mixed incidences by their labeled copies. -/
lemma sum_mixedDegree (V : Finset α) (I : Finset ι)
    (root fresh : ι → Finset α) (l : ℕ)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V) (J : Finset α) :
    (∑ U ∈ V.powersetCard l, mixedDegree I root fresh J U) =
      ∑ i ∈ I, if J ⊆ root i then (fresh i).card.choose l else 0 := by
  simp only [mixedDegree, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hJ : J ⊆ root i
  · simp only [hJ, true_and, ite_true]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have heq : (V.powersetCard l).filter (· ⊆ fresh i) = (fresh i).powersetCard l := by
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨h.1.trans (hfresh i hi), h.2⟩, h.1⟩⟩
    rw [heq, card_powersetCard]
    simp
  · simp [hJ]

omit [DecidableEq ι] in
lemma sum_mixedDegree_le (V : Finset α) (I : Finset ι)
    (root fresh : ι → Finset α) (l N : ℕ)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V)
    (hsize : ∀ i ∈ I, (fresh i).card ≤ N) (J : Finset α) :
    (∑ U ∈ V.powersetCard l, mixedDegree I root fresh J U) ≤
      (I.filter (fun i => J ⊆ root i)).card * N.choose l := by
  rw [sum_mixedDegree V I root fresh l hfresh J]
  calc
    _ ≤ ∑ i ∈ I, if J ⊆ root i then N.choose l else 0 := by
      apply sum_le_sum
      intro i hi
      split_ifs
      · exact Nat.choose_le_choose l (hsize i hi)
      · rfl
    _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul]

omit [DecidableEq ι] in
/-- Saturated mixed-incidence constraints occupy only a controlled number of subsets. -/
lemma card_saturated_mixedDegree_mul_le (V : Finset α) (I : Finset ι)
    (root fresh : ι → Finset α) (l N T : ℕ)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V)
    (hsize : ∀ i ∈ I, (fresh i).card ≤ N) (J : Finset α) :
    ((V.powersetCard l).filter (fun U => T ≤ mixedDegree I root fresh J U)).card * T ≤
      (I.filter (fun i => J ⊆ root i)).card * N.choose l := by
  calc
    _ = ∑ _U ∈ (V.powersetCard l).filter (fun U => T ≤ mixedDegree I root fresh J U), T := by
      rw [sum_const, smul_eq_mul]
    _ ≤ ∑ U ∈ (V.powersetCard l).filter (fun U => T ≤ mixedDegree I root fresh J U),
        mixedDegree I root fresh J U := by
      exact sum_le_sum (fun _ hU => (mem_filter.mp hU).2)
    _ ≤ ∑ U ∈ V.powersetCard l, mixedDegree I root fresh J U :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := sum_mixedDegree_le V I root fresh l N hfresh hsize J

end ExistenceOfDesigns.Uniform
