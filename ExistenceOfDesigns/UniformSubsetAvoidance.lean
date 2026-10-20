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

/-! # Choosing a fixed-size set avoiding forbidden subsets -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Union bound over forbidden subsets, with the exact number of extensions. -/
lemma card_subsets_containing_bad_le (V : Finset α) (N : ℕ)
    (bad : Finset (Finset α)) (hbad : ∀ t ∈ bad, t ⊆ V) :
    ((V.powersetCard N).filter (fun S => ∃ t ∈ bad, t ⊆ S)).card ≤ ∑ t ∈ bad, (V.card -
        t.card).choose (N - t.card) := by
  have heq : (V.powersetCard N).filter (fun S => ∃ t ∈ bad, t ⊆ S) =
      bad.biUnion (fun t => (V.powersetCard N).filter (t ⊆ ·)) := by
    ext S
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hS, t, ht, htS⟩
      exact ⟨t, ht, hS, htS⟩
    · rintro ⟨t, ht, hS, htS⟩
      exact ⟨hS, t, ht, htS⟩
  rw [heq]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro t ht
  by_cases hNt : t.card ≤ N
  · exact (card_filter_powersetCard_subset t V N (hbad t ht) hNt).le
  · have hz : (V.powersetCard N).filter (t ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro S hS htS
      exact hNt ((card_le_card htS).trans_eq (mem_powersetCard.mp hS).2)
    simp [hz]

omit [DecidableEq α] in
/-- A positive union-bound margin supplies a set containing no forbidden subset. -/
theorem exists_subset_avoiding (V : Finset α) (N : ℕ)
    (bad : Finset (Finset α)) (hbad : ∀ t ∈ bad, t ⊆ V)
    (hbudget : (∑ t ∈ bad, (V.card - t.card).choose (N - t.card)) < V.card.choose N) :
    ∃ S ⊆ V, S.card = N ∧ ∀ t ∈ bad, ¬ t ⊆ S := by
  classical
  have hlt : ((V.powersetCard N).filter (fun S => ∃ t ∈ bad, t ⊆ S)).card <
      (V.powersetCard N).card := by
    rw [card_powersetCard]
    exact (card_subsets_containing_bad_le V N bad hbad).trans_lt hbudget
  obtain ⟨S, hS, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨S, (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2, ?_⟩
  intro t ht htS
  exact hnot (mem_filter.mpr ⟨hS, t, ht, htS⟩)

/-- A uniform family of forbidden `l`-sets rules out at most this many `N`-sets. -/
lemma card_subsets_containing_uniform_bad_le (V : Finset α) (N l : ℕ)
    (bad : Finset (Finset α)) (hbad : bad ⊆ V.powersetCard l) :
    ((V.powersetCard N).filter (fun S => ∃ t ∈ bad, t ⊆ S)).card ≤ bad.card * V.card ^ (N - l) := by
  calc
    _ ≤ ∑ t ∈ bad, (V.card - t.card).choose (N - t.card) :=
      card_subsets_containing_bad_le V N bad
        (fun t ht => (mem_powersetCard.mp (hbad ht)).1)
    _ ≤ ∑ _t ∈ bad, V.card ^ (N - l) := by
      apply sum_le_sum
      intro t ht
      rw [(mem_powersetCard.mp (hbad ht)).2]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = _ := by simp

omit [DecidableEq ι] in
omit [DecidableEq α] in
/-- A union bound can be applied separately to finitely many ranks or kinds of obstruction. -/
theorem exists_subset_avoiding_families (V : Finset α) (N : ℕ)
    (I : Finset ι) (bad : ι → Finset (Finset α)) (rank : ι → ℕ)
    (hbad : ∀ i ∈ I, bad i ⊆ V.powersetCard (rank i))
    (hbudget : (∑ i ∈ I, (bad i).card * V.card ^ (N - rank i)) < V.card.choose N) :
    ∃ S ⊆ V, S.card = N ∧ ∀ i ∈ I, ∀ t ∈ bad i, ¬ t ⊆ S := by
  classical
  let obstruct := fun i => (V.powersetCard N).filter (fun S => ∃ t ∈ bad i, t ⊆ S)
  have hle : (I.biUnion obstruct).card ≤ ∑ i ∈ I, (bad i).card * V.card ^ (N - rank i) := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i hi
    exact card_subsets_containing_uniform_bad_le V N (rank i) (bad i) (hbad i hi)
  have hlt : (I.biUnion obstruct).card < (V.powersetCard N).card := by
    rw [card_powersetCard]
    exact hle.trans_lt hbudget
  obtain ⟨S, hS, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨S, (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2, ?_⟩
  intro i hi t ht htS
  exact hnot (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hS, t, ht, htS⟩⟩)

end ExistenceOfDesigns.Uniform
