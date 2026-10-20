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

/-! # The fixed-center, old-pool, and fresh-pool parts of a constraint -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma placement_fixed_part (s Y Z : Finset α) :
    s \ (Z \ Y) = (s \ Z) ∪ (s ∩ Y) := by
  ext x
  simp only [mem_sdiff, mem_union, mem_inter]
  constructor
  · rintro ⟨hs, h⟩
    by_cases hZ : x ∈ Z
    · exact Or.inr ⟨hs, Classical.byContradiction (fun hY => h ⟨hZ, hY⟩)⟩
    · exact Or.inl ⟨hs, hZ⟩
  · rintro (⟨hs, hnZ⟩ | ⟨hs, hY⟩)
    · exact ⟨hs, fun h => hnZ h.1⟩
    · exact ⟨hs, fun h => h.2 hY⟩

lemma placement_parts_card (s Y Z : Finset α) (hYZ : Y ⊆ Z) :
    (s \ Z).card + (s ∩ Y).card + (s.subtype (· ∈ Z \ Y)).card = s.card := by
  have hd : Disjoint (s \ Z) (s ∩ Y) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (hYZ (mem_inter.mp hx').2)
  have hc := card_sdiff_add_card_inter s (Z \ Y)
  rw [placement_fixed_part s Y Z, card_union_of_disjoint hd] at hc
  rw [card_subtype]
  convert hc using 1
  congr 1

lemma placement_center_compatible {κ : Type*}
    (s Y Z S : Finset α) (E : Finset κ) (t : κ → Finset α)
    (htZ : ∀ q ∈ E, t q ⊆ Z) :
    (E.filter (fun q => s \ (Z \ Y) ⊆ S ∪ t q)).Nonempty → s \ Z ⊆ S := by
  rintro ⟨q, hq⟩
  obtain ⟨hqE, hq⟩ := mem_filter.mp hq
  intro x hx
  obtain ⟨hxs, hxZ⟩ := mem_sdiff.mp hx
  have hxroot := hq (mem_sdiff.mpr ⟨hxs, fun hxZY => hxZ (mem_sdiff.mp hxZY).1⟩)
  exact (mem_union.mp hxroot).resolve_right (fun hxt => hxZ (htZ q hqE hxt))

end ExistenceOfDesigns.Uniform
