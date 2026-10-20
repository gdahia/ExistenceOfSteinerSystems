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

/-!
# Flattening finite extensions

A nested pair of finite extensions is a single finite extension, fixing the
original vertices. Graphs and block families can be transported along it.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset

variable (α : Type*) (N M : ℕ)

/-- Flatten two extensions while fixing the old vertices. -/
def flattenExtension : (α ⊕ Fin N) ⊕ Fin M ≃ α ⊕ Fin (N + M) :=
  (Equiv.sumAssoc α (Fin N) (Fin M)).trans (Equiv.sumCongr (Equiv.refl α) finSumFinEquiv)

@[simp] lemma flattenExtension_old (a : α) :
    flattenExtension α N M (Sum.inl (Sum.inl a)) = Sum.inl a := rfl

lemma flattenExtension_map_old (s : Finset α) :
    ((s.map Function.Embedding.inl).map Function.Embedding.inl).map
      (flattenExtension α N M).toEmbedding = s.map Function.Embedding.inl := by
  rw [map_map, map_map]
  rfl

lemma flattenExtension_fresh (x : (α ⊕ Fin N) ⊕ Fin M)
    (hx : ∀ a, x ≠ Sum.inl (Sum.inl a)) :
    ∃ v, flattenExtension α N M x = Sum.inr v := by
  rcases x with (a | b) | c
  · exact False.elim (hx a rfl)
  · exact ⟨finSumFinEquiv (Sum.inl b), rfl⟩
  · exact ⟨finSumFinEquiv (Sum.inr c), rfl⟩

end ExistenceOfDesigns
