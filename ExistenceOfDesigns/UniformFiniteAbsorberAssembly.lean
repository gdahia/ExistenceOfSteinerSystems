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

/-! # Relabeling port occurrences in uniform signed absorbers

Integer pushforward, private-support disjointness, and map composition are
independent of uniformity and are reused from the existing assembly module.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α β : Type*}

/-- An injective port selection induces an injection between the dependent
edge-occurrence and block-occurrence types. -/
def indexedPortEmbedding {I : Type*} {r : ℕ} {root : I → Finset α}
    (B : I → Finset (Finset β))
    (port : ∀ i, {e // e ∈ (root i).powersetCard r} → Finset β)
    (hmem : ∀ i e, port i e ∈ B i) (hinj : ∀ i, Function.Injective (port i)) :
    (Σ i : I, {e // e ∈ (root i).powersetCard r}) ↪
      (Σ i : I, {b // b ∈ B i}) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) (fun i =>
    ⟨fun e => ⟨port i e, hmem i e⟩, fun _e _f h => hinj i (congrArg Subtype.val h)⟩)

end ExistenceOfDesigns.Uniform
