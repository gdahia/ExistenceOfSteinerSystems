/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.Absorption
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Interfaces for the remaining existence proof

These predicates state the outstanding proof obligations. They are not
axioms or assertions that the obligations have been discharged.

Integral decompositions and finite switching gadgets yield finite absorbers.
Efficient refinement turns finite absorbers into sparse universal absorbers.
Robust approximate packing is independent of those constructions. The last
two properties, together with the proved reserve theorem, imply existence.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset Filter

/-- The integral clique-design lattice contains every divisible graph. -/
def HasIntegralDecompositions (k : ℕ) : Prop :=
  ∀ n : ℕ, k + 2 ≤ n →
    ∀ L : Finset (Finset (Fin n)), L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
      ∃ w : Finset (Fin n) → ℤ, ∀ e ∈ univ.powersetCard 2,
        (∑ b ∈ univ.powersetCard k, if e ⊆ b then w b else 0) =
          if e ∈ L then 1 else 0

/-- Each divisible graph has an absorber on finitely many additional vertices. -/
def HasFiniteAbsorbers (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ L : Finset (Finset (Fin n)),
    L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
      ∃ N : ℕ, ∃ A : Finset (Finset (Fin n ⊕ Fin N)),
        (∀ e ∈ A, ∃ v, Sum.inr v ∈ e) ∧
        (∃ B, IsPairDecomposition k A B) ∧
        ∃ B, IsPairDecomposition k
          (A ∪ L.map (mapEmbedding Function.Embedding.inl).toEmbedding) B

/-- Every sufficiently sparse graph has a universal absorber of arbitrarily
small relative maximum degree, within the same complete graph. -/
def HasSparseAbsorbers (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard 2 →
      (∀ v, (Pseudorandom.degree X v : ℝ) ≤ ρ * n) →
      ∃ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 ∧
        IsAbsorber k A X ∧ ∀ v, (Pseudorandom.degree A v : ℝ) ≤ ε * n

/-- A fixed deletion tolerance suffices for every desired packing accuracy.
The quantifier order prevents a circular choice of reserve density and error. -/
def HasRobustCliquePackings (k : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard 2 →
      (∀ v, (Pseudorandom.degree F v : ℝ) ≤ ε * n) →
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ univ.powersetCard 2 \ F ∧ IsPairDecomposition k P B ∧
        ∀ v, (Pseudorandom.degree ((univ.powersetCard 2 \ F) \ P) v : ℝ) ≤ η * n

end ExistenceOfDesigns
