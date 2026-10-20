/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformAbsorption
public import ExistenceOfSteinerSystems.UniformSparsity
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Asymptotic interfaces for uniform design existence

These are propositions whose proofs are supplied by the separate packing,
reserve and sparse absorber constructions.
-/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter

/-- Sparse inputs have universal absorbers of arbitrarily small relative codegree. -/
def HasSparseAbsorbers (r k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard r →
      HasCodegreeBound r X (ρ*n) →
      ∃ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard r ∧
        IsAbsorber r k A X ∧ HasCodegreeBound r A (ε*n)

/-- The deletion tolerance is fixed before choosing the desired packing accuracy. -/
def HasRobustCliquePackings (r k : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard r →
      HasCodegreeBound r F (ε*n) →
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ univ.powersetCard r \ F ∧ IsDecomposition r k P B ∧
        HasCodegreeBound r ((univ.powersetCard r \ F) \ P) (η*n)

/-- A reserve of any positive density completes all sufficiently sparse leftovers. -/
def HasSparseReserves (r k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∃ R : Finset (Finset (Fin n)), R ⊆ univ.powersetCard r ∧
      HasCodegreeBound r R (δ*n) ∧
      ∀ L : Finset (Finset (Fin n)), L ⊆ univ.powersetCard r →
        Disjoint L R → HasCodegreeBound r L (η*n) →
        ∃ Q B : Finset (Finset (Fin n)), L ⊆ Q ∧ Q ⊆ L ∪ R ∧
          IsDecomposition r k Q B

end SteinerSystems.Uniform
