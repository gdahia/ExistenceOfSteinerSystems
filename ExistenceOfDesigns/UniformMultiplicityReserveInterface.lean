/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformMultiplicityLayers

/-! # Simple reserves for bounded multiplicity demands -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- Existence of sparse reserves completing bounded multiplicity demands while avoiding prescribed
blocks. -/
def HasMultiplicitySparseReserves (r k ℓ C : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∃ R : Finset (Finset (Fin n)), R ⊆ univ.powersetCard r ∧
      HasCodegreeBound r R (δ * n) ∧
      ∀ l : Finset (Fin n) → ℕ,
        (∀ e ∈ univ.powersetCard r, l e ≤ ℓ) →
        (∀ s, s.card = r - 1 → (multiplicityDegree r univ l s : ℝ) ≤ η * n) →
      ∀ Z : Finset (Finset (Fin n)), (∀ e, e.card = r → subsetDegree Z e ≤ C) →
        ∃ U B : Finset (Finset (Fin n)), U ⊆ R ∧ B ⊆ univ.powersetCard k ∧ Disjoint B Z ∧
          ∀ e ∈ univ.powersetCard r, subsetDegree B e = l e + if e ∈ U then 1 else 0

end ExistenceOfDesigns.Uniform
