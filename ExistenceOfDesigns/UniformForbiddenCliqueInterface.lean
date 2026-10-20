/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformProofObligations

/-! # Robust packings avoiding a bounded-incidence block family -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- The tolerance for deleted edges is independent of the required leftover
accuracy. Forbidden blocks have bounded incidence at every `r`-edge. -/
def HasForbiddenRobustCliquePackings (r k C : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard r →
      HasCodegreeBound r F (ε * n) →
    ∀ Z : Finset (Finset (Fin n)), (∀ e, e.card = r → subsetDegree Z e ≤ C) →
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ univ.powersetCard r \ F ∧ IsDecomposition r k P B ∧ Disjoint B Z ∧
        HasCodegreeBound r ((univ.powersetCard r \ F) \ P) (η * n)

end ExistenceOfDesigns.Uniform
