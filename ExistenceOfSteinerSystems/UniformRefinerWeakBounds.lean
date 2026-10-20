/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerWeakStep
public import ExistenceOfSteinerSystems.UniformRefinerLogBudget

/-! # Shrinking refinement with uniform logarithmic multiplicity bounds -/

@[expose] public section
namespace SteinerSystems.Uniform

/-- Both density regimes use fixed participation and logarithmic multiplicity
constants, independently of the requested output density. -/
def HasDenseSparseWeakRefinement (r k μ : ℕ) : Prop :=
  ∃ C L : ℕ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ,
    WeakRefinementStepWithMultiplicity r k C μ n₀ (refinerLogBudget C L)
      (fun n => μ * n) (fun n => A * n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      WeakRefinementStepWithMultiplicity r k C μ n₁ (refinerLogBudget C L)
        (fun n => ρ * n) (fun n => ε * n)

end SteinerSystems.Uniform
