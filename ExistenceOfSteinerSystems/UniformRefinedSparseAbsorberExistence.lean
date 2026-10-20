/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinedSparseAbsorberAsymptotics
public import ExistenceOfSteinerSystems.UniformFiniteAbsorberExistence

/-! # Sparse universal absorbers with a fixed bounded-incidence block family -/

@[expose] public section
namespace SteinerSystems.Uniform

/-- The block family is fixed before selecting the divisible leftover, and its
edge-incidence bound is fixed before the requested absorber density. -/
theorem has_refined_sparse_absorbers (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k) :
    HasRefinedSparseAbsorbers r k :=
  (has_refined_sparse_refiners r k hr hrk).hasRefinedSparseAbsorbers
    (by omega) hrk.le (has_finite_absorbers r k (by omega) hrk.le)

end SteinerSystems.Uniform
