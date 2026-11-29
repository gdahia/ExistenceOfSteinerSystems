/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.WeakStep
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.ThreePhase
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Existence of finite weak pair refiners

## Main statements

* `has_weak_pair_refine_down`: every clique size at least three admits bounded-degree refinement
  steps that halve the vertex set supporting the remainder.
-/

public section
namespace ExistenceOfSteinerSystems

/-- Every clique size at least three admits bounded-degree refinement steps
that halve the vertex set supporting a bounded-multiplicity remainder. -/
theorem has_weak_pair_refine_down (k : ℕ) (hk : 3 ≤ k) : HasWeakPairRefineDown k :=
  weak_refine_down_of_star_phase k (starPhaseConstant k) hk (pairStarRefinementStep k hk)

end ExistenceOfSteinerSystems
