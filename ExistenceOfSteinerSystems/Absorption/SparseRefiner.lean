/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Asymptotics
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.WeakStep
public import Mathlib.Order.Filter.AtTopBot.Defs
import ExistenceOfSteinerSystems.Absorption.Existence
import ExistenceOfSteinerSystems.FiniteAbsorber.Existence
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.Sparse
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Existence from sparse pair refiners

Finite absorbers and robust clique packings combine with sparse refiners to give the general
existence theorem. The finite weak refine-down step supplies the sparse refiners.

## Main statements

* `ExistenceOfSteinerSystems.eventually_exists_of_sparse_pair_refiners_of_admissible`: sparse pair
  refiners give a Steiner system at every large admissible order.
* `ExistenceOfSteinerSystems.eventually_exists_of_weak_pair_refine_down_of_admissible`: the same
  from the finite weak refine-down step.
-/

public section

namespace ExistenceOfSteinerSystems

open Filter

/-- Sparse pair refiners give existence at every sufficiently large admissible order. -/
theorem eventually_exists_of_sparse_pair_refiners_of_admissible (k : ℕ) (hk : 3 ≤ k)
    (href : HasSparsePairRefiners k) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  exact eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible k hk
    (href.hasSparseAbsorbers (by grind) (has_finite_absorbers k hk))
    (has_robust_clique_packings k hk)

/-- Sparse pair refiners suffice for the congruence version of existence. -/
private theorem eventually_exists_of_sparse_pair_refiners (k : ℕ) (hk : 3 ≤ k)
    (href : HasSparsePairRefiners k) :
    ∀ᶠ n : ℕ in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  exact eventually_exists_of_sparse_absorbers_of_robust_packings k hk
    (href.hasSparseAbsorbers (by grind) (has_finite_absorbers k hk))
    (has_robust_clique_packings k hk)

/-- Finite refine-down gives existence for every sufficiently large admissible order. -/
theorem eventually_exists_of_weak_pair_refine_down_of_admissible (k : ℕ) (hk : 3 ≤ k)
    (h : HasWeakPairRefineDown k) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k :=
  eventually_exists_of_sparse_pair_refiners_of_admissible k hk (h.toSparse hk)

/-- All asymptotic and absorption steps follow from the finite refine-down step. -/
private theorem eventually_exists_of_weak_pair_refine_down (k : ℕ) (hk : 3 ≤ k)
    (h : HasWeakPairRefineDown k) :
    ∀ᶠ n : ℕ in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k :=
  eventually_exists_of_sparse_pair_refiners k hk (h.toSparse hk)

end ExistenceOfSteinerSystems
