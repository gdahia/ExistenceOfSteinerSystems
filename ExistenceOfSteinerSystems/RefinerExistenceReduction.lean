/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.ExistenceReduction
public import ExistenceOfSteinerSystems.FiniteAbsorberExistence
public import ExistenceOfSteinerSystems.RobustCliquePacking
public import ExistenceOfSteinerSystems.SparseAbsorberAsymptotics

/-!
# Reduction of existence to sparse pair refiners

Finite absorbers and robust clique packings combine with sparse refiners to
give the general existence theorem.
-/

@[expose] public section

namespace SteinerSystems

open Filter

/-- Sparse pair refiners give existence at every sufficiently large admissible order. -/
theorem eventually_exists_of_sparse_pair_refiners_of_admissible (k : ℕ) (hk : 3 ≤ k)
    (href : HasSparsePairRefiners k) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  exact eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible k hk
    (href.hasSparseAbsorbers (has_finite_absorbers k hk)) (has_robust_clique_packings k hk)

/-- Sparse pair refiners suffice for the congruence version of existence. -/
theorem eventually_exists_of_sparse_pair_refiners (k : ℕ) (hk : 3 ≤ k)
    (href : HasSparsePairRefiners k) :
    ∀ᶠ n : ℕ in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  exact eventually_exists_of_sparse_absorbers_of_robust_packings k hk
    (href.hasSparseAbsorbers (has_finite_absorbers k hk)) (has_robust_clique_packings k hk)

end SteinerSystems
