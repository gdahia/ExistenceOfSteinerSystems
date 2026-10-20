/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformOmniAbsorberExistence
public import ExistenceOfSteinerSystems.UniformRefinerSimpleReduction
public import ExistenceOfSteinerSystems.UniformFiniteAbsorberExistence
public import ExistenceOfSteinerSystems.UniformReserveExistence
public import ExistenceOfSteinerSystems.UniformRobustCliquePacking
public import ExistenceOfSteinerSystems.UniformExistenceReduction
public import ExistenceOfSteinerSystems.UniformBoundaryCases

/-! # Completing design existence from private sparse refiner embeddings -/

@[expose] public section
namespace SteinerSystems.Uniform
open Filter

theorem eventually_exists_of_sparse_refiner_embeddings
    (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k)
    (hembed : ∀ C N, 0 < C → 0 < N → HasSparseRefinerEmbeddings r C N) :
    ∀ᶠ n : ℕ in atTop, IsAdmissible r k n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystemOf r k := by
  have hrpos : 0 < r := by omega
  have href := (has_sparse_labeled_refiners r k hrpos hrk).toSimple hrk.le hembed
  have habs := href.hasSparseAbsorbers hrpos (has_finite_absorbers r k hrpos hrk.le)
  exact eventually_exists_of_absorbers_reserves_packings r k hrpos hrk.le habs
    (has_sparse_reserves r k hr hrk) (has_robust_clique_packings r k hr hrk)

/-- The boundary cases need no asymptotic construction. -/
theorem eventually_exists_of_refiner_embeddings
    (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (hembed : 2 ≤ r → ∀ C N, 0 < C → 0 < N → HasSparseRefinerEmbeddings r C N) :
    ∀ᶠ n : ℕ in atTop, IsAdmissible r k n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystemOf r k := by
  by_cases hself : r = k
  · subst k
    exact Filter.Eventually.of_forall (fun n _ => Hypergraph.exists_isSteinerSystemOf_self r n hr)
  · by_cases hone : r = 1
    · subst r
      exact Filter.Eventually.of_forall (fun n hn =>
        Hypergraph.exists_isSteinerSystemOf_one k n (by omega) hn)
    · have hr2 : 2 ≤ r := by omega
      exact eventually_exists_of_sparse_refiner_embeddings r k hr2 (by omega) (hembed hr2)

end SteinerSystems.Uniform
