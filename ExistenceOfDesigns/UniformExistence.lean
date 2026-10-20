/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerExistenceReduction
public import ExistenceOfDesigns.UniformRefinerEmbeddingExistence

/-! # Existence of Steiner systems at every sufficiently large admissible order -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform

/-- Sparse simple refiners exist in every uniformity at least two. -/
theorem has_sparse_refiners (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k) :
    HasSparseRefiners r k :=
  (has_sparse_labeled_refiners r k (by omega) hrk).toSimple hrk.le
    (fun C N hC hN => has_sparse_refiner_embeddings r C N hr hC hN)

/-- Sparse universal absorbers exist in every uniformity at least two. -/
theorem has_sparse_absorbers (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k) :
    HasSparseAbsorbers r k :=
  (has_sparse_refiners r k hr hrk).hasSparseAbsorbers (by omega)
    (has_finite_absorbers r k (by omega) hrk.le)

end ExistenceOfDesigns.Uniform

namespace Hypergraph
open Filter

/-- **Existence of Steiner systems.** For every `0 < r ≤ k`, every sufficiently
large order satisfying all binomial divisibility conditions admits an `S(r,k,n)`. -/
theorem eventually_exists_isSteinerSystemOf_of_admissible
    (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    ∀ᶠ n : ℕ in atTop, ExistenceOfDesigns.Uniform.IsAdmissible r k n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystemOf r k :=
  ExistenceOfDesigns.Uniform.eventually_exists_of_refiner_embeddings r k hr hrk
    (fun hr₂ C N hC hN => ExistenceOfDesigns.Uniform.has_sparse_refiner_embeddings r C N hr₂ hC hN)

end Hypergraph
