/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDesignExistenceReduction
public import ExistenceOfDesigns.UniformRefinedSparseAbsorberExistence
public import ExistenceOfDesigns.UniformMultiplicityReserveExistence
public import ExistenceOfDesigns.UniformMultiplicityPacking

/-! # The existence conjecture for designs of arbitrary fixed index -/

@[expose] public section
namespace Hypergraph
open Filter

/-- **The existence conjecture for combinatorial designs.** For fixed
`2 ≤ r < k` and positive index `ℓ`, every sufficiently large order satisfying
all binomial divisibility conditions admits a simple design: each `r`-set
belongs to exactly `ℓ` distinct blocks of size `k`. -/
theorem eventually_exists_isDesign_of_admissible
    (r k ℓ : ℕ) (hr : 2 ≤ r) (hrk : r < k) (hℓ : 0 < ℓ) :
    ∀ᶠ n : ℕ in atTop, ExistenceOfDesigns.Uniform.IsMultiplicityAdmissible r k ℓ n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsDesign r k ℓ :=
  ExistenceOfDesigns.Uniform.eventually_exists_design_of_multiplicity_prerequisites r k ℓ
    (by omega) hrk.le (by omega)
    (ExistenceOfDesigns.Uniform.has_refined_sparse_absorbers r k hr hrk)
    (fun C => ExistenceOfDesigns.Uniform.has_robust_multiplicity_packings r k ℓ C hr hrk)
    (fun C => ExistenceOfDesigns.Uniform.has_multiplicity_sparse_reserves r k hr hrk ℓ C)

end Hypergraph
