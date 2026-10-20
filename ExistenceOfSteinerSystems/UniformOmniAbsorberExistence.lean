/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerInduction
public import ExistenceOfSteinerSystems.UniformRefinerFirstFlat
public import ExistenceOfSteinerSystems.UniformRefinerLowerFlat
public import ExistenceOfSteinerSystems.UniformSparseLabeledRefiners

/-! # Quantitative labeled omni-absorbers in every positive uniformity -/

@[expose] public section
namespace SteinerSystems.Uniform

/-- Dense and sparse labeled omni-absorbers exist with fixed participation
and logarithmic support multiplicity for every positive uniformity. -/
theorem has_dense_sparse_omni (r k μ : ℕ) (hr : 0 < r) (hrk : r < k) :
    HasDenseSparseOmni r k μ :=
  has_dense_sparse_omni_of_flat_refinement
    (fun r k μ b hr hk hb hμ => has_first_flat_refinement r k μ b hb hr hk hμ)
    (fun r k i μ b hi hir hk hb hμ ho =>
      lower_flat_refinement_of_omni r k i μ b hi hir hk hμ hb ho)
    r k μ hr hrk

/-- The labeled sparse-refiner prerequisites follow from the omni-absorber
construction with input multiplicity one. -/
theorem has_sparse_labeled_refiners (r k : ℕ) (hr : 0 < r) (hrk : r < k) :
    HasSparseLabeledRefiners r k :=
  (has_dense_sparse_omni r k 1 hr hrk).hasSparseLabeledRefiners hrk.le

end SteinerSystems.Uniform
