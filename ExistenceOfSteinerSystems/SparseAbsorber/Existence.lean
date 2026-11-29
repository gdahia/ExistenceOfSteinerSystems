/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Asymptotics
import ExistenceOfSteinerSystems.FiniteAbsorber.Existence
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.Existence
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.Sparse
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Sparse universal absorbers for clique decompositions

## Main statements

* `has_sparse_absorbers_of_finite`: finite absorbers can be placed with relative maximum degree
  at most `ε`, uniformly over the divisible subgraphs of a graph of relative maximum degree
  `(ε / 2 ^ (2 ^ 11 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)`.
* `has_sparse_absorbers`: sparse absorbers exist for every clique size at least three.
-/

public section
namespace ExistenceOfSteinerSystems

/-- Finite absorbers can be placed with relative maximum degree at most `ε`, uniformly over every
divisible subgraph of an input graph of relative maximum degree
`(ε / 2 ^ (2 ^ 11 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)` on at least the inverse of that many vertices. -/
theorem has_sparse_absorbers_of_finite (k : ℕ) (hk : 3 ≤ k)
    (hfinite : HasFiniteAbsorbers k) : HasSparseAbsorbers k :=
  ((has_weak_pair_refine_down k hk).toSparse hk).hasSparseAbsorbers (by grind) hfinite

/-- Sparse universal absorbers, with the explicit density and threshold of `HasSparseAbsorbers`,
exist for every clique size at least three. -/
theorem has_sparse_absorbers (k : ℕ) (hk : 3 ≤ k) : HasSparseAbsorbers k :=
  has_sparse_absorbers_of_finite k hk (has_finite_absorbers k hk)

end ExistenceOfSteinerSystems
