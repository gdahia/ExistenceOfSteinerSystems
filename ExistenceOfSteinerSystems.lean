/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Absorption.Existence
public import ExistenceOfSteinerSystems.Absorption.IterationThreshold
public import ExistenceOfSteinerSystems.Absorption.Reduction
public import ExistenceOfSteinerSystems.Absorption.SparseRefiner
public import ExistenceOfSteinerSystems.ApproximatePacking.Robust
public import ExistenceOfSteinerSystems.CliqueDecomposition.Counts
public import ExistenceOfSteinerSystems.CliqueDecomposition.Divisibility
public import ExistenceOfSteinerSystems.CliqueDecomposition.Gluing
public import ExistenceOfSteinerSystems.CliqueDecomposition.IncidenceSum
public import ExistenceOfSteinerSystems.CliqueDecomposition.IncidenceVector
public import ExistenceOfSteinerSystems.CliqueDecomposition.Map
public import ExistenceOfSteinerSystems.CliqueDecomposition.OfIncidenceVector
public import ExistenceOfSteinerSystems.CompleteGraph
public import ExistenceOfSteinerSystems.Embedding.FinsetPairEquiv
public import ExistenceOfSteinerSystems.Embedding.Fresh
public import ExistenceOfSteinerSystems.Embedding.RootRelabeling
public import ExistenceOfSteinerSystems.FiniteAbsorber.Existence
public import ExistenceOfSteinerSystems.Gluing.Graph
public import ExistenceOfSteinerSystems.Gluing.GraphFamily
public import ExistenceOfSteinerSystems.IntegerSpan.Characterization
public import ExistenceOfSteinerSystems.IntegerSpan.Map
public import ExistenceOfSteinerSystems.IntegerSpan.SignedCliqueSum
public import ExistenceOfSteinerSystems.Reserve.Random
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraphMap
public import ExistenceOfSteinerSystems.SparseAbsorber.Existence
public import ExistenceOfSteinerSystems.SplittingFamily.CliqueCopies
public import ExistenceOfSteinerSystems.SplittingFamily.EdgeCopyPairing
public import ExistenceOfSteinerSystems.SplittingFamily.IncidenceVector
public import ExistenceOfSteinerSystems.SplittingFamily.Intersections
public import ExistenceOfSteinerSystems.SplittingFamily.OldVertices
public import ExistenceOfSteinerSystems.SplittingFamily.Signed
public import ExistenceOfSteinerSystems.SplittingFamily.SignedIntersections
public import ExistenceOfSteinerSystems.Switch.Cancellation.Blocks
public import ExistenceOfSteinerSystems.Switch.Cancellation.Decompositions
public import ExistenceOfSteinerSystems.Switch.Cancellation.Rooted
public import ExistenceOfSteinerSystems.Switch.Cancellation.RootedBlocks
public import ExistenceOfSteinerSystems.Switch.Cancellation.Roots
public import ExistenceOfSteinerSystems.Switch.Fresh
public import ExistenceOfSteinerSystems.Switch.Splitting.Intersections

/-!
# Wilson's theorem for clique decompositions

The library root. The development follows `wilson_clique_decompositions.tex`. The general theory
of hypergraphs, graphs, clique decompositions, gluing, embeddings and integer spans comes first.
The stages of the proof follow: switches, splitting families, integral decompositions, boosters,
hinges, finite absorbers, sparse absorbers with their refiners, approximate packings, reserves and
the absorption argument. The headline result is in `ExistenceOfSteinerSystems.CompleteGraph`.

## Main statements

* `SimpleGraph.exists_isCliqueDecomposition_iff_dvd`: Wilson's theorem for clique decompositions
  of complete graphs.
* The existence theorem for Steiner systems of strength two:
  `ExistenceOfSteinerSystems.eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible`
-/

public section
