/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.Absorption.Existence
public import ExistenceOfDesigns.Absorption.IterationThreshold
public import ExistenceOfDesigns.Absorption.Reduction
public import ExistenceOfDesigns.Absorption.SparseRefiner
public import ExistenceOfDesigns.ApproximatePacking.Robust
public import ExistenceOfDesigns.CliqueDecomposition.Counts
public import ExistenceOfDesigns.CliqueDecomposition.Divisibility
public import ExistenceOfDesigns.CliqueDecomposition.Gluing
public import ExistenceOfDesigns.CliqueDecomposition.IncidenceSum
public import ExistenceOfDesigns.CliqueDecomposition.IncidenceVector
public import ExistenceOfDesigns.CliqueDecomposition.Map
public import ExistenceOfDesigns.CliqueDecomposition.OfIncidenceVector
public import ExistenceOfDesigns.CompleteGraph
public import ExistenceOfDesigns.Embedding.FinsetPairEquiv
public import ExistenceOfDesigns.Embedding.Fresh
public import ExistenceOfDesigns.Embedding.RootRelabeling
public import ExistenceOfDesigns.FiniteAbsorber.Existence
public import ExistenceOfDesigns.Gluing.Graph
public import ExistenceOfDesigns.Gluing.GraphFamily
public import ExistenceOfDesigns.IntegerSpan.Characterization
public import ExistenceOfDesigns.IntegerSpan.Map
public import ExistenceOfDesigns.IntegerSpan.SignedCliqueSum
public import ExistenceOfDesigns.Reserve.Random
public import ExistenceOfDesigns.SimpleGraph.CliqueGraphMap
public import ExistenceOfDesigns.SparseAbsorber.Existence
public import ExistenceOfDesigns.SplittingFamily.CliqueCopies
public import ExistenceOfDesigns.SplittingFamily.EdgeCopyPairing
public import ExistenceOfDesigns.SplittingFamily.IncidenceVector
public import ExistenceOfDesigns.SplittingFamily.Intersections
public import ExistenceOfDesigns.SplittingFamily.OldVertices
public import ExistenceOfDesigns.SplittingFamily.Signed
public import ExistenceOfDesigns.SplittingFamily.SignedIntersections
public import ExistenceOfDesigns.Switch.Cancellation.Blocks
public import ExistenceOfDesigns.Switch.Cancellation.Decompositions
public import ExistenceOfDesigns.Switch.Cancellation.Rooted
public import ExistenceOfDesigns.Switch.Cancellation.RootedBlocks
public import ExistenceOfDesigns.Switch.Cancellation.Roots
public import ExistenceOfDesigns.Switch.Fresh
public import ExistenceOfDesigns.Switch.Splitting.Intersections

/-!
# Wilson's theorem for clique decompositions

The library root. The development follows `wilson_clique_decompositions.tex`. The general theory
of hypergraphs, graphs, clique decompositions, gluing, embeddings and integer spans comes first.
The stages of the proof follow: switches, splitting families, integral decompositions, boosters,
hinges, finite absorbers, sparse absorbers with their refiners, approximate packings, reserves and
the absorption argument. The headline result is in `ExistenceOfDesigns.CompleteGraph`.

## Main statements

* `SimpleGraph.exists_isCliqueDecomposition_iff_dvd`: Wilson's theorem for clique decompositions
  of complete graphs.
* `ExistenceOfDesigns.eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible`:
  the existence theorem for Steiner systems of strength two.
-/

public section
