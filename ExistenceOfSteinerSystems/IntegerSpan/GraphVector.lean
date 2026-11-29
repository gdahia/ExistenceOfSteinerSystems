/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.Divisibility
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueDivisible
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integer incidence vectors of graphs

The incidence vector records each unordered edge with coefficient one.
Its weighted degrees and total weight are the graph's degrees and edge count.

## Main definitions

* `SimpleGraph.graphVector`: the integer incidence vector of the edge set of a graph.

## Main statements

* `SimpleGraph.isCliqueDivisibleVector_graphVector_iff`: the incidence vector is divisible
  exactly when the graph is.
-/

public section

namespace SimpleGraph

variable {α : Type*}

/-- The integer incidence vector of the edge set of a graph. -/
@[expose] def graphVector (G : SimpleGraph α) [DecidableRel G.Adj] (e : Sym2 α) : ℤ :=
  if e ∈ G.edgeSet then 1 else 0

@[simp] lemma graphVector_mk (G : SimpleGraph α) [DecidableRel G.Adj] (x y : α) :
    graphVector G s(x, y) = if G.Adj x y then 1 else 0 := by
  simp [graphVector]

private lemma graphVector_diag (G : SimpleGraph α) [DecidableRel G.Adj] (x : α) :
    graphVector G s(x, x) = 0 := by
  simp

variable [Fintype α]

private lemma edgeDegree_graphVector (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    edgeDegree (graphVector G) v = G.degree v := by
  simp [edgeDegree, degree, neighborFinset_eq_filter]

private lemma totalEdgeWeight_graphVector (G : SimpleGraph α) [DecidableRel G.Adj] :
    totalEdgeWeight (graphVector G) = G.edgeFinset.card := by
  simp [totalEdgeWeight, graphVector, edgeFinset]

lemma isCliqueDivisibleVector_graphVector_iff (G : SimpleGraph α) [DecidableRel G.Adj]
    (q : ℕ) : IsCliqueDivisibleVector q (graphVector G) ↔ G.IsCliqueDivisible q := by
  simp [IsCliqueDivisibleVector, isCliqueDivisible_iff,
    edgeDegree_graphVector, totalEdgeWeight_graphVector, Int.natCast_dvd_natCast]

end SimpleGraph
