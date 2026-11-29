/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The graph of a clique on a specified vertex set

The complete graph on a subset is extended to the ambient vertex type by isolated vertices.

## Main definitions

* `SimpleGraph.cliqueGraph`: all edges between distinct vertices of `s`.

## Main statements

* `SimpleGraph.cliqueGraph_le_iff`: `cliqueGraph s ≤ G` exactly when `s` is a clique of `G`.
-/

public section

namespace SimpleGraph

variable {α : Type*}

/-- All edges between distinct vertices of `s`, with isolated vertices outside `s`. -/
def cliqueGraph (s : Set α) : SimpleGraph α :=
  (⊤ : SimpleGraph s).map Subtype.val

@[simp] lemma cliqueGraph_adj {s : Set α} {x y : α} :
    (cliqueGraph s).Adj x y ↔ x ≠ y ∧ x ∈ s ∧ y ∈ s := by
  simp [cliqueGraph, map_adj', and_assoc, and_comm]

lemma cliqueGraph_le_iff {s : Set α} {G : SimpleGraph α} :
    cliqueGraph s ≤ G ↔ G.IsClique s := by
  constructor
  · intro h x hx y hy hxy
    exact h (cliqueGraph_adj.mpr ⟨hxy, hx, hy⟩)
  · intro h x y hxy
    obtain ⟨hne, hx, hy⟩ := cliqueGraph_adj.mp hxy
    exact h hx hy hne

end SimpleGraph
