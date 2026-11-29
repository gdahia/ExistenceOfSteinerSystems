/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Steiner systems

`H.IsSteinerSystem k` says that the edges of the hypergraph `H` have `k` vertices each and that
every pair of distinct vertices of `H` lies in exactly one edge. On the vertex set `Fin n` this is
a Steiner system of strength two with blocks of size `k`: a partition of the edges of the complete
graph on `Fin n` into cliques of size `k`. In the terms of R. M. Wilson, *An existence theory for
pairwise balanced designs*, it is a balanced incomplete block design with `n` points, block size
`k` and index one.

## Main definitions

* `Hypergraph.IsSteinerSystem`: every pair of distinct vertices lies in exactly one edge, and all
  edges have `k` vertices.

## Main statements

* `Hypergraph.IsSteinerSystem.isLinear`: two distinct blocks share at most one vertex.
-/

public section

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {k : ℕ}

/-- The edges of `H` have `k` vertices each and every pair of distinct vertices of `H` lies in
exactly one edge. -/
@[expose] def IsSteinerSystem (H : Hypergraph α) (k : ℕ) : Prop :=
  (∀ e ∈ E(H), e.ncard = k) ∧
    ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → ∃! e, e ∈ E(H) ∧ x ∈ e ∧ y ∈ e

/-- Two distinct edges of a Steiner system share at most one vertex. -/
lemma IsSteinerSystem.isLinear (h : H.IsSteinerSystem k) : H.IsLinear := by
  obtain ⟨-, hH⟩ := h
  rw [isLinear_def]
  intro e he e' he' hne x ⟨hxe, hxe'⟩ y ⟨hye, hye'⟩
  by_contra hxy
  exact hne ((hH x (mem_vertexSet_of_mem_edgeSet he hxe) y (mem_vertexSet_of_mem_edgeSet he hye)
    hxy).unique ⟨he, hxe, hye⟩ ⟨he', hxe', hye'⟩)

end Hypergraph
