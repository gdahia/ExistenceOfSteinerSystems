/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Switch.Cancellation.Basic
import ExistenceOfSteinerSystems.CliqueDecomposition.Map
import ExistenceOfSteinerSystems.Embedding.RootRelabeling
import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraphMap
import ExistenceOfSteinerSystems.Switch.Cancellation.Decompositions
import ExistenceOfSteinerSystems.Switch.Cancellation.Roots
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cancellation switches on prescribed roots

Any two sets of size `q` meeting in two vertices can be the roots of a cancellation switch. All
other vertices are new, and their number is bounded explicitly in terms of `q`.

## Main definitions

* `RootedVertex`: the old vertex set together with a fresh copy of the nonroot switch vertices.

## Main statements

* `exists_isCliqueDecomposition_pair_of_card_inter_eq_two`: a cancellation switch can be placed on
  any two roots sharing an edge.
-/

public section

namespace SimpleGraph.CancellationSwitch

/-- The old vertex set together with a fresh copy of the nonroot switch vertices. -/
abbrev RootedVertex (α : Type*) (q : ℕ) :=
  VertexGluing.Vertex α (Qplus q ∪ Qminus q)

/-- The inclusion of the prescribed vertex set into the ambient vertices of the switch. -/
@[expose] def rootInclusion (α : Type*) (q : ℕ) : α ↪ RootedVertex α q :=
  VertexGluing.left (Qplus q ∪ Qminus q)

private lemma card_rootedVertex_le (α : Type*) [Fintype α] (q : ℕ) :
    Fintype.card (RootedVertex α q) ≤ Fintype.card α + 2 * (q * (q.factorial + 1)) := by
  rw [VertexGluing.card_vertex]
  exact Nat.add_le_add_left ((Nat.sub_le _ _).trans (card_vertex_le q)) _

/-- A cancellation switch can be placed on any prescribed pair of roots sharing an edge. -/
lemma exists_isCliqueDecomposition_pair_of_card_inter_eq_two {α : Type*} [DecidableEq α]
    (q : ℕ) (hq : 2 ≤ q) (s t : Finset α) (hs : s.card = q) (ht : t.card = q)
    (hi : (s ∩ t).card = 2) :
    ∃ (G : SimpleGraph (RootedVertex α q)) (𝒟₁ 𝒟₂ : Set (Finset (RootedVertex α q))),
      G.IsCliqueDecomposition q 𝒟₁ ∧ G.IsCliqueDecomposition q 𝒟₂ ∧
      s.map (rootInclusion α q) ∈ 𝒟₁ ∧ t.map (rootInclusion α q) ∈ 𝒟₂ ∧
      G ⊓ cliqueGraph (s.map (rootInclusion α q) ∪ t.map (rootInclusion α q) : Finset _) =
        cliqueGraph (s.map (rootInclusion α q)) ⊔ cliqueGraph (t.map (rootInclusion α q)) ∧
      G.support.Finite ∧ ∀ a b, G.Adj (rootInclusion α q a) b → a ∈ s ∪ t := by
  obtain ⟨f, hf₁, hf₂, hfroot⟩ := VertexGluing.exists_embedding_map_pair
    ((isNClique_Qplus q).card_eq.trans hs.symm)
    ((isNClique_Qminus q).card_eq.trans ht.symm)
    ((card_Qplus_inter_Qminus q hq).trans hi.symm)
  refine ⟨(T q).map f, (Finset.map f) '' Dplus q, (Finset.map f) '' Dminus q,
    (isCliqueDecomposition_Dplus q).map f, (isCliqueDecomposition_Dminus q).map f,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Qplus q, Qplus_mem_Dplus q, hf₁⟩
  · exact ⟨Qminus q, Qminus_mem_Dminus q, hf₂⟩
  · simpa [hf₁, hf₂, rootInclusion] using
      map_inf_cliqueGraph_union_eq_sup (inf_cliqueGraph_union_roots q) f
  · rw [support_map]
    exact (Set.toFinite _).image _
  · intro a b hab
    obtain ⟨x, y, _, hx, _⟩ := (map_adj f (T q) (rootInclusion α q a) b).mp hab
    exact hfroot x a hx

end SimpleGraph.CancellationSwitch
