/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SteinerSystem
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Clique decompositions

`G.IsCliqueDecomposition k 𝒞` says that `𝒞` is a family of cliques of size `k` of the graph `G`
and that every edge of `G` lies in exactly one member of `𝒞`. The edges of a Steiner system
$S(2, k, n)$ form a decomposition of the complete graph $K_n$ into cliques of size $k$
(`Hypergraph.IsSteinerSystem.isCliqueDecomposition`).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*}

/-- `𝒞` is a family of cliques of size `k` of `G` and every edge of `G` lies in exactly one
member of `𝒞`. -/
def IsCliqueDecomposition (G : SimpleGraph α) (k : ℕ) (𝒞 : Set (Finset α)) : Prop :=
  (∀ s ∈ 𝒞, G.IsNClique k s) ∧ ∀ ⦃x y⦄, G.Adj x y → ∃! s, s ∈ 𝒞 ∧ x ∈ s ∧ y ∈ s

end SimpleGraph

namespace Hypergraph

variable {α : Type*} [Finite α] {H : Hypergraph α} {k : ℕ}

/-- The edges of a Steiner system on all of `α` decompose the complete graph on `α` into cliques
of size `k`. -/
lemma IsSteinerSystem.isCliqueDecomposition (hV : V(H) = Set.univ) (h : H.IsSteinerSystem k) :
    (⊤ : SimpleGraph α).IsCliqueDecomposition k {s | (s : Set α) ∈ E(H)} := by
  obtain ⟨hcard, hH⟩ := h
  refine ⟨?_, ?_⟩
  · intro s hs
    exact ⟨SimpleGraph.IsClique.top _, by simpa using hcard _ hs⟩
  · intro x y hxy
    obtain ⟨e, ⟨he, hxe, hye⟩, hu⟩ :=
      hH x (by simp [hV]) y (by simp [hV]) ((SimpleGraph.top_adj x y).1 hxy)
    refine ⟨(Set.toFinite e).toFinset, by simpa using ⟨he, hxe, hye⟩, ?_⟩
    rintro s ⟨hs, hxs, hys⟩
    apply Finset.coe_injective
    simpa using hu _ ⟨hs, hxs, hys⟩

end Hypergraph
