/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.SteinerSystem
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Clique decompositions

`G.IsCliqueDecomposition q 𝒞` says that `𝒞` is a family of cliques of size `q` of the graph `G`
and that every edge of `G` lies in exactly one member of `𝒞`. The blocks of a Steiner system of
strength two with blocks of size `q` form a decomposition of the complete graph into cliques of
size `q` (`Hypergraph.IsSteinerSystem.isCliqueDecomposition`).

## Main definitions

* `SimpleGraph.IsCliqueDecomposition`: every edge of `G` lies in exactly one member of a family
  of cliques of size `k`.

## Main statements

* `SimpleGraph.isCliqueDecomposition_two`: the edges decompose any graph into cliques of size two.
* `Hypergraph.IsSteinerSystem.isCliqueDecomposition`: the blocks of a Steiner system decompose the
  complete graph.
-/

public section

namespace SimpleGraph

variable {α : Type*}

/-- `𝒞` is a family of cliques of size `k` of `G` and every edge of `G` lies in exactly one
member of `𝒞`. -/
@[expose] def IsCliqueDecomposition (G : SimpleGraph α) (k : ℕ) (𝒞 : Set (Finset α)) : Prop :=
  (∀ s ∈ 𝒞, G.IsNClique k s) ∧ ∀ ⦃x y⦄, G.Adj x y → ∃! s, s ∈ 𝒞 ∧ x ∈ s ∧ y ∈ s

/-- Two blocks containing the same edge coincide. -/
lemma IsCliqueDecomposition.eq_of_mem_of_mem {G : SimpleGraph α} {k : ℕ}
    {𝒞 : Set (Finset α)} (h : G.IsCliqueDecomposition k 𝒞)
    {s t : Finset α} (hs : s ∈ 𝒞) (ht : t ∈ 𝒞)
    {x y : α} (hxy : x ≠ y) (hxs : x ∈ s) (hys : y ∈ s)
    (hxt : x ∈ t) (hyt : y ∈ t) : s = t := by
  obtain ⟨hc, hu⟩ := h
  exact (hu ((hc s hs).isClique hxs hys hxy)).unique ⟨hs, hxs, hys⟩ ⟨ht, hxt, hyt⟩

/-- Distinct blocks in a clique decomposition meet in at most one vertex. -/
lemma IsCliqueDecomposition.card_inter_le_one [DecidableEq α] {G : SimpleGraph α}
    {k : ℕ} {𝒞 : Set (Finset α)} (h : G.IsCliqueDecomposition k 𝒞)
    {s t : Finset α} (hs : s ∈ 𝒞) (ht : t ∈ 𝒞) (hne : s ≠ t) :
    (s ∩ t).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
  obtain ⟨hys, hyt⟩ := Finset.mem_inter.mp hy
  by_contra hxy
  exact hne (h.eq_of_mem_of_mem hs ht hxy hxs hys hxt hyt)

/-- The empty family decomposes the empty graph. -/
private lemma isCliqueDecomposition_bot (k : ℕ) :
    (⊥ : SimpleGraph α).IsCliqueDecomposition k ∅ := by
  simp [IsCliqueDecomposition]

/-- The individual edges decompose any graph into cliques of size two. -/
lemma isCliqueDecomposition_two (G : SimpleGraph α) :
    G.IsCliqueDecomposition 2 {s | G.IsNClique 2 s} := by
  classical
  refine ⟨by simp, ?_⟩
  intro x y hxy
  refine ⟨{x, y}, ⟨?_, by simp, by simp⟩, ?_⟩
  · simpa [isNClique_iff, isClique_pair, hxy.ne] using hxy
  · rintro s ⟨hs, hxs, hys⟩
    symm
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hxs (Finset.singleton_subset_iff.mpr hys))
    simp [hs.card_eq, hxy.ne]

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
