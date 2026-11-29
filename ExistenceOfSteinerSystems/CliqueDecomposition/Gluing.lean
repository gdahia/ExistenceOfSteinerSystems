/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Gluing clique decompositions

Removing one block removes precisely its clique edges. Decompositions of edge-disjoint
graphs combine by union. These operations glue two switches along a common clique.

## Main statements

* `IsCliqueDecomposition.sup`: decompositions of edge-disjoint graphs combine by union.
* `IsCliqueDecomposition.sup_sdiff_singleton`: graphs meeting in one clique are glued by removing
  that block from one decomposition.
-/

public section

namespace SimpleGraph

variable {α : Type*} {G H : SimpleGraph α} {q : ℕ} {𝒞 𝒟 : Set (Finset α)}

/-- Removing a block leaves a decomposition of the graph with that clique removed. -/
private lemma IsCliqueDecomposition.sdiff_singleton (h : G.IsCliqueDecomposition q 𝒞)
    {c : Finset α} (hc : c ∈ 𝒞) :
    (G \ cliqueGraph c).IsCliqueDecomposition q (𝒞 \ {c}) := by
  obtain ⟨hclique, hcover⟩ := h
  refine ⟨?_, ?_⟩
  · rintro s ⟨hs, hsc⟩
    refine ⟨?_, (hclique s hs).card_eq⟩
    intro x hx y hy hxy
    refine ⟨(hclique s hs).isClique hx hy hxy, ?_⟩
    intro hroot
    obtain ⟨_, hxc, hyc⟩ := cliqueGraph_adj.mp hroot
    exact hsc ((hcover ((hclique s hs).isClique hx hy hxy)).unique
      ⟨hs, hx, hy⟩ ⟨hc, hxc, hyc⟩)
  · intro x y hxy
    obtain ⟨hxy, hnot⟩ := hxy
    obtain ⟨s, ⟨hs, hx, hy⟩, hu⟩ := hcover hxy
    refine ⟨s, ⟨⟨hs, ?_⟩, hx, hy⟩, ?_⟩
    · rintro rfl
      exact hnot (cliqueGraph_adj.mpr ⟨hxy.ne, hx, hy⟩)
    · rintro t ⟨⟨ht, _⟩, hxt, hyt⟩
      exact hu t ⟨ht, hxt, hyt⟩

/-- Decompositions of edge-disjoint graphs combine by union. -/
lemma IsCliqueDecomposition.sup (hG : G.IsCliqueDecomposition q 𝒞)
    (hH : H.IsCliqueDecomposition q 𝒟) (hdis : Disjoint G H) :
    (G ⊔ H).IsCliqueDecomposition q (𝒞 ∪ 𝒟) := by
  obtain ⟨hGc, hGu⟩ := hG
  obtain ⟨hHc, hHu⟩ := hH
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hs with hs | hs
    · exact (hGc s hs).mono le_sup_left
    · exact (hHc s hs).mono le_sup_right
  · intro x y hxy
    obtain ⟨s, hs, hxs, hys⟩ : ∃ s, s ∈ 𝒞 ∪ 𝒟 ∧ x ∈ s ∧ y ∈ s := by
      rcases hxy with hxy | hxy
      · obtain ⟨s, ⟨hs, hxs, hys⟩, _⟩ := hGu hxy
        exact ⟨s, Or.inl hs, hxs, hys⟩
      · obtain ⟨s, ⟨hs, hxs, hys⟩, _⟩ := hHu hxy
        exact ⟨s, Or.inr hs, hxs, hys⟩
    refine ⟨s, ⟨hs, hxs, hys⟩, ?_⟩
    rintro t ⟨ht, hxt, hyt⟩
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact (hGu ((hGc s hs).isClique hxs hys hxy.ne)).unique
        ⟨ht, hxt, hyt⟩ ⟨hs, hxs, hys⟩
    · exact False.elim ((disjoint_iff_inf_le.mp hdis)
        ⟨(hGc s hs).isClique hxs hys hxy.ne, (hHc t ht).isClique hxt hyt hxy.ne⟩)
    · exact False.elim ((disjoint_iff_inf_le.mp hdis)
        ⟨(hGc t ht).isClique hxt hyt hxy.ne, (hHc s hs).isClique hxs hys hxy.ne⟩)
    · exact (hHu ((hHc s hs).isClique hxs hys hxy.ne)).unique
        ⟨ht, hxt, hyt⟩ ⟨hs, hxs, hys⟩

/-- Graphs meeting in one clique are glued by removing that block from one decomposition. -/
lemma IsCliqueDecomposition.sup_sdiff_singleton (hG : G.IsCliqueDecomposition q 𝒞)
    (hH : H.IsCliqueDecomposition q 𝒟) {c : Finset α} (hc : c ∈ 𝒟)
    (hinter : G ⊓ H = cliqueGraph c) :
    (G ⊔ H).IsCliqueDecomposition q (𝒞 ∪ (𝒟 \ {c})) := by
  have hdis : Disjoint G (H \ cliqueGraph c) := by
    rw [← hinter, sdiff_inf_self_right]
    exact disjoint_sdiff_self_right
  have hunion : G ⊔ (H \ cliqueGraph c) = G ⊔ H := by
    rw [← hinter, sdiff_inf_self_right, sup_sdiff_self]
  rw [← hunion]
  exact hG.sup (hH.sdiff_singleton hc) hdis

/-- The shared clique can instead be removed from the first decomposition. -/
lemma IsCliqueDecomposition.sdiff_singleton_sup (hG : G.IsCliqueDecomposition q 𝒞)
    (hH : H.IsCliqueDecomposition q 𝒟) {c : Finset α} (hc : c ∈ 𝒞)
    (hinter : G ⊓ H = cliqueGraph c) :
    (G ⊔ H).IsCliqueDecomposition q ((𝒞 \ {c}) ∪ 𝒟) := by
  simpa [sup_comm, Set.union_comm] using
    hH.sup_sdiff_singleton hG hc (by simpa [inf_comm] using hinter)

end SimpleGraph
