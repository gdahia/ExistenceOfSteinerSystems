/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Transporting clique decompositions

An injective map of vertices transports a clique decomposition to the image graph.
This places finite switches inside a larger vertex set.

## Main statements

* `IsCliqueDecomposition.map`: a vertex embedding transports a decomposition to the image graph.
-/

public section

namespace SimpleGraph

variable {α β : Type*} {G : SimpleGraph α} {q : ℕ} {𝒞 : Set (Finset α)}

/-- A vertex embedding transports a decomposition to the image graph. -/
lemma IsCliqueDecomposition.map (h : G.IsCliqueDecomposition q 𝒞) (f : α ↪ β) :
    (G.map f).IsCliqueDecomposition q ((Finset.map f) '' 𝒞) := by
  obtain ⟨hclique, hcover⟩ := h
  refine ⟨?_, ?_⟩
  · rintro s ⟨t, ht, rfl⟩
    exact (hclique t ht).map
  · intro x y hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj f G x y).mp hxy
    obtain ⟨s, ⟨hs, hus, hvs⟩, hu⟩ := hcover huv
    refine ⟨s.map f, ⟨⟨s, hs, rfl⟩, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_map_of_mem f hus
    · exact Finset.mem_map_of_mem f hvs
    · rintro t ⟨⟨r, hr, rfl⟩, hut, hvt⟩
      rw [Finset.mem_map'] at hut hvt
      rw [hu r ⟨hr, hut, hvt⟩]

end SimpleGraph
