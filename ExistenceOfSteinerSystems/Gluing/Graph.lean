/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import ExistenceOfSteinerSystems.Gluing.Vertex
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraph
import ExistenceOfSteinerSystems.CliqueDecomposition.Gluing
import ExistenceOfSteinerSystems.CliqueDecomposition.Map
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Graphs glued along a clique

The two vertex embeddings identify only the specified root vertices.
When both roots are cliques, the image graphs intersect in exactly that clique.

## Main statements

* `inf_map_eq_cliqueGraph`: two graphs attached along cliques share exactly the edges of the
  identified clique.
* `isCliqueDecomposition_sup_map_sdiff_singleton`: transported decompositions glue after deleting
  the shared block from the second one.
-/

public section

namespace SimpleGraph.VertexGluing

variable {α β : Type*} [DecidableEq β]

/-- Two graphs attached along cliques share exactly the edges of the identified clique. -/
lemma inf_map_eq_cliqueGraph (G : SimpleGraph α) (H : SimpleGraph β)
    (s : Finset β) (f : s ↪ α) (hG : G.IsClique (Set.range f)) (hH : H.IsClique s) :
    G.map (left s) ⊓ H.map (right s f) = cliqueGraph (s.map (right s f)) := by
  ext x y
  constructor
  · rintro ⟨hxyG, hxyH⟩
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj (left s) G x y).mp hxyG
    obtain ⟨b, c, _, hb, hc⟩ :=
      (map_adj (right s f) H (left s u) (left s v)).mp hxyH
    obtain ⟨hbs, _⟩ := (right_eq_left_iff f b u).mp hb
    obtain ⟨hcs, _⟩ := (right_eq_left_iff f c v).mp hc
    exact cliqueGraph_adj.mpr ⟨(left s).injective.ne huv.ne,
      Finset.mem_map.mpr ⟨b, hbs, hb⟩, Finset.mem_map.mpr ⟨c, hcs, hc⟩⟩
  · intro hxy
    obtain ⟨hne, hx, hy⟩ := cliqueGraph_adj.mp hxy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hy
    have hbc : b ≠ c := by grind
    refine ⟨?_, map_adj_apply.mpr (hH hb hc hbc)⟩
    rw [right_of_mem f hb, right_of_mem f hc]
    apply map_adj_apply.mpr
    exact hG ⟨⟨b, hb⟩, rfl⟩ ⟨⟨c, hc⟩, rfl⟩
      (f.injective.ne (by grind : (⟨b, hb⟩ : s) ≠ ⟨c, hc⟩))

/-- Transported decompositions glue after deleting the shared block from the second one. -/
lemma isCliqueDecomposition_sup_map_sdiff_singleton {G : SimpleGraph α} {H : SimpleGraph β}
    {q : ℕ} {𝒞 : Set (Finset α)} {𝒟 : Set (Finset β)}
    (hG : G.IsCliqueDecomposition q 𝒞) (hH : H.IsCliqueDecomposition q 𝒟)
    {s : Finset β} (hs : s ∈ 𝒟) (f : s ↪ α) (hf : G.IsClique (Set.range f)) :
    (G.map (left s) ⊔ H.map (right s f)).IsCliqueDecomposition q
      ((Finset.map (left s)) '' 𝒞 ∪
        (((Finset.map (right s f)) '' 𝒟) \ {s.map (right s f)})) := by
  have hroot : H.IsClique s := by
    obtain ⟨hclique, _⟩ := hH
    exact (hclique s hs).isClique
  exact (hG.map (left s)).sup_sdiff_singleton (hH.map (right s f)) ⟨s, hs, rfl⟩
    (inf_map_eq_cliqueGraph G H s f hf hroot)

end SimpleGraph.VertexGluing
