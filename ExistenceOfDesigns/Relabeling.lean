/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.CliqueHinge

/-!
# Relabeling finite decompositions and absorber gadgets

Injective vertex maps preserve pair decompositions, orthogonal boosters,
and clique hinges.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Relabel every vertex of a pair decomposition by an injection. -/
lemma IsPairDecomposition.map {k : ℕ} {E B : Finset (Finset α)}
    (h : IsPairDecomposition k E B) (f : α ↪ β) :
    IsPairDecomposition k (E.map (mapEmbedding f).toEmbedding)
      (B.map (mapEmbedding f).toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using h.1 b hbB
  · intro Q hQ T hT hne
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
    obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hT
    obtain ⟨c, hcB, rfl⟩ := mem_map.mp hc
    change Disjoint ((b.map f).powersetCard 2) ((c.map f).powersetCard 2)
    rw [powersetCard_map, powersetCard_map, disjoint_map]
    apply h.2.1 _ (mem_image_of_mem _ hbB) _ (mem_image_of_mem _ hcB)
    intro heq
    apply hne
    change (b.map f).powersetCard 2 = (c.map f).powersetCard 2
    rw [powersetCard_map, powersetCard_map, heq]
  · rw [← h.2.2]
    ext e
    constructor
    · intro he
      obtain ⟨b, hb, heb⟩ := mem_biUnion.mp he
      obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
      change e ∈ (b.map f).powersetCard 2 at heb
      rw [powersetCard_map] at heb
      obtain ⟨e, heB, rfl⟩ := mem_map.mp heb
      exact mem_map.mpr ⟨e, mem_biUnion.mpr ⟨b, hbB, heB⟩, rfl⟩
    · intro he
      obtain ⟨e, heE, rfl⟩ := mem_map.mp he
      obtain ⟨b, hb, heb⟩ := mem_biUnion.mp heE
      refine mem_biUnion.mpr ⟨b.map f, mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
      rw [powersetCard_map]
      exact mem_map.mpr ⟨e, heb, rfl⟩

lemma IsOrthogonalBooster.map {k : ℕ} {s : Finset α} {A : Finset (Finset α)}
    (h : IsOrthogonalBooster k s A) (f : α ↪ β) :
    IsOrthogonalBooster k (s.map f) (A.map (mapEmbedding f).toEmbedding) := by
  refine ⟨by simpa using h.root_card, ?_, ?_, ?_⟩
  · rw [powersetCard_map, disjoint_map]
    exact h.disjoint
  · obtain ⟨B, hB⟩ := h.off
    exact ⟨_, hB.map f⟩
  · obtain ⟨B, hB, horth⟩ := h.on
    refine ⟨B.map (mapEmbedding f).toEmbedding, ?_, ?_⟩
    · simpa only [map_union, powersetCard_map] using hB.map f
    · intro b hb
      obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
      change ((b.map f).powersetCard 2 ∩ (s.map f).powersetCard 2).card ≤ 1
      simpa only [powersetCard_map, ← map_inter, card_map] using horth b hbB

lemma IsCliqueHinge.map {k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge k s t e H) (f : α ↪ β) :
    IsCliqueHinge k (s.map f) (t.map f) (e.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  refine ⟨by simpa using h.left_card, by simpa using h.right_card, ?_, ?_, ?_, ?_⟩
  · rw [powersetCard_map, powersetCard_map, ← map_inter, h.intersection, map_singleton]
    rfl
  · rw [powersetCard_map, powersetCard_map, ← map_union, disjoint_map]
    exact h.disjoint
  · obtain ⟨B, hB⟩ := h.left
    exact ⟨_, by simpa only [map_union, map_erase, powersetCard_map,
      RelEmbedding.coe_toEmbedding, mapEmbedding_apply] using hB.map f⟩
  · obtain ⟨B, hB⟩ := h.right
    exact ⟨_, by simpa only [map_union, map_erase, powersetCard_map,
      RelEmbedding.coe_toEmbedding, mapEmbedding_apply] using hB.map f⟩

end ExistenceOfDesigns
