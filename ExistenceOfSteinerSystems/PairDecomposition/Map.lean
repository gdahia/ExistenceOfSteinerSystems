/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relabeling pair decompositions

An injective vertex map preserves pair decompositions.

## Main statements

* `ExistenceOfSteinerSystems.IsPairDecomposition.map`: the image of a pair decomposition under an
  injection is a pair decomposition of the image.
-/

public section

namespace ExistenceOfSteinerSystems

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

end ExistenceOfSteinerSystems
