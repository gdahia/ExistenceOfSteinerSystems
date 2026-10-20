/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDecomposition
public import ExistenceOfDesigns.RootedBooster

/-! # Orthogonal boosters for uniform hypergraphs -/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A decomposable hypergraph which can absorb a root clique while spreading
its root edges among different blocks of the on-decomposition. -/
structure IsOrthogonalBooster (r k : ℕ) (s : Finset α) (A : Finset (Finset α)) : Prop where
  root_card : s.card = k
  disjoint : Disjoint A (s.powersetCard r)
  off : ∃ B, IsDecomposition r k A B
  on : ∃ B, IsDecomposition r k (A ∪ s.powersetCard r) B ∧
    ∀ b ∈ B, (b.powersetCard r ∩ s.powersetCard r).card ≤ 1

lemma IsOrthogonalBooster.map {r k : ℕ} {s : Finset α} {A : Finset (Finset α)}
    (h : IsOrthogonalBooster r k s A) (f : α ↪ β) :
    IsOrthogonalBooster r k (s.map f) (A.map (mapEmbedding f).toEmbedding) := by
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
      change ((b.map f).powersetCard r ∩ (s.map f).powersetCard r).card ≤ 1
      simpa only [powersetCard_map, ← map_inter, card_map] using horth b hbB

/-- Attach a booster to any equally sized root, keeping all other vertices
fresh. No edge of the attached booster lies entirely in the old vertex set. -/
theorem IsOrthogonalBooster.attach {r k : ℕ} {s : Finset α} {A : Finset (Finset α)}
    (h : IsOrthogonalBooster r k s A) (t : Finset β) (f : s ≃ t) :
    let g := ExistenceOfDesigns.attachEmbedding s t f
    IsOrthogonalBooster r k (t.map Function.Embedding.inl)
        (A.map (mapEmbedding g).toEmbedding) ∧
      ∀ e ∈ A.map (mapEmbedding g).toEmbedding, ∃ v, Sum.inr v ∈ e := by
  intro g
  constructor
  · have hg := h.map g
    rw [ExistenceOfDesigns.attachEmbedding_root] at hg
    exact hg
  · intro e he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    have hnot : ¬e ⊆ s := by
      intro hes
      obtain ⟨B, hB⟩ := h.off
      exact disjoint_left.mp h.disjoint heA
        (mem_powersetCard.mpr ⟨hes, hB.uniform_edges e heA⟩)
    obtain ⟨v, hve, hvs⟩ := not_subset.mp hnot
    refine ⟨v, mem_map.mpr ⟨v, hve, ?_⟩⟩
    exact ExistenceOfDesigns.attachEmbedding_of_notMem s t f hvs

end ExistenceOfDesigns.Uniform
