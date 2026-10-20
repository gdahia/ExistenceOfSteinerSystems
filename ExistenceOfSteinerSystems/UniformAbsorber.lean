/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformDivisibility
public import ExistenceOfSteinerSystems.AbsorberEmbedding

/-! # Rooted absorbers for uniform hypergraphs -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- An absorber for one prescribed graph, with every absorber edge meeting
the fresh summand. -/
structure IsRootedAbsorber (r k : ℕ) (L : Finset (Finset α))
    (A : Finset (Finset (α ⊕ β))) : Prop where
  fresh : ∀ e ∈ A, ∃ v, Sum.inr v ∈ e
  off : ∃ B, IsDecomposition r k A B
  on : ∃ B, IsDecomposition r k
    (A ∪ L.map (mapEmbedding Function.Embedding.inl).toEmbedding) B

/-- An injection on the additional vertices preserves a rooted absorber. -/
lemma IsRootedAbsorber.map_fresh {r k : ℕ} {L : Finset (Finset α)}
    {A : Finset (Finset (α ⊕ β))} (h : IsRootedAbsorber r k L A)
    (g : β ↪ γ) :
    IsRootedAbsorber r k L
      (A.map (mapEmbedding
        (Function.Embedding.sumMap (Function.Embedding.refl α) g)).toEmbedding) := by
  let f : α ⊕ β ↪ α ⊕ γ := Function.Embedding.sumMap (Function.Embedding.refl α) g
  have hL : (L.map (mapEmbedding Function.Embedding.inl).toEmbedding).map
      (mapEmbedding f).toEmbedding = L.map (mapEmbedding Function.Embedding.inl).toEmbedding := by
    ext e
    simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨q, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [map_map]
      rfl
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.map Function.Embedding.inl, ⟨s, hs, rfl⟩, ?_⟩
      rw [map_map]
      rfl
  constructor
  · intro e he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    obtain ⟨v, hv⟩ := h.fresh e heA
    exact ⟨g v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · obtain ⟨B, hB⟩ := h.off
    exact ⟨_, hB.map f⟩
  · obtain ⟨B, hB⟩ := h.on
    exact ⟨_, by simpa only [map_union, hL] using hB.map f⟩

/-- Relabel the prescribed vertices of a rooted absorber. -/
lemma IsRootedAbsorber.map_roots {r k : ℕ} {L : Finset (Finset α)}
    {A : Finset (Finset (α ⊕ γ))} (h : IsRootedAbsorber r k L A)
    (g : α ↪ β) :
    IsRootedAbsorber r k (L.map (mapEmbedding g).toEmbedding)
      (A.map (mapEmbedding
        (Function.Embedding.sumMap g (Function.Embedding.refl γ))).toEmbedding) := by
  let f : α ⊕ γ ↪ β ⊕ γ := Function.Embedding.sumMap g (Function.Embedding.refl γ)
  have hL : (L.map (mapEmbedding Function.Embedding.inl).toEmbedding).map
      (mapEmbedding f).toEmbedding =
      (L.map (mapEmbedding g).toEmbedding).map
        (mapEmbedding Function.Embedding.inl).toEmbedding := by
    rw [map_map, map_map]
    congr 1
    ext e
    simp only [Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
      map_map]
    rfl
  constructor
  · intro e he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    obtain ⟨v, hv⟩ := h.fresh e heA
    exact ⟨v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · obtain ⟨B, hB⟩ := h.off
    exact ⟨_, hB.map f⟩
  · obtain ⟨B, hB⟩ := h.on
    exact ⟨_, by simpa only [map_union, hL] using hB.map f⟩

/-- Every divisible uniform hypergraph has an absorber with finitely many new vertices. -/
def HasFiniteAbsorbers (r k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ L : Finset (Finset (Fin n)),
    L ⊆ univ.powersetCard r → IsDivisible r k L →
      ∃ N : ℕ, ∃ A : Finset (Finset (Fin n ⊕ Fin N)), IsRootedAbsorber r k L A

end SteinerSystems.Uniform
