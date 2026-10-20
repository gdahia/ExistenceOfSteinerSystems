/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFakeEdge

/-! # Attaching a positive fake edge to any prescribed root -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- A fixed number of fresh vertices suffices for every root of size `r`. -/
theorem exists_uniform_rooted_positive_fake_edges (r k : ℕ) (hrk : r ≤ k) :
    ∃ N : ℕ, ∀ e : Finset α, e.card = r →
      ∃ F : Finset (Finset (α ⊕ Fin N)),
        Pseudorandom.IsUniform F r ∧
        (∀ q ∈ F, ∃ v, Sum.inr v ∈ q) ∧
        HasEdgeSignature r k (e.map Function.Embedding.inl) F := by
  classical
  obtain ⟨N, G, hG, hfresh, hsig⟩ := exists_positive_fake_edge_signature r k hrk
  refine ⟨N, ?_⟩
  intro e he
  let f : Fin r ≃ e := Fintype.equivOfCardEq (by simpa using he.symm)
  let old : Fin r ↪ α := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ e))
  let g : (Fin r ⊕ Fin N) ↪ (α ⊕ Fin N) :=
    Function.Embedding.sumMap old (Function.Embedding.refl _)
  have hroot : ((univ : Finset (Fin r)).map Function.Embedding.inl).map g =
      e.map Function.Embedding.inl := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨old a, (f a).property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨Sum.inl (f.symm ⟨a, ha⟩), ⟨f.symm ⟨a, ha⟩, rfl⟩, ?_⟩
      simp [g, old]
  refine ⟨G.map (mapEmbedding g).toEmbedding, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q, hqG, rfl⟩ := mem_map.mp hq
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hG q hqG
  · intro q hq
    obtain ⟨q, hqG, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh q hqG
    exact ⟨v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · simpa only [hroot] using hsig.map g

end ExistenceOfDesigns.Uniform
