/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerFakeEdgeRelabeling
public import ExistenceOfSteinerSystems.UniformRootedEmbedding

/-! # Positive fake edges inside prescribed partial cliques -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
universe u

/-- Relabel the roots of one fixed fake-edge template. -/
theorem fake_edge_template_on_root {α : Type*} [DecidableEq α] [Fintype α]
    (r k N : ℕ) (F : Finset (Finset (Fin r ⊕ Fin N)))
    (hF : Pseudorandom.IsUniform F r) (hfresh : ∀ q ∈ F, ∃ v, Sum.inr v ∈ q)
    (hsig : HasEdgeSignature r k ((univ : Finset (Fin r)).map Function.Embedding.inl) F)
    (hα : Fintype.card α = r) :
    ∃ A : Finset (Finset (α ⊕ Fin N)),
      Pseudorandom.IsUniform A r ∧ (∀ q ∈ A, ∃ v, Sum.inr v ∈ q) ∧
      HasEdgeSignature r k ((univ : Finset α).map Function.Embedding.inl) A ∧
      A.card = F.card := by
  classical
  let e : Fin r ≃ α := Fintype.equivOfCardEq (by simpa using hα.symm)
  let g : (Fin r ⊕ Fin N) ≃ (α ⊕ Fin N) := Equiv.sumCongr e (Equiv.refl _)
  refine ⟨F.map (mapEmbedding g.toEmbedding).toEmbedding, ?_, ?_, ?_, card_map _⟩
  · intro q hq
    obtain ⟨q, hqF, rfl⟩ := mem_map.mp hq
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hF q hqF
  · intro q hq
    obtain ⟨q, hqF, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh q hqF
    exact ⟨v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · have hroot : ((univ : Finset (Fin r)).map Function.Embedding.inl).map g.toEmbedding =
        (univ : Finset α).map Function.Embedding.inl := by
      have hemb : (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin N).trans g.toEmbedding =
          e.toEmbedding.trans Function.Embedding.inl := rfl
      rw [map_map, hemb, ← map_map, map_univ_equiv]
    simpa only [hroot] using hsig.map g.toEmbedding

lemma fakeEdge_subtype_root_map {α : Type*} [DecidableEq α] (S : Finset α) (N : ℕ)
    (g : S ⊕ Fin N ↪ α) (hg : ∀ a, g (Sum.inl a) = a.val) :
    ((univ : Finset S).map Function.Embedding.inl).map g = S := by
  ext v
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hav⟩
    exact (hg a).symm.trans hav ▸ a.property
  · intro hv
    exact ⟨Sum.inl ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hg ⟨v, hv⟩⟩

/-- A fixed fake-edge template embeds into every equally sized fresh set. -/
theorem fake_edge_in_partialClique {α : Type*} [DecidableEq α]
    (r k N : ℕ) (F : Finset (Finset (Fin r ⊕ Fin N)))
    (hF : Pseudorandom.IsUniform F r) (hfresh : ∀ q ∈ F, ∃ v, Sum.inr v ∈ q)
    (hsig : HasEdgeSignature r k ((univ : Finset (Fin r)).map Function.Embedding.inl) F)
    (S T : Finset α) (hS : S.card = r) (hT : T.card = N) (hST : Disjoint S T) :
    ∃ G : Finset (Finset α), G ⊆ partialClique r S T ∧
      HasEdgeSignature r k S G ∧ G.card = F.card := by
  classical
  obtain ⟨A, hA, hAfresh, hAsig, hAcard⟩ := fake_edge_template_on_root r k N F hF hfresh hsig
    (α := S) (by simpa using hS)
  obtain ⟨g, hg, hpartial⟩ := exists_embedding_into_partialClique S T N hT hST
  refine ⟨A.map (mapEmbedding g).toEmbedding, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    exact hpartial r e (hA e heA) (hAfresh e heA)
  · simpa only [fakeEdge_subtype_root_map S N g hg] using hAsig.map g
  · rw [card_map, hAcard]

/-- The number of fresh vertices and edges depends only on the design parameters. -/
theorem exists_fake_edge_partialClique_constants (r k : ℕ) (hrk : r ≤ k) :
    ∃ N M : ℕ, ∀ (α : Type u) [DecidableEq α] (S T : Finset α),
      S.card = r → T.card = N → Disjoint S T →
      ∃ G : Finset (Finset α), G ⊆ partialClique r S T ∧
        HasEdgeSignature r k S G ∧ G.card = M := by
  obtain ⟨N, F, hF, hfresh, hsig⟩ := exists_positive_fake_edge_signature r k hrk
  exact ⟨N, F.card, fun α _ S T hS hT hST =>
    fake_edge_in_partialClique r k N F hF hfresh hsig S T hS hT hST⟩

/-- Padding the fresh set makes its prescribed size positive, including degenerate parameters. -/
theorem exists_positive_fake_edge_partialClique_constants (r k : ℕ) (hrk : r ≤ k) :
    ∃ N M : ℕ, 0 < N ∧ ∀ (α : Type u) [DecidableEq α] (S T : Finset α),
      S.card = r → T.card = N → Disjoint S T →
      ∃ G : Finset (Finset α), G ⊆ partialClique r S T ∧
        HasEdgeSignature r k S G ∧ G.card = M := by
  obtain ⟨N, M, hfake⟩ := exists_fake_edge_partialClique_constants.{u} r k hrk
  refine ⟨N + 1, M, by omega, ?_⟩
  intro α _ S T hS hT hST
  obtain ⟨T₀, hT₀, hc⟩ := exists_subset_card_eq (show N ≤ T.card by omega)
  obtain ⟨G, hG, hs, hcard⟩ := hfake α S T₀ hS hc (hST.mono_right hT₀)
  refine ⟨G, ?_, hs, hcard⟩
  intro e he
  obtain ⟨he, heS⟩ := mem_sdiff.mp (hG he)
  obtain ⟨heST, hecard⟩ := mem_powersetCard.mp he
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
    ⟨heST.trans (union_subset_union (Subset.refl _) hT₀), hecard⟩, heS⟩

end SteinerSystems.Uniform
