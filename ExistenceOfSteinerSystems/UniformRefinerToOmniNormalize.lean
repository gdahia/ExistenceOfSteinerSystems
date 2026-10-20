/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerToOmniRelabel
public import ExistenceOfSteinerSystems.UniformRefinerOmniBounds
public import ExistenceOfSteinerSystems.RefinerLabelExtension

/-! # Normalizing the auxiliary labels of a quantitative omni-absorber -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ] [Fintype κ]

lemma normalize_refinedOmni_extension {r k C M m : ℕ}
    (p : ι → Finset α) (X : Finset ι) (S P : Finset α) (D : ℝ)
    (q : (ι ⊕ Fin m) ⊕ κ → Finset α)
    (A : Finset ((ι ⊕ Fin m) ⊕ κ)) (H : Finset (Finset ((ι ⊕ Fin m) ⊕ κ)))
    (hroots : ∀ i, q (Sum.inl (Sum.inl i)) = p i)
    (hnew : ∀ a ∈ A, ∀ i, a ≠ Sum.inl (Sum.inl i))
    (homni : IsLabeledOmniAbsorber r k q A
      ((X.map Function.Embedding.inl).map Function.Embedding.inl) H)
    (huniform : ∀ a ∈ ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ A,
      (q a).card = r)
    (hambient : ∀ a ∈ ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ A,
      q a ⊆ S)
    (hfresh : ∀ a ∈ A, (q a ∩ P).Nonempty)
    (hold : ∀ Q ∈ H, (Q ∩ ((X.map Function.Embedding.inl).map Function.Embedding.inl)).card ≤ 1)
    (hpart : ∀ a, Pseudorandom.degree H a ≤ C)
    (hmult : ∀ e, ((((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ A).filter
      (q · = e)).card ≤ M)
    (hdegree : ∀ s, s.card = r - 1 → (labeledSubsetDegree q A s : ℝ) ≤ D) :
    ∃ q' : ι ⊕ Fin (m + Fintype.card κ) → Finset α, ∃ A' H',
      RefinedOmniCertificate r k C M p X S P D (m + Fintype.card κ) q' A' H' := by
  classical
  let e := normalizeLabelExtension ι m κ
  let q' := q ∘ e.symm
  have he : ∀ a, q' (e.toEmbedding a) = q a := by intro a; simp [q']
  have hX : (((X.map Function.Embedding.inl).map Function.Embedding.inl).map e.toEmbedding) =
      X.map Function.Embedding.inl := normalizeLabelExtension_map_old ι m κ X
  have hwhole : X.map Function.Embedding.inl ∪ A.map e.toEmbedding =
      (((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ A).map e.toEmbedding := by
    rw [map_union, hX]
  refine ⟨q', A.map e.toEmbedding, H.map (mapEmbedding e.toEmbedding).toEmbedding,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (normalizeLabelExtension_support_old q i).trans (hroots i)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    rcases h : e b with i | j
    · have hb' : b = Sum.inl (Sum.inl i) := e.injective (h.trans (by rfl))
      exact False.elim (hnew b hb i hb')
    · exact ⟨j, rfl⟩
  · simpa only [hX] using homni.map_labels q' e.toEmbedding he
  · intro a ha
    rw [hwhole] at ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    rw [he]
    exact huniform b hb
  · intro a ha
    rw [hwhole] at ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    rw [he]
    exact hambient b hb
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    rw [he]
    exact hfresh b hb
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    change (Q.map e.toEmbedding ∩ X.map Function.Embedding.inl).card ≤ 1
    rw [← hX, ← map_inter, card_map]
    exact hold Q hQH
  · intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    change Pseudorandom.degree (H.map (mapEmbedding e.toEmbedding).toEmbedding)
      (e.toEmbedding b) ≤ C
    simpa only [degree_map_embedding] using hpart b
  · intro s
    rw [hwhole, filter_map, card_map]
    simpa only [Function.comp_apply, he] using hmult s
  · intro s hs
    rw [labeledSubsetDegree_map_preserving_support q q' e.toEmbedding he]
    exact hdegree s hs

end SteinerSystems.Uniform
