/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFiniteExtension

/-! # Pool flatness and fresh remainders after the first refinement step -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
lemma BoundedRefinement.prepend_flat {r k C B m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S Z : Finset α} {a b : ℝ}
    (p₁ : ι ⊕ Fin m → Finset α) (R₁ Y₁ : Finset (ι ⊕ Fin m))
    (H₁ : Finset (Finset (ι ⊕ Fin m)))
    (hp : ∀ i, p₁ (Sum.inl i) = p i)
    (hfresh : ∀ i ∈ R₁, ∃ j, i = Sum.inr j)
    (hr : IsLabeledRefinerWithRemainder r k p₁ R₁
      (X.map Function.Embedding.inl) Y₁ H₁)
    (hc : HasRefinementParticipation C R₁ (X.map Function.Embedding.inl) Y₁ H₁)
    (hs : ∀ i ∈ X.map Function.Embedding.inl ∪ R₁, p₁ i ∈ S.powersetCard r)
    (hZS : Z ⊆ S)
    (hd : ∀ v : Finset α, v.card = r - 1 → (labeledSubsetDegree p₁ R₁ v : ℝ) ≤ a)
    (hfamily : ∀ v : Finset α, v.card = r - 1 →
      (refinementSubsetDegree p₁ H₁ v : ℝ) ≤ a)
    (t : BoundedRefinement r k C B p₁ Y₁ Z b)
    (P : Finset α) (hZP : Z ⊆ P) (hrpos : 0 < r)
    (hflat : ∀ i ∈ R₁, (p₁ i ∩ P).Nonempty) :
    let t' := t.prepend p₁ R₁ Y₁ H₁ hp hfresh hr hc hs hZS hd hfamily
    ∀ i ∈ t'.reserve, (t'.support i ∩ P).Nonempty := by
  let e := flattenExtension ι m t.m
  dsimp only
  intro i hi
  change i ∈ (R₁.map Function.Embedding.inl ∪ t.reserve).map e.toEmbedding at hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  change ((t.support ∘ e.symm) (e j) ∩ P).Nonempty
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases mem_union.mp hj with hj | hj
  · obtain ⟨j, hjR, rfl⟩ := mem_map.mp hj
    change (t.support (Sum.inl j) ∩ P).Nonempty
    rw [t.old_support]
    exact hflat j hjR
  · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (t.supported j (mem_union_right _ hj))
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (t.support j).card by omega)
    exact ⟨v, mem_inter.mpr ⟨hv, hZP (hsub hv)⟩⟩

omit [Fintype α] [Fintype ι] in
lemma BoundedRefinement.prepend_remainder_new {r k C B m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S Z : Finset α} {a b : ℝ}
    (p₁ : ι ⊕ Fin m → Finset α) (R₁ Y₁ : Finset (ι ⊕ Fin m))
    (H₁ : Finset (Finset (ι ⊕ Fin m)))
    (hp : ∀ i, p₁ (Sum.inl i) = p i)
    (hfresh : ∀ i ∈ R₁, ∃ j, i = Sum.inr j)
    (hr : IsLabeledRefinerWithRemainder r k p₁ R₁
      (X.map Function.Embedding.inl) Y₁ H₁)
    (hc : HasRefinementParticipation C R₁ (X.map Function.Embedding.inl) Y₁ H₁)
    (hs : ∀ i ∈ X.map Function.Embedding.inl ∪ R₁, p₁ i ∈ S.powersetCard r)
    (hZS : Z ⊆ S)
    (hd : ∀ v : Finset α, v.card = r - 1 → (labeledSubsetDegree p₁ R₁ v : ℝ) ≤ a)
    (hfamily : ∀ v : Finset α, v.card = r - 1 →
      (refinementSubsetDegree p₁ H₁ v : ℝ) ≤ a)
    (t : BoundedRefinement r k C B p₁ Y₁ Z b)
    (hYnew : ∀ i ∈ Y₁, ∃ j, i = Sum.inr j) :
    let t' := t.prepend p₁ R₁ Y₁ H₁ hp hfresh hr hc hs hZS hd hfamily
    ∀ i ∈ t'.remainder, ∃ j, i = Sum.inr j := by
  let e := flattenExtension ι m t.m
  dsimp only
  intro i hi
  change i ∈ t.remainder.map e.toEmbedding at hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  apply flattenExtension_fresh
  intro a hja
  subst j
  rcases mem_union.mp (t.refiner.remainder_subset hj) with hy | hr
  · obtain ⟨j, hj, heq⟩ := mem_map.mp hy
    have hj' : j = Sum.inl a := Sum.inl.inj heq
    obtain ⟨b, hb⟩ := hYnew j hj
    rw [hj'] at hb
    cases hb
  · obtain ⟨b, hb⟩ := t.fresh _ hr
    cases hb

end ExistenceOfDesigns.Uniform
