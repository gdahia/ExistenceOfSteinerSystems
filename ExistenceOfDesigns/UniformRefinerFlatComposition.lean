/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFlatStep
public import ExistenceOfDesigns.UniformRefinerFlatIteration
public import ExistenceOfDesigns.UniformRefinerMultiplicityIteration

/-! # Composition of finitely many flatness phases -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
lemma FlatRefinementCertificate.enlarge {r k i C μ M M' m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {V Z : Finset α} {D D' : ℝ}
    {p' : ι ⊕ Fin m → Finset α} {R T : Finset (ι ⊕ Fin m)}
    {H : Finset (Finset (ι ⊕ Fin m))}
    (h : FlatRefinementCertificate r k i C μ M p X V Z D m p' R T H)
    (hM : M ≤ M') (hD : D ≤ D') :
    FlatRefinementCertificate r k i C μ M' p X V Z D' m p' R T H :=
  { h with
    reserve_multiplicity := h.reserve_multiplicity.mono_bound hM
    reserve_degree := fun s hs => (h.reserve_degree s hs).trans hD
    family_degree := fun s hs => (h.family_degree s hs).trans hD }

omit [Fintype α] [Fintype ι] in
/-- Compose phases on the same ambient vertex set, retaining the flatness and
multiplicity cap of the final remainder. -/
theorem FlatRefinementCertificate.trans {r k i j C μ M N m₁ m₂ : ℕ}
    {p : ι → Finset α} {X : Finset ι} {V Y Z : Finset α} {a b : ℝ}
    {p₁ : ι ⊕ Fin m₁ → Finset α} {R₁ T₁ : Finset (ι ⊕ Fin m₁)}
    {H₁ : Finset (Finset (ι ⊕ Fin m₁))}
    {p₂ : (ι ⊕ Fin m₁) ⊕ Fin m₂ → Finset α}
    {R₂ T₂ : Finset ((ι ⊕ Fin m₁) ⊕ Fin m₂)}
    {H₂ : Finset (Finset ((ι ⊕ Fin m₁) ⊕ Fin m₂))}
    (h₁ : FlatRefinementCertificate r k i C μ M p X V Y a m₁ p₁ R₁ T₁ H₁)
    (h₂ : FlatRefinementCertificate r k j C μ N p₁ T₁ V Z b m₂ p₂ R₂ T₂ H₂)
    (hYZ : Y ⊆ Z) :
    ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R T H,
      FlatRefinementCertificate r k j C μ (M + N) p X V Z (a + b) m p' R T H := by
  have hs₁ : ∀ e ∈ X.map Function.Embedding.inl ∪ R₁, p₁ e ∈ V.powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨h₁.ambient e he, h₁.uniform e he⟩
  let t : BoundedRefinement r k C T₂.card p₁ T₁ V b :=
    ⟨m₂, p₂, R₂, T₂, H₂, h₂.roots, h₂.new_labels, h₂.refiner, h₂.participation,
      fun e he => mem_powersetCard.mpr ⟨h₂.ambient e he, h₂.uniform e he⟩,
      le_rfl, h₂.reserve_degree, h₂.family_degree⟩
  let t' := t.prepend p₁ R₁ T₁ H₁ h₁.roots h₁.new_labels h₁.refiner
    h₁.participation hs₁ (Subset.refl V) h₁.reserve_degree h₁.family_degree
  let e := flattenExtension ι m₁ m₂
  have htransport : ∀ x, t'.support (e x) = p₂ x := by
    intro x
    change (p₂ ∘ e.symm) (e x) = p₂ x
    simp
  have hflat : IsFlat t'.support t'.remainder Z (j - 1) := by
    intro x hx
    change x ∈ T₂.map e.toEmbedding at hx
    obtain ⟨x, hxT, rfl⟩ := mem_map.mp hx
    change (t'.support (e x) \ Z).card ≤ j - 1
    rw [htransport]
    exact h₂.remainder_flat x hxT
  have hmultT : HasSupportMultiplicity t'.support t'.remainder μ :=
    h₂.remainder_multiplicity.map_labels t'.support e.toEmbedding htransport
  have hmultR := t.prepend_multiplicity p₁ R₁ T₁ H₁ h₁.roots h₁.new_labels h₁.refiner
    h₁.participation hs₁ (Subset.refl V) h₁.reserve_degree h₁.family_degree
    h₁.reserve_multiplicity h₂.reserve_multiplicity
  have hnew := t.prepend_remainder_new p₁ R₁ T₁ H₁ h₁.roots h₁.new_labels h₁.refiner
    h₁.participation hs₁ (Subset.refl V) h₁.reserve_degree h₁.family_degree h₁.remainder_new
  refine ⟨t'.m, t'.support, t'.reserve, t'.remainder, t'.family,
    t'.old_support, t'.fresh, t'.refiner, t'.participation, ?_, ?_, ?_,
    hflat, hnew, hmultT, hmultR, t'.degree_bound, t'.family_bound⟩
  · intro x hx
    exact (mem_powersetCard.mp (t'.supported x hx)).2
  · intro x hx
    exact (mem_powersetCard.mp (t'.supported x hx)).1
  · intro x hx
    change x ∈ (R₁.map Function.Embedding.inl ∪ R₂).map e.toEmbedding at hx
    obtain ⟨x, hxR, rfl⟩ := mem_map.mp hx
    change (t'.support (e x) ∩ Z).Nonempty
    rw [htransport]
    rcases mem_union.mp hxR with hx | hx
    · obtain ⟨x, hxR₁, rfl⟩ := mem_map.mp hx
      change (p₂ (Sum.inl x) ∩ Z).Nonempty
      rw [h₂.roots]
      obtain ⟨v, hv⟩ := h₁.fresh x hxR₁
      exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hYZ (mem_inter.mp hv).2⟩⟩
    · exact h₂.fresh x hx

end ExistenceOfDesigns.Uniform
