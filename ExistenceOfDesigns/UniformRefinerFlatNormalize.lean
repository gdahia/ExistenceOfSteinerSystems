/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFlatStep
public import ExistenceOfDesigns.UniformRefinerLabelMap
public import ExistenceOfDesigns.RefinerParticipationAssembly

/-! # Normalizing two finite fresh-label extensions of a flat refiner -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι κ τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
  [Fintype κ] [Fintype τ]

omit [Fintype κ] [Fintype τ] in
lemma normalize_flat_extension [Finite τ] [Finite κ] {r k i C μ M : ℕ}
    (p : ι → Finset α) (X : Finset ι) (V Z : Finset α) (D : ℝ)
    (q : (ι ⊕ κ) ⊕ τ → Finset α) (R T : Finset ((ι ⊕ κ) ⊕ τ))
    (H : Finset (Finset ((ι ⊕ κ) ⊕ τ)))
    (hroots : ∀ e, q (Sum.inl (Sum.inl e)) = p e)
    (hnew : ∀ a ∈ R, ∀ e, a ≠ Sum.inl (Sum.inl e))
    (h : IsLabeledRefinerWithRemainder r k q R
      ((X.map Function.Embedding.inl).map Function.Embedding.inl) T H)
    (hpart : HasRefinementParticipation C R
      ((X.map Function.Embedding.inl).map Function.Embedding.inl) T H)
    (huniform : ∀ a ∈ ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ R,
      (q a).card = r)
    (hambient : ∀ a ∈ ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ R, q a ⊆ V)
    (hfresh : ∀ a ∈ R, (q a ∩ Z).Nonempty)
    (hflat : IsFlat q T Z (i - 1))
    (hTnew : ∀ a ∈ T, ∀ e, a ≠ Sum.inl (Sum.inl e))
    (hTmult : HasSupportMultiplicity q T μ) (hRmult : HasSupportMultiplicity q R M)
    (hdegree : ∀ s, s.card = r - 1 → (labeledSubsetDegree q R s : ℝ) ≤ D)
    (hfamily : ∀ s, s.card = r - 1 → (refinementSubsetDegree q H s : ℝ) ≤ D) :
    ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R' T' H',
      FlatRefinementCertificate r k i C μ M p X V Z D m p' R' T' H' := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite τ
  classical
  let e : ((ι ⊕ κ) ⊕ τ) ≃ ι ⊕ Fin (Fintype.card (κ ⊕ τ)) :=
    (Equiv.sumAssoc ι κ τ).trans (Equiv.sumCongr (Equiv.refl ι) (Fintype.equivFin (κ ⊕ τ)))
  let q' := q ∘ e.symm
  have he : ∀ a, q' (e.toEmbedding a) = q a := by intro a; simp [q']
  have heold : ∀ a, e (Sum.inl (Sum.inl a)) = Sum.inl a := fun _ => rfl
  have hX : (((X.map Function.Embedding.inl).map Function.Embedding.inl).map e.toEmbedding) =
      X.map Function.Embedding.inl := by rw [map_map, map_map]; rfl
  have hwhole : X.map Function.Embedding.inl ∪ R.map e.toEmbedding =
      (((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ R).map e.toEmbedding := by
    rw [map_union, hX]
  have hmapnew (E : Finset ((ι ⊕ κ) ⊕ τ))
      (hE : ∀ a ∈ E, ∀ j, a ≠ Sum.inl (Sum.inl j)) :
      ∀ a ∈ E.map e.toEmbedding, ∃ j, a = Sum.inr j := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    rcases hb' : e b with j | j
    · exact False.elim (hE b hb j (e.injective (hb'.trans (heold j).symm)))
    · exact ⟨j, rfl⟩
  refine ⟨_, q', R.map e.toEmbedding, T.map e.toEmbedding,
    H.map (mapEmbedding e.toEmbedding).toEmbedding, ?_, hmapnew R hnew, ?_, ?_,
    ?_, ?_, ?_, ?_, hmapnew T hTnew, ?_, ?_, ?_, ?_⟩
  · intro a
    have heq : e.symm (Sum.inl a) = Sum.inl (Sum.inl a) := e.symm_apply_eq.mpr (heold a).symm
    exact (congrArg q heq).trans (hroots a)
  · simpa only [hX] using h.map_labels q' e.toEmbedding he
  · simpa only [hX] using hpart.map_labels e.toEmbedding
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
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    rw [he]
    exact hflat b hb
  · exact hTmult.map_labels q' e.toEmbedding he
  · exact hRmult.map_labels q' e.toEmbedding he
  · intro s hs
    rw [labeledSubsetDegree_map_preserving_support q q' e.toEmbedding he]
    exact hdegree s hs
  · intro s hs
    rw [refinementSubsetDegree_map_labels q q' e.toEmbedding he]
    exact hfamily s hs

end ExistenceOfDesigns.Uniform
