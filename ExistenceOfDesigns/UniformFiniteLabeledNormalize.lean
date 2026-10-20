/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledAlgebra

/-! # Normalizing finite labeled absorber extensions -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι ν κ : Type*} [DecidableEq α] [DecidableEq ι]
  [DecidableEq ν] [DecidableEq κ] [Fintype ν] [Fintype κ]

omit [Fintype ν] [Fintype κ] in
lemma normalize_rooted_labeled_absorber [Finite κ] [Finite ν]
    (r k : ℕ) (p : ι → Finset α) (X : Finset ι)
    (q : (ι ⊕ κ) → Finset (α ⊕ ν)) (A : Finset (ι ⊕ κ))
    (hroots : ∀ i, q (Sum.inl i) = (p i).map Function.Embedding.inl)
    (hnew : ∀ a ∈ A, ∃ j, a = Sum.inr j)
    (hfresh : ∀ a ∈ A, ∃ v, Sum.inr v ∈ q a)
    (hoff : ∃ H, IsLabeledCliqueDecomposition r k q A H)
    (hon : ∃ H, IsLabeledCliqueDecomposition r k q (A ∪ X.map Function.Embedding.inl) H) :
    ∃ N m : ℕ, ∃ p' : (ι ⊕ Fin m) → Finset (α ⊕ Fin N), ∃ A',
      IsRootedLabeledAbsorber r k p X N m p' A' := by
  let := Fintype.ofFinite ν
  let := Fintype.ofFinite κ
  classical
  let V : α ⊕ ν ↪ α ⊕ Fin (Fintype.card ν) :=
    Function.Embedding.sumMap (Function.Embedding.refl α) (Fintype.equivFin ν).toEmbedding
  let L : (ι ⊕ κ) ≃ (ι ⊕ Fin (Fintype.card κ)) :=
    Equiv.sumCongr (Equiv.refl ι) (Fintype.equivFin κ)
  let p' := fun a => (q (L.symm a)).map V
  have hp' (a : ι ⊕ κ) : p' (L a) = (q a).map V := by simp [p']
  have hX : (X.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)).map L.toEmbedding =
      X.map Function.Embedding.inl := by rw [map_map]; rfl
  refine ⟨Fintype.card ν, Fintype.card κ, p', A.map L.toEmbedding, ?_⟩
  constructor
  · intro i
    change (q (Sum.inl i)).map V = _
    rw [hroots, map_map]
    rfl
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨j, rfl⟩ := hnew b hb
    exact ⟨Fintype.equivFin κ j, rfl⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨v, hv⟩ := hfresh b hb
    refine ⟨Fintype.equivFin ν v, ?_⟩
    change Sum.inr (Fintype.equivFin ν v) ∈ p' (L b)
    rw [hp']
    exact mem_map.mpr ⟨Sum.inr v, hv, rfl⟩
  · obtain ⟨H, hH⟩ := hoff
    exact ⟨_, (hH.map_vertices V).map_labels p' L.toEmbedding hp'⟩
  · obtain ⟨H, hH⟩ := hon
    have h := (hH.map_vertices V).map_labels p' L.toEmbedding hp'
    rw [map_union, hX] at h
    exact ⟨_, h⟩

end ExistenceOfDesigns.Uniform
