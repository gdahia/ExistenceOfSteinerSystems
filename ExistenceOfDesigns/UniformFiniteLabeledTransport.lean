/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledAbsorber

/-! # Transport of finite labeled absorbers across equivalences -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α β ι κ : Type*} [DecidableEq α] [DecidableEq β]
  [DecidableEq ι] [DecidableEq κ]

lemma IsRootedLabeledAbsorber.map_equivs {r k N m : ℕ}
    {p : ι → Finset α} {X : Finset ι}
    {p' : (ι ⊕ Fin m) → Finset (α ⊕ Fin N)} {A : Finset (ι ⊕ Fin m)}
    (h : IsRootedLabeledAbsorber r k p X N m p' A)
    (e : α ≃ β) (f : ι ≃ κ) (q : κ → Finset β)
    (hq : ∀ i, q (f i) = (p i).map e.toEmbedding) :
    ∃ q' A', IsRootedLabeledAbsorber r k q (X.map f.toEmbedding) N m q' A' := by
  classical
  let V : α ⊕ Fin N ↪ β ⊕ Fin N :=
    Function.Embedding.sumMap e.toEmbedding (Function.Embedding.refl _)
  let L : (ι ⊕ Fin m) ≃ (κ ⊕ Fin m) := Equiv.sumCongr f (Equiv.refl _)
  let q' : (κ ⊕ Fin m) → Finset (β ⊕ Fin N) := fun a => (p' (L.symm a)).map V
  have hq' (a : ι ⊕ Fin m) : q' (L a) = (p' a).map V := by simp [q']
  have hX : (X.map (Function.Embedding.inl : ι ↪ ι ⊕ Fin m)).map L.toEmbedding =
      (X.map f.toEmbedding).map Function.Embedding.inl := by rw [map_map, map_map]; rfl
  refine ⟨q', A.map L.toEmbedding, ?_⟩
  constructor
  · intro i
    change (p' (Sum.inl (f.symm i))).map V = _
    rw [h.roots]
    have hqi : q i = (p (f.symm i)).map e.toEmbedding := by simpa using hq (f.symm i)
    rw [hqi, map_map, map_map]
    rfl
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨j, rfl⟩ := h.new_labels b hb
    exact ⟨j, rfl⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨v, hv⟩ := h.fresh b hb
    refine ⟨v, ?_⟩
    change Sum.inr v ∈ q' (L b)
    rw [hq']
    exact mem_map.mpr ⟨Sum.inr v, hv, rfl⟩
  · obtain ⟨H, hH⟩ := h.off
    exact ⟨_, (hH.map_vertices V).map_labels q' L.toEmbedding hq'⟩
  · obtain ⟨H, hH⟩ := h.on
    have h := (hH.map_vertices V).map_labels q' L.toEmbedding hq'
    rw [map_union, hX] at h
    exact ⟨_, h⟩

end ExistenceOfDesigns.Uniform
