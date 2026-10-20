/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerRemainder
public import ExistenceOfDesigns.RefinerLabelMap

/-!
# Relabeling refiners

Injective maps on edge labels preserve multiplicity, divisibility and all
partition certificates. Vertex supports are unchanged by this operation.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma labeledSubsetDegree_map_preserving_support (p : ι → Finset α) (p' : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) (E : Finset ι) (v : Finset α) :
    labeledSubsetDegree p' (E.map f) v = labeledSubsetDegree p E v := by
  unfold labeledSubsetDegree
  rw [filter_map]
  simp only [Function.comp_apply, hf, card_map]

omit [DecidableEq ι] [DecidableEq κ] in
lemma labeledDivisible_map_iff (r k : ℕ) (p : ι → Finset α) (p' : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) (E : Finset ι) :
    IsLabeledDivisible r k p' (E.map f) ↔ IsLabeledDivisible r k p E := by
  simp only [IsLabeledDivisible, card_map, labeledSubsetDegree_map_preserving_support p p' f hf]

lemma IsLabeledRefinerWithRemainder.map_labels
    {r k : ℕ} {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledRefinerWithRemainder r k p R X Y H)
    (p' : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) :
    IsLabeledRefinerWithRemainder r k p' (R.map f) (X.map f) (Y.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  constructor
  · simpa only [disjoint_map] using h.disjoint
  · rw [← map_union]
    exact map_subset_map.mpr h.remainder_subset
  · exact (labeledDivisible_map_iff r k p p' f hf R).mpr h.reserve_divisible
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    exact (labeledDivisible_map_iff r k p p' f hf Q).mpr (h.divisible Q hQH)
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [← map_union]
    exact map_subset_map.mpr (h.subset Q hQH)
  · intro L hLX hLdiv
    obtain ⟨L₀, hL₀X, hL₀⟩ := subset_map_iff.mp hLX
    have hLdiv₀ : IsLabeledDivisible r k p L₀ :=
      (labeledDivisible_map_iff r k p p' f hf L₀).mp (hL₀ ▸ hLdiv)
    obtain ⟨J, hJH, hJdisj, hJsub, hJrem⟩ := h.refine L₀ hL₀X hLdiv₀
    refine ⟨J.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hJH,
      pairwiseDisjoint_map_labels hJdisj f, ?_, ?_⟩
    · rw [map_biUnion_labels, hL₀, ← map_union]
      exact map_subset_map.mpr hJsub
    · rw [map_biUnion_labels, hL₀, ← map_union, ← Finset.map_sdiff]
      exact map_subset_map.mpr hJrem

end ExistenceOfDesigns.Uniform
