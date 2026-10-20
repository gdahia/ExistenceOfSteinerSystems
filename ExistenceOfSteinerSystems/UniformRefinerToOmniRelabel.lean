/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerToOmniAssembly
public import ExistenceOfSteinerSystems.UniformRefinerLabelMap

/-! # Relabeling full refiners and omni-absorbers -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

lemma IsLabeledRefiner.map_labels {r k : ℕ} {p : ι → Finset α}
    {R X : Finset ι} {H : Finset (Finset ι)} (h : IsLabeledRefiner r k p R X H)
    (p' : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) :
    IsLabeledRefiner r k p' (R.map f) (X.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  constructor
  · simpa only [disjoint_map] using h.disjoint
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    exact (labeledDivisible_map_iff r k p p' f hf Q).mpr (h.divisible Q hQH)
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [← map_union]
    exact map_subset_map.mpr (h.subset Q hQH)
  · intro L hLX hLdiv
    obtain ⟨L₀, hL₀X, hL₀⟩ := subset_map_iff.mp hLX
    have hLdiv₀ := (labeledDivisible_map_iff r k p p' f hf L₀).mp (hL₀ ▸ hLdiv)
    obtain ⟨J, hJH, hJdisj, hJcover⟩ := h.refine L₀ hL₀X hLdiv₀
    refine ⟨J.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hJH,
      pairwiseDisjoint_map_labels hJdisj f, ?_⟩
    rw [map_biUnion_labels, hJcover, map_union, hL₀]

lemma IsLabeledOmniAbsorber.map_labels {r k : ℕ} {p : ι → Finset α}
    {R X : Finset ι} {H : Finset (Finset ι)} (h : IsLabeledOmniAbsorber r k p R X H)
    (p' : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) :
    IsLabeledOmniAbsorber r k p' (R.map f) (X.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  refine ⟨h.toIsLabeledRefiner.map_labels p' f hf, ?_⟩
  intro Q hQ
  obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
  obtain ⟨t, ht⟩ := h.cliques Q hQH
  exact ⟨t, ht.map_labels p' f hf⟩

lemma IsLabeledRefiner.erase_empty {r k : ℕ} {p : ι → Finset α}
    {R X : Finset ι} {H : Finset (Finset ι)} (h : IsLabeledRefiner r k p R X H) :
    IsLabeledRefiner r k p R X (H.erase ∅) := by
  refine ⟨h.disjoint, fun Q hQ => h.divisible Q (mem_of_mem_erase hQ),
    fun Q hQ => h.subset Q (mem_of_mem_erase hQ), ?_⟩
  intro L hLX hL
  obtain ⟨J, hJ, hdisj, hcover⟩ := h.refine L hLX hL
  refine ⟨J.erase ∅, erase_subset_erase _ hJ,
    fun Q hQ T hT hQT => hdisj (mem_of_mem_erase hQ) (mem_of_mem_erase hT) hQT, ?_⟩
  have heq : (J.erase ∅).biUnion id = J.biUnion id := by
    ext i
    simp only [mem_biUnion, mem_erase, id_eq]
    constructor
    · rintro ⟨Q, ⟨_, hQ⟩, hi⟩
      exact ⟨Q, hQ, hi⟩
    · rintro ⟨Q, hQ, hi⟩
      exact ⟨Q, ⟨ne_empty_of_mem hi, hQ⟩, hi⟩
  exact heq.trans hcover

end SteinerSystems.Uniform
