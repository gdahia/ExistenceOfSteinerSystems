/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerVertexMap
public import ExistenceOfDesigns.UniformRefinerFlatness
public import Mathlib.GroupTheory.Perm.Finite

/-! # Permuting a fresh pool preserves local refinement and flatness -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma map_poolPermutation_of_disjoint (W T : Finset α) (π : Equiv.Perm ↥W)
    (hTW : Disjoint T W) : T.map (Equiv.Perm.ofSubtype π).toEmbedding = T := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    change Equiv.Perm.ofSubtype π u ∈ T
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem π (fun huW => disjoint_left.mp hTW hu huW)]
    exact hu
  · intro hv
    refine mem_map.mpr ⟨v, hv, ?_⟩
    exact Equiv.Perm.ofSubtype_apply_of_not_mem π (fun hvW => disjoint_left.mp hTW hv hvW)

lemma poolPermutation_mem (W : Finset α) (π : Equiv.Perm ↥W) {v : α} (hv : v ∈ W) :
    Equiv.Perm.ofSubtype π v ∈ W := by
  rw [Equiv.Perm.ofSubtype_apply_of_mem π hv]
  exact (π ⟨v, hv⟩).property

lemma map_poolPermutation_subset {W T Z : Finset α} (π : Equiv.Perm ↥W)
    (hWZ : W ⊆ Z) (hTZ : T ⊆ Z) : T.map (Equiv.Perm.ofSubtype π).toEmbedding ⊆ Z := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
  by_cases huW : u ∈ W
  · exact hWZ (poolPermutation_mem W π huW)
  · simpa only [Equiv.toEmbedding_apply, Equiv.Perm.ofSubtype_apply_of_not_mem π huW] using hTZ hu

lemma map_poolPermutation_self {W Z : Finset α} (π : Equiv.Perm ↥W) (hWZ : W ⊆ Z) :
    Z.map (Equiv.Perm.ofSubtype π).toEmbedding = Z := by
  exact eq_of_subset_of_card_le (map_poolPermutation_subset π hWZ (Subset.refl _))
    (by rw [card_map])

lemma map_poolPermutation_fresh (W T : Finset α) (π : Equiv.Perm ↥W)
    (h : (T ∩ W).Nonempty) :
    (T.map (Equiv.Perm.ofSubtype π).toEmbedding ∩ W).Nonempty := by
  obtain ⟨v, hv⟩ := h
  exact ⟨Equiv.Perm.ofSubtype π v,
    mem_inter.mpr ⟨mem_map.mpr ⟨v, (mem_inter.mp hv).1, rfl⟩,
      poolPermutation_mem W π (mem_inter.mp hv).2⟩⟩

omit [DecidableEq ι] in
lemma IsFlat.poolPermutation {p : ι → Finset α} {X : Finset ι} {Z W : Finset α}
    {i : ℕ} (h : IsFlat p X Z i) (π : Equiv.Perm ↥W) (hWZ : W ⊆ Z) :
    IsFlat (fun e => (p e).map (Equiv.Perm.ofSubtype π).toEmbedding) X Z i := by
  intro e he
  rw [← map_poolPermutation_self π hWZ, ← Finset.map_sdiff, card_map]
  exact h e he

lemma IsLocalRefiner.poolPermutation {r k : ℕ} {S W : Finset α}
    {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLocalRefiner r k S p R X Y H) (π : Equiv.Perm ↥W) (hSW : Disjoint S W) :
    IsLocalRefiner r k S (fun e => (p e).map (Equiv.Perm.ofSubtype π).toEmbedding) R X Y H := by
  have hm := h.equiv_vertices (Equiv.Perm.ofSubtype π)
  rwa [map_poolPermutation_of_disjoint W S π hSW] at hm

end ExistenceOfDesigns.Uniform
