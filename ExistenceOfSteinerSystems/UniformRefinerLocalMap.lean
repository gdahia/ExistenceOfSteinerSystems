/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerLocal
public import ExistenceOfSteinerSystems.UniformRefinerLabelMap

/-! # Relabeling local refiners while preserving their input edges -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

lemma IsLocalRefiner.congr_on {r k : ℕ} {S : Finset α}
    {p p' : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLocalRefiner r k S p R X Y H)
    (hp : ∀ i ∈ X ∪ R, p i = p' i) : IsLocalRefiner r k S p' R X Y H := by
  refine ⟨h.disjoint, h.remainder_subset,
    h.reserve_divisible.congr_on (fun i hi => hp i (mem_union_right _ hi)),
    fun Q hQ => (h.divisible Q hQ).congr_on (fun i hi => hp i (h.subset Q hQ hi)),
    h.subset, ?_⟩
  intro L hLX hL
  apply h.refine L hLX
  apply hL.congr_on
  intro i hi
  rw [hp i (mem_union_left _ (hLX hi))]

lemma IsLocalRefiner.map_labels {r k : ℕ} {S : Finset α}
    {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLocalRefiner r k S p R X Y H)
    (p' : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) :
    IsLocalRefiner r k S p' (R.map f) (X.map f) (Y.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  refine ⟨by simpa only [disjoint_map] using h.disjoint,
    map_subset_map.mpr h.remainder_subset,
    (labeledDivisible_map_iff r k p p' f hf R).mpr h.reserve_divisible, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    exact (labeledDivisible_map_iff r k p p' f hf Q).mpr (h.divisible Q hQH)
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [← map_union]
    exact map_subset_map.mpr (h.subset Q hQH)
  · intro L hLX hL
    obtain ⟨L₀, hL₀X, hL₀⟩ := subset_map_iff.mp hLX
    have hLdiv : IsLabeledDivisible (r - S.card) (k - S.card)
        (fun i => p i \ S) L₀ :=
      (labeledDivisible_map_iff (r - S.card) (k - S.card)
        (fun i => p i \ S) (fun i => p' i \ S) f
        (fun i => by rw [hf]) L₀).mp (hL₀ ▸ hL)
    obtain ⟨J, hJH, hJdisj, hJsub, hJrem⟩ := h.refine L₀ hL₀X hLdiv
    refine ⟨J.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hJH,
      pairwiseDisjoint_map_labels hJdisj f, ?_, ?_⟩
    · rw [map_biUnion_labels, hL₀, ← map_union]
      exact map_subset_map.mpr hJsub
    · rw [map_biUnion_labels, hL₀, ← map_union, ← Finset.map_sdiff]
      exact map_subset_map.mpr hJrem

/-- Only active labels need preserve supports under the embedding. -/
lemma IsLocalRefiner.map_labels_on {r k : ℕ} {S : Finset α}
    {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLocalRefiner r k S p R X Y H)
    (p' : κ → Finset α) (f : ι ↪ κ)
    (hf : ∀ i ∈ X ∪ R, p' (f i) = p i) :
    IsLocalRefiner r k S p' (R.map f) (X.map f) (Y.map f)
      (H.map (mapEmbedding f).toEmbedding) :=
  (h.congr_on (fun i hi => (hf i hi).symm)).map_labels p' f (fun _ => rfl)

end SteinerSystems.Uniform
