/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Basic
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Lemma

/-!
# Relabeling local stars

## Main statements

* `IsLabeledStarRefiner.map_labels`: relabeling edges preserves local star refiners.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α ι κ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

lemma IsLabeledStarRefiner.map_labels
    {k : ℕ} {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledStarRefiner k p R X Y H)
    (p' : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) :
    IsLabeledStarRefiner k p' (R.map f) (X.map f) (Y.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  constructor
  · simpa only [disjoint_map] using h.disjoint
  · exact map_subset_map.mpr h.remainder_subset
  · exact (labeledPairDivisible_map_iff k p p' f hf R).mpr h.reserve_divisible
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    exact (labeledPairDivisible_map_iff k p p' f hf Q).mpr (h.divisible Q hQH)
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [← map_union]
    exact map_subset_map.mpr (h.subset Q hQH)
  · intro L hLX hLdiv
    obtain ⟨L₀, hL₀X, hL₀⟩ := subset_map_iff.mp hLX
    have hLdiv₀ : k - 1 ∣ L₀.card := by simpa only [hL₀, card_map] using hLdiv
    obtain ⟨J, hJH, hJdisj, hJsub, hJrem⟩ := h.refine L₀ hL₀X hLdiv₀
    refine ⟨J.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hJH,
      pairwiseDisjoint_map_labels hJdisj f, ?_, ?_⟩
    · rw [map_biUnion_labels, hL₀, ← map_union]
      exact map_subset_map.mpr hJsub
    · rw [map_biUnion_labels, hL₀, ← map_union, ← Finset.map_sdiff]
      exact map_subset_map.mpr hJrem

end ExistenceOfSteinerSystems
