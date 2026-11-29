/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relabeling refiners

Injective maps on edge labels preserve multiplicity, divisibility and all
partition certificates. Vertex supports are unchanged by this operation.

## Main statements

* `labeledPairDivisible_map_iff`: relabeling edges preserves divisibility.
* `IsLabeledPairRefinerWithRemainder.map_labels`: relabeling edges preserves refiners.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma labeledPairDegree_map_preserving_support (p : ι → Finset α) (p' : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) (E : Finset ι) (v : α) :
    labeledPairDegree p' (E.map f) v = labeledPairDegree p E v := by
  unfold labeledPairDegree
  rw [filter_map]
  simp only [Function.comp_apply, hf, card_map]

omit [DecidableEq ι] [DecidableEq κ] in
lemma labeledPairDivisible_map_iff (k : ℕ) (p : ι → Finset α) (p' : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) (E : Finset ι) :
    IsLabeledPairDivisible k p' (E.map f) ↔ IsLabeledPairDivisible k p E := by
  simp only [IsLabeledPairDivisible, card_map, labeledPairDegree_map_preserving_support p p' f hf]

lemma map_biUnion_labels (J : Finset (Finset ι)) (f : ι ↪ κ) :
    (J.map (mapEmbedding f).toEmbedding).biUnion id = (J.biUnion id).map f := by
  ext e
  simp only [mem_biUnion, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, id_eq]
  aesop

omit [DecidableEq ι] [DecidableEq κ] in
lemma pairwiseDisjoint_map_labels {J : Finset (Finset ι)}
    (hJ : (J : Set (Finset ι)).PairwiseDisjoint id) (f : ι ↪ κ) :
    ((J.map (mapEmbedding f).toEmbedding : Finset (Finset κ)) : Set (Finset
      κ)).PairwiseDisjoint id := by
  intro Q hQ U hU hQU
  obtain ⟨Q, hQJ, rfl⟩ := mem_map.mp hQ
  obtain ⟨U, hUJ, rfl⟩ := mem_map.mp hU
  change Disjoint (Q.map f) (U.map f)
  rw [disjoint_map]
  exact hJ hQJ hUJ (fun h => hQU (congrArg (fun e => e.map f) h))

lemma IsLabeledPairRefinerWithRemainder.map_labels
    {k : ℕ} {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledPairRefinerWithRemainder k p R X Y H)
    (p' : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) :
    IsLabeledPairRefinerWithRemainder k p' (R.map f) (X.map f) (Y.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  constructor
  · simpa only [disjoint_map] using h.disjoint
  · rw [← map_union]
    exact map_subset_map.mpr h.remainder_subset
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
    have hLdiv₀ : IsLabeledPairDivisible k p L₀ :=
      (labeledPairDivisible_map_iff k p p' f hf L₀).mp (hL₀ ▸ hLdiv)
    obtain ⟨J, hJH, hJdisj, hJsub, hJrem⟩ := h.refine L₀ hL₀X hLdiv₀
    refine ⟨J.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hJH,
      pairwiseDisjoint_map_labels hJdisj f, ?_, ?_⟩
    · rw [map_biUnion_labels, hL₀, ← map_union]
      exact map_subset_map.mpr hJsub
    · rw [map_biUnion_labels, hL₀, ← map_union, ← Finset.map_sdiff]
      exact map_subset_map.mpr hJrem

end ExistenceOfSteinerSystems
