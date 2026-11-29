/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import ExistenceOfSteinerSystems.FiniteAbsorber.Size
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Assembling refinement participation bounds

Participation bounds are preserved by label maps and composition of refiners.

## Main statements

* `HasRefinementParticipation.map_labels`: relabeling edges preserves participation bounds.
* `HasRefinementParticipation.biUnion`: participation bounds of disjoint components combine.
-/

public section

namespace ExistenceOfSteinerSystems
open Finset
variable {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

lemma HasRefinementParticipation.map_labels {C : ℕ} {R X Y : Finset ι}
    {H : Finset (Finset ι)} (h : HasRefinementParticipation C R X Y H) (f : ι ↪ κ) :
    HasRefinementParticipation C (R.map f) (X.map f) (Y.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  constructor
  · intro Q hQ
    obtain ⟨Q,hQH,rfl⟩ := mem_map.mp hQ
    simpa using h.piece_card Q hQH
  · intro Q hQ
    obtain ⟨Q,hQH,rfl⟩ := mem_map.mp hQ
    simpa only [mapEmbedding_apply, RelEmbedding.coe_toEmbedding, ← map_inter, card_map]
      using h.old_card Q hQH
  · intro Q hQ
    obtain ⟨Q,hQH,rfl⟩ := mem_map.mp hQ
    simpa only [mapEmbedding_apply, RelEmbedding.coe_toEmbedding, ← map_inter, disjoint_map]
      using h.old_remainder Q hQH
  · intro i hi
    obtain ⟨i,hiX,rfl⟩ := mem_map.mp hi
    simpa only [degree_map_embedding] using h.old_degree i hiX
  · intro i hi
    obtain ⟨i,hiX,rfl⟩ := mem_map.mp hi
    simpa only [degree_map_embedding] using h.remainder_degree i hiX
  · intro i hi
    rw [← map_union] at hi
    obtain ⟨i,hiX,rfl⟩ := mem_map.mp hi
    simpa only [degree_map_embedding] using h.degree i hiX

lemma HasRefinementParticipation.add_untouched {C : ℕ} {R X Y U : Finset ι}
    {H : Finset (Finset ι)} (h : HasRefinementParticipation C R X Y H)
    (hsub : ∀ Q ∈ H, Q ⊆ X ∪ R) (hU : Disjoint U (X ∪ R)) :
    HasRefinementParticipation C R (X ∪ U) (Y ∪ U) H := by
  have hQU (Q) (hQ : Q ∈ H) : Disjoint Q U := (hU.mono_right (hsub Q hQ)).symm
  have hzero (i) (hi : i ∈ U) : Pseudorandom.degree H i = 0 :=
    degree_family_eq_zero (fun Q hQ hiQ => disjoint_left.mp (hQU Q hQ) hiQ hi)
  constructor
  · exact h.piece_card
  · intro Q hQ
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp (hQU Q hQ), union_empty]
    exact h.old_card Q hQ
  · intro Q hQ
    apply disjoint_left.mpr
    intro i hiQ hi
    obtain ⟨hiX,hiY⟩ := mem_inter.mp hi
    rcases mem_union.mp hiX with hiX | hiU
    · rcases mem_union.mp hiY with hiY | hiU
      · exact disjoint_left.mp (h.old_remainder Q hQ) hiQ (mem_inter.mpr ⟨hiX,hiY⟩)
      · exact disjoint_left.mp (hQU Q hQ) hiQ hiU
    · exact disjoint_left.mp (hQU Q hQ) hiQ hiU
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact h.old_degree i hi
    · simp [hzero i hi]
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact h.remainder_degree i hi
    · simp [hzero i hi]
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · rcases mem_union.mp hi with hi | hi
      · exact h.degree i (mem_union_left _ hi)
      · simp [hzero i hi]
    · exact h.degree i (mem_union_right _ hi)

omit [DecidableEq τ] in
private lemma component_inter_biUnion {I : Finset τ} {S E : τ → Finset ι}
    (hdisj : (I : Set τ).PairwiseDisjoint S) (hE : ∀ j ∈ I, E j ⊆ S j)
    {i : τ} (hi : i ∈ I) {Q : Finset ι} (hQ : Q ⊆ S i) :
    Q ∩ I.biUnion E = Q ∩ E i := by
  classical
  ext x
  simp only [mem_inter, mem_biUnion]
  constructor
  · rintro ⟨hxQ,j,hj,hxE⟩
    by_cases hji : j = i
    · subst j; exact ⟨hxQ,hxE⟩
    · exact False.elim (disjoint_left.mp (hdisj hj hi hji) (hE j hj hxE) (hQ hxQ))
  · rintro ⟨hxQ,hxE⟩
    exact ⟨hxQ,i,hi,hxE⟩

omit [DecidableEq τ] in
private lemma component_degree_biUnion {I : Finset τ} {S : τ → Finset ι}
    {H : τ → Finset (Finset ι)} (hdisj : (I : Set τ).PairwiseDisjoint S)
    (hsub : ∀ j ∈ I, ∀ Q ∈ H j, Q ⊆ S j) {i : τ} (hi : i ∈ I)
    {x : ι} (hx : x ∈ S i) :
    Pseudorandom.degree (I.biUnion H) x = Pseudorandom.degree (H i) x := by
  classical
  unfold Pseudorandom.degree
  congr 1
  ext Q
  simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨⟨j,hj,hQ⟩,hxQ⟩
    by_cases hji : j = i
    · subst j; exact ⟨hQ,hxQ⟩
    · exact False.elim (disjoint_left.mp (hdisj hj hi hji) (hsub j hj Q hQ hxQ) hx)
  · rintro ⟨hQ,hxQ⟩
    exact ⟨⟨i,hi,hQ⟩,hxQ⟩

omit [DecidableEq τ] in
lemma HasRefinementParticipation.biUnion (C : ℕ) (I : Finset τ)
    (R X Y : τ → Finset ι) (H : τ → Finset (Finset ι))
    (h : ∀ i ∈ I, HasRefinementParticipation C (R i) (X i) (Y i) (H i))
    (hsub : ∀ i ∈ I, ∀ Q ∈ H i, Q ⊆ X i ∪ R i)
    (hY : ∀ i ∈ I, Y i ⊆ X i ∪ R i)
    (hdisj : (I : Set τ).PairwiseDisjoint (fun i => X i ∪ R i)) :
    HasRefinementParticipation C (I.biUnion R) (I.biUnion X) (I.biUnion Y) (I.biUnion H) := by
  classical
  have hX : ∀ i ∈ I, X i ⊆ X i ∪ R i := fun i _ => subset_union_left
  constructor
  · intro Q hQ
    obtain ⟨i,hi,hQ⟩ := mem_biUnion.mp hQ
    exact (h i hi).piece_card Q hQ
  · intro Q hQ
    obtain ⟨i,hi,hQ⟩ := mem_biUnion.mp hQ
    rw [component_inter_biUnion hdisj hX hi (hsub i hi Q hQ)]
    exact (h i hi).old_card Q hQ
  · intro Q hQ
    obtain ⟨i,hi,hQ⟩ := mem_biUnion.mp hQ
    apply disjoint_iff_inter_eq_empty.mpr
    rw [← inter_assoc, component_inter_biUnion hdisj hX hi (hsub i hi Q hQ)]
    rw [component_inter_biUnion hdisj hY hi ((inter_subset_left).trans (hsub i hi Q hQ))]
    rw [inter_assoc]
    exact (h i hi).old_remainder Q hQ |>.eq_bot
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    rw [component_degree_biUnion hdisj hsub hi (mem_union_left _ hx)]
    exact (h i hi).old_degree x hx
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    rw [component_degree_biUnion hdisj hsub hi (hY i hi hx)]
    exact (h i hi).remainder_degree x hx
  · intro x hx
    have hx' : x ∈ I.biUnion (fun i => X i ∪ R i) := by
      simpa only [biUnion_union] using hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx'
    rw [component_degree_biUnion hdisj hsub hi hx]
    exact (h i hi).degree x hx

end ExistenceOfSteinerSystems
