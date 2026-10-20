/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerEdgePushGlobalLabels
public import ExistenceOfDesigns.UniformRefinerDegree
public import ExistenceOfDesigns.UniformRefinerLabelMap

/-! # Bounds for simultaneous edge pushes -/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

lemma globalEdgePushReserve_degree_le (r : ℕ) {k M : ℕ}
    (p S : ι → Finset α) (I : Finset ι)
    (hS : ∀ i ∈ I, (S i).card = k) (v : Finset α) (hv : v.card ≤ r) :
    labeledSubsetDegree (globalEdgePushSupport p M) (globalEdgePushReserve r M p S I) v ≤
      M * (k - v.card).choose (r - v.card) * (I.filter (fun i => v ⊆ S i)).card := by
  calc
    _ ≤ ∑ i ∈ I, labeledSubsetDegree (globalEdgePushSupport p M)
        ((edgePushReserve r M (S i) (p i)).map (edgePushLabelEmbedding M i)) v :=
      labeledSubsetDegree_biUnion_le _ _ _ _
    _ = ∑ i ∈ I, M * subsetDegree (((S i).powersetCard r).erase (p i)) v := by
      apply sum_congr rfl
      intro i hi
      rw [labeledSubsetDegree_map_preserving_support (edgePushSupport M (p i)) _ _
        (globalEdgePushSupport_embedding p M i), edgePushReserve_degree]
    _ ≤ ∑ i ∈ I, M * (if v ⊆ S i then (k - v.card).choose (r - v.card) else 0) := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      have h : subsetDegree (((S i).powersetCard r).erase (p i)) v ≤
          subsetDegree ((S i).powersetCard r) v :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      apply h.trans
      by_cases hvS : v ⊆ S i
      · rw [ite_eq_left hvS, subsetDegree_powersetCard r (S i) v hvS hv, hS i hi]
      · rw [ite_eq_right hvS]
        apply le_of_eq
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hvS ((mem_filter.mp he).2.trans (mem_powersetCard.mp (mem_filter.mp he).1).1)
    _ = _ := by
      simp only [mul_ite, mul_zero]
      rw [← sum_filter]
      simp [Nat.mul_comm]

omit [DecidableEq ι] in
lemma globalEdgePushClique_support_subset (r : ℕ) {M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (i : ι) (he : p i ∈ (S i).powersetCard r) :
    (globalEdgePushClique r hM p S i).biUnion (globalEdgePushSupport p M) ⊆ S i := by
  intro v hv
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv
  obtain ⟨j, hjC, rfl⟩ := mem_map.mp hj
  rw [globalEdgePushSupport_embedding] at hvj
  exact edgePush_support_subset r (S i) (p i) he (edgePushClique_subset r hM _ _ hjC) hvj

lemma globalEdgePushFamily_vertex_incidence_le (r : ℕ) {M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (I : Finset ι) (he : ∀ i ∈ I, p i ∈ (S i).powersetCard r)
    (v : Finset α) :
    ((globalEdgePushFamily r hM p S I).filter
      (fun Q => v ⊆ Q.biUnion (globalEdgePushSupport p M))).card ≤
      (I.filter (fun i => v ⊆ S i)).card := by
  have hsub : (globalEdgePushFamily r hM p S I).filter
      (fun Q => v ⊆ Q.biUnion (globalEdgePushSupport p M)) ⊆
      (I.filter (fun i => v ⊆ S i)).image (globalEdgePushClique r hM p S) := by
    intro Q hQ
    obtain ⟨hQH, hvQ⟩ := mem_filter.mp hQ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQH
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi,
      hvQ.trans (globalEdgePushClique_support_subset r hM p S i (he i hi))⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

lemma globalEdgePushFamily_degree_le (r : ℕ) {M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (I : Finset ι) (j : GlobalEdgePushLabel α ι M) :
    Pseudorandom.degree (globalEdgePushFamily r hM p S I) j ≤ 1 := by
  apply (card_le_card (show (globalEdgePushFamily r hM p S I).filter (j ∈ ·) ⊆
      {globalEdgePushClique r hM p S (edgePushOwner j)} from ?_)).trans
    (by simp)
  intro Q hQ
  obtain ⟨hQH, hjQ⟩ := mem_filter.mp hQ
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hQH
  have howner : edgePushOwner j = i := edgePushOwner_mem_map hjQ
  simp [howner]

lemma globalEdgePushReserve_card_le (r : ℕ) {k M : ℕ} (p S : ι → Finset α) (I : Finset ι)
    (hS : ∀ i ∈ I, (S i).card = k) :
    (globalEdgePushReserve r M p S I).card ≤ M * k.choose r * I.card := by
  calc
    _ ≤ ∑ i ∈ I, ((edgePushReserve r M (S i) (p i)).map (edgePushLabelEmbedding M i)).card :=
      card_biUnion_le
    _ = ∑ i ∈ I, M * (((S i).powersetCard r).erase (p i)).card := by
      simp only [card_map, edgePushReserve_card]
    _ ≤ ∑ _i ∈ I, M * k.choose r := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      exact (card_le_card (erase_subset _ _)).trans_eq (by rw [card_powersetCard, hS i hi])
    _ = _ := by simp [Nat.mul_comm]

lemma globalEdgePushReserve_uniform (r : ℕ) {M : ℕ} (p S : ι → Finset α) (I : Finset ι) :
    ∀ j ∈ globalEdgePushReserve r M p S I, (globalEdgePushSupport p M j).card = r := by
  intro j hj
  obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hji
  rw [globalEdgePushSupport_embedding]
  cases x with
  | none => exact False.elim (none_notMem_edgePushReserve r M (S i) (p i) hx)
  | some x => exact (mem_powersetCard.mp (mem_erase.mp ((mem_edgePushReserve r).mp hx)).2).2

lemma globalEdgePushReserve_meets_pool (r : ℕ) {M : ℕ} (p S : ι → Finset α) (I : Finset ι)
    (Y : Finset α) (he : ∀ i ∈ I, (p i).card = r)
    (hS : ∀ i ∈ I, S i ⊆ p i ∪ Y) :
    ∀ j ∈ globalEdgePushReserve r M p S I, ∃ v ∈ globalEdgePushSupport p M j, v ∈ Y := by
  intro j hj
  obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hji
  rw [globalEdgePushSupport_embedding]
  exact edgePushReserve_meets_pool r (S i) (p i) Y (he i hi) (hS i hi) hx

end ExistenceOfDesigns.Uniform
