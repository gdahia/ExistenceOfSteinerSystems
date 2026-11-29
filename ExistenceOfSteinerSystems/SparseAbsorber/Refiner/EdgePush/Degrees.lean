/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.EdgePush.Labels
import Aesop.Frontend.Tactic
import Aesop.Main
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Bounds for simultaneous edge pushes

## Main statements

* `globalEdgePushReserve_degree_le`: the reserve degree at a vertex is at most a constant times
  the number of cliques through it.
* `globalEdgePushReserve_meets_pool`: every reserve edge meets the pool.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
private lemma labeledPairDegree_biUnion_le_sum (p : ι → Finset α) (I : Finset κ)
    (E : κ → Finset ι) (v : α) :
    labeledPairDegree p (I.biUnion E) v ≤ ∑ i ∈ I, labeledPairDegree p (E i) v := by
  unfold labeledPairDegree
  have heq : (I.biUnion E).filter (fun i => v ∈ p i) =
      I.biUnion (fun j => (E j).filter (fun i => v ∈ p i)) := by
    ext i
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [heq]
  exact card_biUnion_le

lemma globalEdgePushReserve_degree_le {k M : ℕ} (p S : ι → Finset α) (I : Finset ι)
    (hS : ∀ i ∈ I, (S i).card = k) (v : α) :
    labeledPairDegree (globalEdgePushSupport p M) (globalEdgePushReserve M p S I) v ≤
      M * (k - 1) * (I.filter (fun i => v ∈ S i)).card := by
  calc
    _ ≤ ∑ i ∈ I, labeledPairDegree (globalEdgePushSupport p M)
        ((edgePushReserve M (S i) (p i)).map (edgePushLabelEmbedding M i)) v :=
      labeledPairDegree_biUnion_le_sum _ _ _ _
    _ = ∑ i ∈ I, M * Pseudorandom.degree (((S i).powersetCard 2).erase (p i)) v := by
      apply sum_congr rfl
      intro i hi
      rw [labeledPairDegree_map_preserving_support (edgePushSupport M (p i)) _ _
        (globalEdgePushSupport_embedding p M i), edgePushReserve_degree]
    _ ≤ ∑ i ∈ I, M * (if v ∈ S i then k - 1 else 0) := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      have h : Pseudorandom.degree (((S i).powersetCard 2).erase (p i)) v ≤
          Pseudorandom.degree ((S i).powersetCard 2) v :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      simpa only [degree_pairs, hS i hi] using h
    _ = _ := by
      simp only [mul_ite, mul_zero]
      rw [← sum_filter]
      simp [Nat.mul_comm]

omit [DecidableEq ι] in
private lemma globalEdgePushClique_support_subset {M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (i : ι) (he : p i ∈ (S i).powersetCard 2) :
    (globalEdgePushClique hM p S i).biUnion (globalEdgePushSupport p M) ⊆ S i := by
  intro v hv
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv
  obtain ⟨j, hjC, rfl⟩ := mem_map.mp hj
  rw [globalEdgePushSupport_embedding] at hvj
  exact edgePush_support_subset (S i) (p i) he (edgePushClique_subset hM _ _ hjC) hvj

lemma globalEdgePushFamily_vertex_incidence_le {M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (I : Finset ι) (he : ∀ i ∈ I, p i ∈ (S i).powersetCard 2)
    (v : α) :
    ((globalEdgePushFamily hM p S I).filter
      (fun Q => v ∈ Q.biUnion (globalEdgePushSupport p M))).card ≤
      (I.filter (fun i => v ∈ S i)).card := by
  have hsub : (globalEdgePushFamily hM p S I).filter
      (fun Q => v ∈ Q.biUnion (globalEdgePushSupport p M)) ⊆
      (I.filter (fun i => v ∈ S i)).image (globalEdgePushClique hM p S) := by
    intro Q hQ
    obtain ⟨hQH, hvQ⟩ := mem_filter.mp hQ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQH
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi,
      globalEdgePushClique_support_subset hM p S i (he i hi) hvQ⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

private lemma globalEdgePushFamily_degree_le {M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (I : Finset ι) (j : GlobalEdgePushLabel α ι M) :
    Pseudorandom.degree (globalEdgePushFamily hM p S I) j ≤ 1 := by
  apply (card_le_card (show (globalEdgePushFamily hM p S I).filter (j ∈ ·) ⊆
      {globalEdgePushClique hM p S (edgePushOwner j)} from ?_)).trans
    (by simp)
  intro Q hQ
  obtain ⟨hQH, hjQ⟩ := mem_filter.mp hQ
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hQH
  have howner : edgePushOwner j = i := edgePushOwner_mem_map hjQ
  simp [howner]

lemma globalEdgePushReserve_card_le {k M : ℕ} (p S : ι → Finset α) (I : Finset ι)
    (hS : ∀ i ∈ I, (S i).card = k) :
    (globalEdgePushReserve M p S I).card ≤ M * k.choose 2 * I.card := by
  calc
    _ ≤ ∑ i ∈ I, ((edgePushReserve M (S i) (p i)).map (edgePushLabelEmbedding M i)).card :=
      card_biUnion_le
    _ = ∑ i ∈ I, M * (((S i).powersetCard 2).erase (p i)).card := by
      simp only [card_map, edgePushReserve_card]
    _ ≤ ∑ _i ∈ I, M * k.choose 2 := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      exact (card_le_card (erase_subset _ _)).trans_eq (by rw [card_powersetCard, hS i hi])
    _ = _ := by simp [Nat.mul_comm]

lemma globalEdgePushReserve_uniform {M : ℕ} (p S : ι → Finset α) (I : Finset ι) :
    ∀ j ∈ globalEdgePushReserve M p S I, (globalEdgePushSupport p M j).card = 2 := by
  intro j hj
  obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hji
  rw [globalEdgePushSupport_embedding]
  cases x with
  | none => exact False.elim (none_notMem_edgePushReserve M (S i) (p i) hx)
  | some x => exact (mem_powersetCard.mp (mem_erase.mp (mem_edgePushReserve.mp hx)).2).2

lemma globalEdgePushReserve_meets_pool {M : ℕ} (p S : ι → Finset α) (I : Finset ι)
    (Y : Finset α) (he : ∀ i ∈ I, (p i).card = 2)
    (hS : ∀ i ∈ I, S i ⊆ p i ∪ Y) :
    ∀ j ∈ globalEdgePushReserve M p S I, ∃ v ∈ globalEdgePushSupport p M j, v ∈ Y := by
  intro j hj
  obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hji
  rw [globalEdgePushSupport_embedding]
  exact edgePushReserve_meets_pool (S i) (p i) Y (he i hi) (hS i hi) hx

end ExistenceOfSteinerSystems
