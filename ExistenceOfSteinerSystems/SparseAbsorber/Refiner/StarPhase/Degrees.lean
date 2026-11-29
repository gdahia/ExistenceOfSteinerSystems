/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Basic
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Quantitative bounds for local star reserves

## Main statements

* `localStarFamily_label_degree_le`: label degrees in a local star family are bounded by the
  template degree.
* `localStarFamily_participation`: local star refiners have bounded participation.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α β ι κ : Type} [DecidableEq α] [DecidableEq β]
  [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
private lemma labeledPairDegree_mono (p : ι → Finset α) {E F : Finset ι}
    (h : E ⊆ F) (v : α) : labeledPairDegree p E v ≤ labeledPairDegree p F v :=
  card_le_card (filter_subset_filter _ h)

omit [DecidableEq κ] in
lemma labeledPairDegree_biUnion_le (p : ι → Finset α) (I : Finset κ)
    (E : κ → Finset ι) (v : α) :
    labeledPairDegree p (I.biUnion E) v ≤ ∑ i ∈ I, labeledPairDegree p (E i) v := by
  unfold labeledPairDegree
  have heq : (I.biUnion E).filter (v ∈ p ·) =
      I.biUnion (fun i => (E i).filter (v ∈ p ·)) := by
    ext e
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [heq]
  exact card_biUnion_le

private lemma localStarReserve_subset_all_copies {M : ℕ} {H J : Finset (Finset β)}
    (hJ : J ⊆ H) :
    localStarReserve M H J ⊆ H.biUnion
      (fun T => (univ : Finset (Fin (M + 1))).biUnion (localStarPiece M T)) := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨⟨e, j⟩, hej, rfl⟩ := mem_map.mp hi
    obtain ⟨T, hT, heT⟩ := mem_biUnion.mp (mem_product.mp hej).1
    refine mem_biUnion.mpr ⟨T, hT, mem_biUnion.mpr ⟨j.castSucc, mem_univ _, ?_⟩⟩
    exact (inr_mem_localStarPiece M T j.castSucc j.castSucc e).mpr ⟨heT, rfl⟩
  · obtain ⟨T, hT, hiT⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨T, hJ hT, mem_biUnion.mpr ⟨Fin.last M, mem_univ _, hiT⟩⟩

lemma localStarReserve_center_degree_le {M q : ℕ} {H J : Finset (Finset β)}
    (hH : IsUniform H q) (hJ : J ⊆ H) :
    labeledPairDegree (localStarSupport M) (localStarReserve M H J) none ≤
      H.card * ((M + 1) * q) := by
  calc
    _ ≤ labeledPairDegree (localStarSupport M)
        (H.biUnion (fun T => univ.biUnion (localStarPiece M T))) none :=
      labeledPairDegree_mono _ (localStarReserve_subset_all_copies hJ) _
    _ ≤ ∑ T ∈ H, labeledPairDegree (localStarSupport M)
        (univ.biUnion (localStarPiece M T)) none := labeledPairDegree_biUnion_le _ _ _ _
    _ ≤ ∑ T ∈ H, ∑ j : Fin (M + 1),
        labeledPairDegree (localStarSupport M) (localStarPiece M T j) none :=
      sum_le_sum (fun _ _ => labeledPairDegree_biUnion_le _ _ _ _)
    _ = _ := by
      simp only [localStarPiece_center_degree, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
      rw [sum_congr rfl (fun T hT => by rw [hH T hT])]
      simp

lemma localStarReserve_leaf_degree_le {M q : ℕ} {H J : Finset (Finset β)}
    (hH : IsUniform H q) (hJ : J ⊆ H) (v : β) :
    labeledPairDegree (localStarSupport M) (localStarReserve M H J) (some v) ≤
      degree H v * ((M + 1) * q) := by
  calc
    _ ≤ labeledPairDegree (localStarSupport M)
        (H.biUnion (fun T => univ.biUnion (localStarPiece M T))) (some v) :=
      labeledPairDegree_mono _ (localStarReserve_subset_all_copies hJ) _
    _ ≤ ∑ T ∈ H, labeledPairDegree (localStarSupport M)
        (univ.biUnion (localStarPiece M T)) (some v) := labeledPairDegree_biUnion_le _ _ _ _
    _ ≤ ∑ T ∈ H, ∑ j : Fin (M + 1),
        labeledPairDegree (localStarSupport M) (localStarPiece M T j) (some v) :=
      sum_le_sum (fun _ _ => labeledPairDegree_biUnion_le _ _ _ _)
    _ = _ := by
      simp only [localStarPiece_leaf_degree, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      simp only [mul_ite, mul_zero]
      rw [← sum_filter]
      rw [sum_congr rfl (fun T hT => by rw [hH T (mem_filter.mp hT).1])]
      simp [degree]

private lemma localStarFamily_inl_degree (M : ℕ) (H : Finset (Finset β)) (v : β) :
    degree (localStarFamily M H) (Sum.inl v) = degree H v := by
  unfold degree localStarFamily
  rw [filter_image, card_image_of_injective _ (localStarPiece_injective M 0)]
  simp only [inl_mem_localStarPiece]

lemma localStarFamily_label_degree_le {M D : ℕ} {H : Finset (Finset β)}
    (hH : ∀ v, degree H v ≤ D) (i : LocalStarLabel β M) :
    degree (localStarFamily M H) i ≤ D := by
  cases i with
  | inl v => rw [localStarFamily_inl_degree]; exact hH v
  | inr e =>
    by_cases he : e.1.card = 2
    · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.1.card by omega)
      apply (card_le_card (show (localStarFamily M H).filter (Sum.inr e ∈ ·) ⊆
        (localStarFamily M H).filter (Sum.inl v ∈ ·) from ?_)).trans
        ((localStarFamily_inl_degree M H v).trans_le (hH v))
      intro Q hQ
      obtain ⟨hQH, heQ⟩ := mem_filter.mp hQ
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hQH
      have heT := (inr_mem_localStarPiece M T 0 e.2 e.1).mp heQ
      exact mem_filter.mpr ⟨mem_image.mpr ⟨T, hT, rfl⟩,
        (inl_mem_localStarPiece M T 0 v).mpr ((mem_powersetCard.mp heT.1).1 hv)⟩
    · have hz : degree (localStarFamily M H) (Sum.inr e) = 0 := by
        apply degree_family_eq_zero
        intro Q hQ heQ
        obtain ⟨T, _, rfl⟩ := mem_image.mp hQ
        exact he (mem_powersetCard.mp ((inr_mem_localStarPiece M T 0 e.2 e.1).mp heQ).1).2
      rw [hz]
      exact Nat.zero_le _

lemma localStarFamily_participation {k M D : ℕ} (hk : 2 ≤ k)
    {H J : Finset (Finset β)} {X : Finset β}
    (hH : IsUniform H (k - 1)) (hX : ∀ T ∈ H, (T ∩ X).card ≤ 1)
    (hD : ∀ v, degree H v ≤ D) :
    HasRefinementParticipation (max (k.choose 2) D) (localStarReserve M H J)
      (X.map Function.Embedding.inl) (localStarRemainder M H J) (localStarFamily M H) := by
  constructor
  · intro Q hQ
    rw [(localStarFamily_piece_bounds hk hH hX hQ).1]
    exact le_max_left _ _
  · intro Q hQ
    exact (localStarFamily_piece_bounds hk hH hX hQ).2.2
  · intro Q _
    apply disjoint_right.mpr
    intro i hi _
    obtain ⟨hiX, hiY⟩ := mem_inter.mp hi
    obtain ⟨v, _, rfl⟩ := mem_map.mp hiX
    exact localStarRemainder_no_center M H J _ hiY (by simp)
  · intro i _
    exact (localStarFamily_label_degree_le hD i).trans (le_max_right _ _)
  · intro i _
    exact (localStarFamily_label_degree_le hD i).trans (le_max_right _ _)
  · intro i _
    have := (localStarFamily_label_degree_le hD i).trans (le_max_right (k.choose 2) D)
    omega

end ExistenceOfSteinerSystems
