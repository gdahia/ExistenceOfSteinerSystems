/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ComponentUnion
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Labels
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Refining one support class with the original labels

## Main statements

* `exists_labeled_parallel_class_refiner`: a parallel class keeps the original input labels and
  allocates `q` private labels per input.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

private lemma packet_participation_map_le (H : Finset (Finset ι)) (f : ι ↪ κ) (B : ℕ)
    (hH : ∀ i, (H.filter (i ∈ ·)).card ≤ B) (j : κ) :
    ((H.map (mapEmbedding f).toEmbedding).filter (j ∈ ·)).card ≤ B := by
  classical
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [filter_map, card_map]
    have heq : H.filter ((fun Q => f i ∈ Q) ∘ (mapEmbedding f).toEmbedding) =
        H.filter (i ∈ ·) := by
      ext Q
      simp only [mem_filter]
      constructor
      · rintro ⟨hQ, hi⟩
        obtain ⟨j, hjQ, hji⟩ := mem_map.mp hi
        exact ⟨hQ, f.injective hji ▸ hjQ⟩
      · rintro ⟨hQ, hi⟩
        exact ⟨hQ, mem_map.mpr ⟨i, hi, rfl⟩⟩
    rw [heq]
    exact hH i
  · have hzero : ((H.map (mapEmbedding f).toEmbedding).filter (j ∈ ·)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro Q hQ
      obtain ⟨hQH, hjQ⟩ := mem_filter.mp hQ
      obtain ⟨Q, hQ₀, rfl⟩ := mem_map.mp hQH
      obtain ⟨i, hi, hfi⟩ := mem_map.mp hjQ
      exact hj ⟨i, hfi⟩
    rw [hzero, card_empty]
    exact Nat.zero_le _

/-- A parallel class keeps the original input names and allocates `q` private labels per input. -/
theorem exists_labeled_parallel_class_refiner (k q : ℕ) (p : ι → Finset α)
    (X : Finset ι) (e : Finset α) (hq : 0 < q)
    (hc : k.choose 2 ∣ q) (hd : k - 1 ∣ q) :
    ∃ Y : Finset (MultiplicityLabel ι q),
    ∃ H : Finset (Finset (MultiplicityLabel ι q)),
      IsLabeledPairRefinerWithRemainder k (multiplicitySupport p q)
        (multiplicityReserve (multiplicityFiber p X e) q)
        (multiplicityInput (multiplicityFiber p X e) q) Y H ∧
      Y ⊆ multiplicityReserve (multiplicityFiber p X e) q ∧ Y.card ≤ q ∧
      (∀ Q ∈ H, Q.card = q ∧ (Q ∩ multiplicityInput X q).card ≤ 1) ∧
      (∀ i, (H.filter (i ∈ ·)).card ≤ 2 * 2 ^ (2 * q + 1)) ∧
      RefinesEverySubset (multiplicityReserve (multiplicityFiber p X e) q)
        (multiplicityInput (multiplicityFiber p X e) q) Y H := by
  classical
  let f := matchingTemplateLabelEmbedding q (multiplicityFiberEmbedding p X e)
  obtain ⟨Y, H, href, hYR, hYc, hQ, hdeg, hall⟩ :=
    exists_parallel_class_refiner k q (multiplicityFiber p X e).card e hq hc hd
  have hinput : (matchingInput (multiplicityFiber p X e).card q).map f =
      multiplicityInput (multiplicityFiber p X e) q := by
    rw [matchingTemplateLabelEmbedding_input, multiplicityFiberEmbedding_range]
  have hreserve : (matchingReserve (multiplicityFiber p X e).card q).map f =
      multiplicityReserve (multiplicityFiber p X e) q := by
    rw [matchingTemplateLabelEmbedding_reserve, multiplicityFiberEmbedding_range]
  have hf : ∀ j, multiplicitySupport p q (f j) = e := multiplicityTemplate_support p X e q
  have hmap := href.map_labels (multiplicitySupport p q) f hf
  rw [hinput, hreserve] at hmap
  have hall' := (show RefinesEverySubset _ _ _ _ from hall).map_labels f
  rw [hinput, hreserve] at hall'
  refine ⟨Y.map f, H.map (mapEmbedding f).toEmbedding, hmap, ?_, ?_, ?_,
    packet_participation_map_le H f _ hdeg, hall'⟩
  · rw [← hreserve]
    exact map_subset_map.mpr hYR
  · simpa only [card_map] using hYc
  · intro U hU
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hU
    refine ⟨by simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
      using (hQ Q hQH).1, ?_⟩
    have hinter : Q.map f ∩ multiplicityInput X q =
        (Q ∩ matchingInput (multiplicityFiber p X e).card q).map f := by
      rw [map_inter]
      ext j
      simp only [mem_inter]
      constructor
      · rintro ⟨hjQ, hjX⟩
        refine ⟨hjQ, ?_⟩
        obtain ⟨i, hiQ, rfl⟩ := mem_map.mp hjQ
        apply mem_map.mpr
        refine ⟨i, ?_, rfl⟩
        cases i with
        | inl i => simp
        | inr i => exact False.elim (by simp [f, matchingTemplateLabelEmbedding,
            multiplicityInput] at hjX)
      · rintro ⟨hjQ, hjI⟩
        refine ⟨hjQ, ?_⟩
        rw [hinput] at hjI
        exact map_subset_map.mpr (filter_subset _ _) hjI
    change (Q.map f ∩ multiplicityInput X q).card ≤ 1
    rw [hinter, card_map]
    exact (hQ Q hQH).2

end ExistenceOfSteinerSystems
