/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ParticipationComposition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Composition after appending fresh edge labels

## Main statements

* `compose_refiner_extension`: earlier labels stay old in the next stage, so a reserve of new
  labels avoids all previous work.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma disjoint_old_labels_of_no_inl {R : Finset (ι ⊕ κ)}
    (h : ∀ i, Sum.inl i ∉ R) (E : Finset ι) :
    Disjoint R (E.map Function.Embedding.inl) := by
  apply disjoint_left.mpr
  intro j hj hjE
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hjE
  exact h i hj

lemma labeledPairDegree_union_le (p : ι → Finset α) (E F : Finset ι) (v : α) :
    labeledPairDegree p (E ∪ F) v ≤ labeledPairDegree p E v + labeledPairDegree p F v := by
  unfold labeledPairDegree
  rw [filter_union]
  exact card_union_le _ _

lemma labeledPairDegree_mapped_union_le {p : ι → Finset α} {p' : (ι ⊕ κ) → Finset α}
    (hp : ∀ i, p' (Sum.inl i) = p i) {R : Finset ι} {R' : Finset (ι ⊕ κ)}
    {D D' : ℕ} (hD : ∀ v, labeledPairDegree p R v ≤ D)
    (hD' : ∀ v, labeledPairDegree p' R' v ≤ D') :
    ∀ v, labeledPairDegree p' (R.map Function.Embedding.inl ∪ R') v ≤ D + D' := by
  intro v
  apply (labeledPairDegree_union_le _ _ _ _).trans
  rw [labeledPairDegree_map_preserving_support (f := Function.Embedding.inl) hp]
  exact Nat.add_le_add (hD v) (hD' v)

/-- Previous auxiliary labels remain old labels in the next stage, so a
reserve consisting entirely of new labels is disjoint from all previous work. -/
theorem compose_refiner_extension {k C : ℕ}
    {p : ι → Finset α} {p' : (ι ⊕ κ) → Finset α}
    {R X Y : Finset ι} {H : Finset (Finset ι)}
    {R' Y' : Finset (ι ⊕ κ)} {H' : Finset (Finset (ι ⊕ κ))}
    (h : IsLabeledPairRefinerWithRemainder k p R X Y H)
    (hp : HasRefinementParticipation C R X Y H)
    (hsupport : ∀ i, p' (Sum.inl i) = p i)
    (h' : IsLabeledPairRefinerWithRemainder k p' R' (Y.map Function.Embedding.inl) Y' H')
    (hp' : HasRefinementParticipation C R' (Y.map Function.Embedding.inl) Y' H')
    (hnew : ∀ i, Sum.inl i ∉ R') :
    IsLabeledPairRefinerWithRemainder k p'
      (R.map Function.Embedding.inl ∪ R') (X.map Function.Embedding.inl) Y'
      (H.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ H') ∧
    HasRefinementParticipation C
      (R.map Function.Embedding.inl ∪ R') (X.map Function.Embedding.inl) Y'
      (H.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ H') := by
  have hm := h.map_labels (f := Function.Embedding.inl) hsupport
  have hpm := hp.map_labels (Function.Embedding.inl : ι ↪ ι ⊕ κ)
  have hd : Disjoint R' (X.map Function.Embedding.inl ∪ R.map Function.Embedding.inl) := by
    rw [← map_union]
    exact disjoint_old_labels_of_no_inl hnew _
  exact ⟨hm.trans h' hd, HasRefinementParticipation.trans hm h' hpm hp' hd⟩

end ExistenceOfSteinerSystems
