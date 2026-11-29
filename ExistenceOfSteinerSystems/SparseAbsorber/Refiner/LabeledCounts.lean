/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multigraph
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Counting labeled pairs with bounded support multiplicity

## Main statements

* `labeled_pair_card_le_multiplicity`: labeled pairs inside `S` with multiplicity at most `q`
  number at most `q * S.card.choose 2`.
* `labeled_pair_degree_le_multiplicity`: their degrees are at most `q * (S.card - 1)`.
* `family_card_le_one_add_participation`: a family of pieces is bounded by its participation.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
private lemma card_le_fiber_bound_mul_image (f : ι → κ) (X : Finset ι) (q : ℕ)
    (hq : ∀ e, (X.filter (f · = e)).card ≤ q) :
    X.card ≤ q * (X.image f).card := by
  rw [card_eq_sum_card_image f X]
  calc
    _ ≤ ∑ _e ∈ X.image f, q := sum_le_sum (fun e _ => hq e)
    _ = _ := by simp [Nat.mul_comm]

omit [DecidableEq ι] in
lemma labeled_pair_card_le_multiplicity (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (q : ℕ) (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2)
    (hq : ∀ e, (X.filter (p · = e)).card ≤ q) :
    X.card ≤ q * S.card.choose 2 := by
  have himage : X.image p ⊆ S.powersetCard 2 := by
    rintro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact hs i hi
  exact (card_le_fiber_bound_mul_image p X q hq).trans
    (Nat.mul_le_mul_left q ((card_le_card himage).trans_eq (card_powersetCard _ _)))

omit [DecidableEq ι] in
lemma labeled_pair_degree_le_multiplicity (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (q : ℕ) (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2)
    (hq : ∀ e, (X.filter (p · = e)).card ≤ q) (v : α) :
    labeledPairDegree p X v ≤ q * (S.card - 1) := by
  let E := X.filter (v ∈ p ·)
  have hEq : ∀ e, (E.filter (p · = e)).card ≤ q := fun e =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hq e)
  have himage : E.image p ⊆ (S.powersetCard 2).filter (v ∈ ·) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hiX,hvi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs i hiX,hvi⟩
  have hdeg : (E.image p).card ≤ S.card - 1 := by
    have h := card_le_card himage
    change (E.image p).card ≤ Pseudorandom.degree (S.powersetCard 2) v at h
    rw [degree_pairs] at h
    split_ifs at h <;> omega
  exact (card_le_fiber_bound_mul_image p E q hEq).trans (Nat.mul_le_mul_left q hdeg)

omit [DecidableEq ι] in
private lemma sum_labeledPairDegree (p : ι → Finset α) (X : Finset ι) (S : Finset α) :
    ∑ v ∈ S, labeledPairDegree p X v = ∑ i ∈ X, (S ∩ p i).card := by
  unfold labeledPairDegree
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← card_filter]
  congr 1

omit [DecidableEq ι] in
private lemma sum_labeledPairDegree_of_supported (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (hs : ∀ i ∈ X, p i ⊆ S) :
    ∑ v ∈ S, labeledPairDegree p X v = ∑ i ∈ X, (p i).card := by
  rw [sum_labeledPairDegree]
  apply sum_congr rfl
  intro i hi
  rw [inter_eq_right.mpr (hs i hi)]

omit [DecidableEq ι] in
lemma sum_labeled_pair_degrees (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2) :
    ∑ v ∈ S, labeledPairDegree p X v = X.card * 2 := by
  rw [sum_labeledPairDegree_of_supported p X S (fun i hi => (mem_powersetCard.mp (hs i hi)).1)]
  calc
    _ = ∑ _i ∈ X, 2 := sum_congr rfl (fun i hi => (mem_powersetCard.mp (hs i hi)).2)
    _ = _ := by simp

omit [DecidableEq ι] in
lemma labeled_pair_card_le_degree (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (d : ℕ) (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2)
    (hd : ∀ v ∈ S, labeledPairDegree p X v ≤ d) :
    X.card ≤ S.card * d := by
  have hsum : X.card * 2 ≤ S.card * d := by
    rw [← sum_labeled_pair_degrees p X S hs]
    calc
      _ ≤ ∑ _v ∈ S, d := sum_le_sum (fun v hv => hd v hv)
      _ = _ := by simp
  omega

omit [DecidableEq ι] in
private lemma labeled_pair_degree_eq_zero_of_not_supported (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (hs : ∀ i ∈ X, p i ⊆ S) {v : α} (hv : v ∉ S) :
    labeledPairDegree p X v = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i hi hvi
  exact hv (hs i hi hvi)

omit [DecidableEq ι] in
private lemma family_card_le_one_add_sum_card (H : Finset (Finset ι)) :
    H.card ≤ 1 + ∑ Q ∈ H, Q.card := by
  classical
  have hsub : H ⊆ insert ∅ (H.erase ∅) := by
    intro Q hQ
    by_cases hQ0 : Q = ∅
    · exact mem_insert.mpr (Or.inl hQ0)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hQ0,hQ⟩))
  have hcard : (H.erase ∅).card ≤ ∑ Q ∈ H.erase ∅, Q.card := by
    calc
      _ = ∑ _Q ∈ H.erase ∅, 1 := by simp
      _ ≤ _ := sum_le_sum (fun Q hQ => card_pos.mpr (nonempty_iff_ne_empty.mpr
        (mem_erase.mp hQ).1))
  have hsum : (∑ Q ∈ H.erase ∅, Q.card) ≤ ∑ Q ∈ H, Q.card :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hi := card_insert_le (∅ : Finset ι) (H.erase ∅)
  have hs := card_le_card hsub
  omega

lemma family_card_le_one_add_participation (H : Finset (Finset ι))
    (E : Finset ι) (C : ℕ) (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hdeg : ∀ i ∈ E, Pseudorandom.degree H i ≤ C) :
    H.card ≤ 1 + E.card * C := by
  have hsum : (∑ Q ∈ H, Q.card) = ∑ i ∈ E, Pseudorandom.degree H i := by
    exact (sum_labeledPairDegree_of_supported id H E hsub).symm
  apply (family_card_le_one_add_sum_card H).trans
  rw [hsum]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ E, C := sum_le_sum (fun i hi => hdeg i hi)
    _ = _ := by simp

end ExistenceOfSteinerSystems
