/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Disjoint unions of multiplicity refiners

The refinement of a parallel class applies to every input subset. Hence
independent parallel classes can be combined without requiring each selected
class to be divisible separately.

## Main definitions

* `RefinesEverySubset`: refinement certificates for every subset, irrespective of divisibility.

## Main statements

* `IsLabeledPairRefinerWithRemainder.biUnion`: the refiners of disjoint parallel classes combine.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

/-- Refinement certificates for every subset, irrespective of divisibility. -/
@[expose] def RefinesEverySubset (R X Y : Finset ι) (H : Finset (Finset ι)) : Prop :=
  ∀ L ⊆ X, ∃ J ⊆ H, (J : Set (Finset ι)).PairwiseDisjoint id ∧
    J.biUnion id ⊆ L ∪ R ∧ (L ∪ R) \ J.biUnion id ⊆ Y

lemma RefinesEverySubset.map_labels {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : RefinesEverySubset R X Y H) (f : ι ↪ κ) :
    RefinesEverySubset (R.map f) (X.map f) (Y.map f) (H.map (mapEmbedding f).toEmbedding) := by
  intro L hLX
  obtain ⟨L₀, hL₀X, hL₀⟩ := subset_map_iff.mp hLX
  obtain ⟨J, hJH, hJdisj, hJsub, hJrem⟩ := h L₀ hL₀X
  refine ⟨J.map (mapEmbedding f).toEmbedding, map_subset_map.mpr hJH,
    pairwiseDisjoint_map_labels hJdisj f, ?_, ?_⟩
  · rw [map_biUnion_labels, hL₀, ← map_union]
    exact map_subset_map.mpr hJsub
  · rw [map_biUnion_labels, hL₀, ← map_union, ← Finset.map_sdiff]
    exact map_subset_map.mpr hJrem

omit [DecidableEq κ] in
lemma RefinesEverySubset.biUnion (I : Finset κ)
    (R X Y : κ → Finset ι) (H : κ → Finset (Finset ι))
    (h : ∀ i ∈ I, RefinesEverySubset (R i) (X i) (Y i) (H i))
    (hsub : ∀ i ∈ I, ∀ Q ∈ H i, Q ⊆ X i ∪ R i)
    (hdisj : (I : Set κ).PairwiseDisjoint (fun i => X i ∪ R i)) :
    RefinesEverySubset (I.biUnion R) (I.biUnion X) (I.biUnion Y) (I.biUnion H) := by
  classical
  intro L hLX
  have hchoices : ∀ i, ∃ J : Finset (Finset ι), i ∈ I →
      J ⊆ H i ∧ (J : Set (Finset ι)).PairwiseDisjoint id ∧
      J.biUnion id ⊆ (L ∩ X i) ∪ R i ∧
      ((L ∩ X i) ∪ R i) \ J.biUnion id ⊆ Y i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨J, hJ⟩ := h i hi (L ∩ X i) inter_subset_right
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨∅, fun hi' => False.elim (hi hi')⟩
  choose J hJ using hchoices
  refine ⟨I.biUnion J, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨i, hi, hQi⟩ := mem_biUnion.mp hQ
    exact mem_biUnion.mpr ⟨i, hi, (hJ i hi).1 hQi⟩
  · intro Q hQ U hU hQU
    obtain ⟨i, hi, hQi⟩ := mem_biUnion.mp hQ
    obtain ⟨j, hj, hUj⟩ := mem_biUnion.mp hU
    by_cases hij : i = j
    · subst j
      exact (hJ i hi).2.1 hQi hUj hQU
    · exact (hdisj hi hj hij).mono
        (hsub i hi Q ((hJ i hi).1 hQi)) (hsub j hj U ((hJ j hj).1 hUj))
  · intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    obtain ⟨i, hi, hQi⟩ := mem_biUnion.mp hQ
    have hei := (hJ i hi).2.2.1 (mem_biUnion.mpr ⟨Q, hQi, heQ⟩)
    rcases mem_union.mp hei with heL | heR
    · exact mem_union_left _ (mem_inter.mp heL).1
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, heR⟩)
  · intro e he
    obtain ⟨heLR, heJ⟩ := mem_sdiff.mp he
    have hnot (i : κ) (hi : i ∈ I) : e ∉ (J i).biUnion id := by
      intro hei
      obtain ⟨Q, hQi, heQ⟩ := mem_biUnion.mp hei
      exact heJ (mem_biUnion.mpr ⟨Q, mem_biUnion.mpr ⟨i, hi, hQi⟩, heQ⟩)
    rcases mem_union.mp heLR with heL | heR
    · obtain ⟨i, hi, hei⟩ := mem_biUnion.mp (hLX heL)
      exact mem_biUnion.mpr ⟨i, hi, (hJ i hi).2.2.2
        (mem_sdiff.mpr ⟨mem_union_left _ (mem_inter.mpr ⟨heL, hei⟩), hnot i hi⟩)⟩
    · obtain ⟨i, hi, hei⟩ := mem_biUnion.mp heR
      exact mem_biUnion.mpr ⟨i, hi, (hJ i hi).2.2.2
        (mem_sdiff.mpr ⟨mem_union_right _ hei, hnot i hi⟩)⟩

omit [DecidableEq κ] in
private lemma IsLabeledPairDivisible.biUnion_indexed {k : ℕ} {p : ι → Finset α}
    (I : Finset κ) (R : κ → Finset ι)
    (hR : ∀ i ∈ I, IsLabeledPairDivisible k p (R i))
    (hdisj : (I : Set κ).PairwiseDisjoint R) :
    IsLabeledPairDivisible k p (I.biUnion R) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [IsLabeledPairDivisible, labeledPairDegree]
  | @insert i I hi ih =>
    rw [biUnion_insert]
    apply (hR i (mem_insert_self _ _)).union
      (ih (fun j hj => hR j (mem_insert_of_mem hj))
        (fun j hj l hl hjl => hdisj (mem_insert_of_mem hj) (mem_insert_of_mem hl) hjl))
    apply disjoint_left.mpr
    intro e hei heI
    obtain ⟨j, hj, hej⟩ := mem_biUnion.mp heI
    exact disjoint_left.mp (hdisj (mem_insert_self _ _) (mem_insert_of_mem hj)
      (fun hij => hi (hij ▸ hj))) hei hej

omit [DecidableEq κ] in
/-- Assemble the refiners of disjoint parallel classes. -/
theorem IsLabeledPairRefinerWithRemainder.biUnion
    {k : ℕ} {p : ι → Finset α} (I : Finset κ)
    (R X Y : κ → Finset ι) (H : κ → Finset (Finset ι))
    (h : ∀ i ∈ I, IsLabeledPairRefinerWithRemainder k p (R i) (X i) (Y i) (H i))
    (hall : ∀ i ∈ I, RefinesEverySubset (R i) (X i) (Y i) (H i))
    (hdisj : (I : Set κ).PairwiseDisjoint (fun i => X i ∪ R i)) :
    IsLabeledPairRefinerWithRemainder k p (I.biUnion R) (I.biUnion X) (I.biUnion Y)
      (I.biUnion H) := by
  classical
  constructor
  · apply disjoint_left.mpr
    intro e heR heX
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp heR
    obtain ⟨j, hj, hej⟩ := mem_biUnion.mp heX
    by_cases hij : i = j
    · subst j
      exact disjoint_left.mp (h i hi).disjoint hei hej
    · exact disjoint_left.mp (hdisj hi hj hij) (mem_union_right _ hei) (mem_union_left _ hej)
  · intro e heY
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp heY
    rcases mem_union.mp ((h i hi).remainder_subset hei) with heX | heR
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, heX⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, heR⟩)
  · exact IsLabeledPairDivisible.biUnion_indexed I R (fun i hi => (h i hi).reserve_divisible)
      (fun i hi j hj hij => (hdisj hi hj hij).mono subset_union_right subset_union_right)
  · intro Q hQ
    obtain ⟨i, hi, hQi⟩ := mem_biUnion.mp hQ
    exact (h i hi).divisible Q hQi
  · intro Q hQ e heQ
    obtain ⟨i, hi, hQi⟩ := mem_biUnion.mp hQ
    rcases mem_union.mp ((h i hi).subset Q hQi heQ) with heX | heR
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, heX⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, heR⟩)
  · intro L hL _
    exact RefinesEverySubset.biUnion I R X Y H hall (fun i hi => (h i hi).subset) hdisj L hL

end ExistenceOfSteinerSystems
