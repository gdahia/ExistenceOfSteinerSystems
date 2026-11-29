/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Basic
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Assembling star refiners

Each component needs only divisibility of the number of selected star labels.
The ambient graph supplies that condition through its center degree.

## Main statements

* `assemble_star_refiners`: private star refiners assemble, keeping untouched input edges in the
  remainder.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
private lemma IsLabeledPairDivisible.indexed_biUnion {k : ℕ} {p : ι → Finset α}
    (I : Finset κ) (E : κ → Finset ι)
    (hE : ∀ i ∈ I, IsLabeledPairDivisible k p (E i))
    (hd : (I : Set κ).PairwiseDisjoint E) :
    IsLabeledPairDivisible k p (I.biUnion E) := by
  have h := IsLabeledPairDivisible.biUnion (k := k) (p := p) (I.image E) ?_ ?_
  · simpa only [image_biUnion, Function.comp_def, id_eq] using h
  · intro Q hQ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
    exact hE i hi
  · intro Q hQ T hT hQT
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
    exact hd hi hj (fun hij => hQT (hij ▸ rfl))

omit [DecidableEq κ] in
/-- Assemble private star refiners, retaining untouched input edges in the
remainder. The divisibility hypothesis is stated only for original inputs. -/
theorem assemble_star_refiners {k : ℕ} (p : ι → Finset α)
    (I : Finset κ) (X B : Finset ι) (S R Y : κ → Finset ι)
    (H : κ → Finset (Finset ι))
    (hstar : ∀ i ∈ I, IsLabeledStarRefiner k p (R i) (S i) (Y i) (H i))
    (hSX : ∀ i ∈ I, S i ⊆ X) (hBX : B ⊆ X)
    (hcover : X ⊆ B ∪ I.biUnion S)
    (hnew : Disjoint (I.biUnion R) X)
    (hprivate : (I : Set κ).PairwiseDisjoint (fun i => S i ∪ R i))
    (hdiv : ∀ L ⊆ X, IsLabeledPairDivisible k p L →
      ∀ i ∈ I, k - 1 ∣ (L ∩ S i).card) :
    IsLabeledPairRefinerWithRemainder k p (I.biUnion R) X
      (B ∪ I.biUnion Y) (I.biUnion H) := by
  classical
  refine ⟨hnew, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with heB | heY
    · exact mem_union_left _ (hBX heB)
    · obtain ⟨i, hi, heY⟩ := mem_biUnion.mp heY
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, (hstar i hi).remainder_subset heY⟩)
  · apply IsLabeledPairDivisible.indexed_biUnion I R
    · exact fun i hi => (hstar i hi).reserve_divisible
    · intro i hi j hj hij
      exact (hprivate hi hj hij).mono subset_union_right subset_union_right
  · intro Q hQ
    obtain ⟨i, hi, hQ⟩ := mem_biUnion.mp hQ
    exact (hstar i hi).divisible Q hQ
  · intro Q hQ e he
    obtain ⟨i, hi, hQ⟩ := mem_biUnion.mp hQ
    rcases mem_union.mp ((hstar i hi).subset Q hQ he) with heS | heR
    · exact mem_union_left _ (hSX i hi heS)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, heR⟩)
  · intro L hLX hL
    have hex : ∀ i : I, ∃ J ⊆ H i,
        (J : Set (Finset ι)).PairwiseDisjoint id ∧
        J.biUnion id ⊆ (L ∩ S i) ∪ R i ∧
        ((L ∩ S i) ∪ R i) \ J.biUnion id ⊆ Y i := by
      intro i
      exact (hstar i i.property).refine (L ∩ S i) inter_subset_right
        (hdiv L hLX hL i i.property)
    choose J hJH hJdis hJsub hJrem using hex
    let Jall := (univ : Finset I).biUnion J
    have hmem {Q : Finset ι} (hQ : Q ∈ Jall) :
        ∃ i : I, Q ∈ J i := by
      obtain ⟨i, _, hQi⟩ := mem_biUnion.mp hQ
      exact ⟨i, hQi⟩
    have hsub {i : I} {Q : Finset ι} (hQ : Q ∈ J i) : Q ⊆ S i ∪ R i := by
      intro e he
      rcases mem_union.mp (hJsub i (mem_biUnion.mpr ⟨Q, hQ, he⟩)) with heL | heR
      · exact mem_union_left _ (mem_inter.mp heL).2
      · exact mem_union_right _ heR
    refine ⟨Jall, ?_, ?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨i, hQi⟩ := hmem hQ
      exact mem_biUnion.mpr ⟨i, i.property, hJH i hQi⟩
    · intro Q hQ T hT hQT
      obtain ⟨i, hQi⟩ := hmem hQ
      obtain ⟨j, hTj⟩ := hmem hT
      by_cases hij : i = j
      · subst j
        exact hJdis i hQi hTj hQT
      · exact (hprivate i.property j.property (fun h => hij (Subtype.ext h))).mono
          (hsub hQi) (hsub hTj)
    · intro e he
      obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
      obtain ⟨i, hQi⟩ := hmem hQ
      rcases mem_union.mp (hJsub i (mem_biUnion.mpr ⟨Q, hQi, heQ⟩)) with heL | heR
      · exact mem_union_left _ (mem_inter.mp heL).1
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, i.property, heR⟩)
    · intro e he
      obtain ⟨heLR, henot⟩ := mem_sdiff.mp he
      have hnot (i : I) : e ∉ (J i).biUnion id := by
        intro hei
        obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp hei
        exact henot (mem_biUnion.mpr ⟨Q, mem_biUnion.mpr ⟨i, mem_univ _, hQ⟩, heQ⟩)
      rcases mem_union.mp heLR with heL | heR
      · rcases mem_union.mp (hcover (hLX heL)) with heB | heS
        · exact mem_union_left _ heB
        · obtain ⟨i, hi, hei⟩ := mem_biUnion.mp heS
          exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi,
            hJrem ⟨i, hi⟩ (mem_sdiff.mpr
              ⟨mem_union_left _ (mem_inter.mpr ⟨heL, hei⟩), hnot ⟨i, hi⟩⟩)⟩)
      · obtain ⟨i, hi, hei⟩ := mem_biUnion.mp heR
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi,
          hJrem ⟨i, hi⟩ (mem_sdiff.mpr ⟨mem_union_right _ hei, hnot ⟨i, hi⟩⟩)⟩)

end ExistenceOfSteinerSystems
