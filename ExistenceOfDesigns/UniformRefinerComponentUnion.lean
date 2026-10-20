/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.RefinerComponentUnion
public import ExistenceOfDesigns.UniformRefinerRemainder

/-!
# Disjoint unions of multiplicity refiners

The refinement of a parallel class applies to every input subset. Hence
independent parallel classes can be combined without requiring each selected
class to be divisible separately.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
lemma IsLabeledDivisible.biUnion_indexed {r k : ℕ} {p : ι → Finset α}
    (I : Finset κ) (R : κ → Finset ι)
    (hR : ∀ i ∈ I, IsLabeledDivisible r k p (R i))
    (hdisj : (I : Set κ).PairwiseDisjoint R) :
    IsLabeledDivisible r k p (I.biUnion R) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [IsLabeledDivisible, labeledSubsetDegree]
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
theorem IsLabeledRefinerWithRemainder.biUnion
    {r k : ℕ} {p : ι → Finset α} (I : Finset κ)
    (R X Y : κ → Finset ι) (H : κ → Finset (Finset ι))
    (h : ∀ i ∈ I, IsLabeledRefinerWithRemainder r k p (R i) (X i) (Y i) (H i))
    (hall : ∀ i ∈ I, RefinesEverySubset (R i) (X i) (Y i) (H i))
    (hdisj : (I : Set κ).PairwiseDisjoint (fun i => X i ∪ R i)) :
    IsLabeledRefinerWithRemainder r k p (I.biUnion R) (I.biUnion X) (I.biUnion Y)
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
  · exact IsLabeledDivisible.biUnion_indexed I R (fun i hi => (h i hi).reserve_divisible)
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

end ExistenceOfDesigns.Uniform
