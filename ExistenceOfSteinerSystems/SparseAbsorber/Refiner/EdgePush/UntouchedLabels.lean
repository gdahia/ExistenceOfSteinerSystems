/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ComponentUnion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adding untouched labels to a refinement

## Main statements

* `IsLabeledPairRefinerWithRemainder.add_untouched`: labels outside a refiner pass to its
  remainder.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma RefinesEverySubset.add_untouched {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : RefinesEverySubset R X Y H) (U : Finset ι) :
    RefinesEverySubset R (X ∪ U) (Y ∪ U) H := by
  intro L hL
  obtain ⟨J, hJH, hJdisj, hJsub, hJrem⟩ := h (L ∩ X) inter_subset_right
  refine ⟨J, hJH, hJdisj, hJsub.trans (union_subset_union inter_subset_left (Subset.refl _)), ?_⟩
  intro i hi
  obtain ⟨hiLR, hiJ⟩ := mem_sdiff.mp hi
  by_cases hiU : i ∈ U
  · exact mem_union_right _ hiU
  · apply mem_union_left
    apply hJrem
    refine mem_sdiff.mpr ⟨?_, hiJ⟩
    rcases mem_union.mp hiLR with hiL | hiR
    · exact mem_union_left _ (mem_inter.mpr ⟨hiL, (mem_union.mp (hL hiL)).resolve_right hiU⟩)
    · exact mem_union_right _ hiR

lemma IsLabeledPairRefinerWithRemainder.add_untouched
    {k : ℕ} {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledPairRefinerWithRemainder k p R X Y H)
    (hall : RefinesEverySubset R X Y H) (U : Finset ι) (hU : Disjoint U (X ∪ R)) :
    IsLabeledPairRefinerWithRemainder k p R (X ∪ U) (Y ∪ U) H := by
  refine ⟨?_, ?_, h.reserve_divisible, h.divisible, ?_, ?_⟩
  · exact disjoint_union_right.mpr ⟨h.disjoint,
      (hU.mono_right subset_union_right).symm⟩
  · intro i hi
    rcases mem_union.mp hi with hiY | hiU
    · rcases mem_union.mp (h.remainder_subset hiY) with hiX | hiR
      · exact mem_union_left _ (mem_union_left _ hiX)
      · exact mem_union_right _ hiR
    · exact mem_union_left _ (mem_union_right _ hiU)
  · intro Q hQ i hiQ
    rcases mem_union.mp (h.subset Q hQ hiQ) with hiX | hiR
    · exact mem_union_left _ (mem_union_left _ hiX)
    · exact mem_union_right _ hiR
  · intro L hL _
    exact hall.add_untouched U L hL

end ExistenceOfSteinerSystems
