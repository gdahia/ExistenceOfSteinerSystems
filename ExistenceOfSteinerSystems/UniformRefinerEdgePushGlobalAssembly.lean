/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerEdgePushGlobalLabels
public import ExistenceOfSteinerSystems.RefinerEdgePushGlobalAssembly

/-! # Adding untouched labels to a refinement -/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma IsLabeledRefinerWithRemainder.add_untouched
    {r k : ℕ} {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledRefinerWithRemainder r k p R X Y H)
    (hall : RefinesEverySubset R X Y H) (U : Finset ι) (hU : Disjoint U (X ∪ R)) :
    IsLabeledRefinerWithRemainder r k p R (X ∪ U) (Y ∪ U) H := by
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

end SteinerSystems.Uniform
