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
# Vertex maps of labeled graphs

A vertex map may identify vertices in different edges. If it remains injective
on each edge, degrees add over its fibers and divisibility is preserved.

## Main statements

* `labeledPairDegree_map_vertices`: degrees add over the fibers of an edgewise injective map.
* `IsLabeledPairDivisible.map_vertices`: such a map preserves divisibility.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

omit [DecidableEq α] in
private lemma card_filter_fiber_of_injOn (S : Finset α) (f : α → β)
    (hf : Set.InjOn f S) (v : β) :
    (S.filter (f · = v)).card = if v ∈ S.image f then 1 else 0 := by
  by_cases hv : v ∈ S.image f
  · rw [ite_eq_left hv]
    obtain ⟨a, ha, hav⟩ := mem_image.mp hv
    apply card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext b
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hb, hbv⟩
      exact hf hb ha (hbv.trans hav.symm)
    · rintro rfl
      exact ⟨ha, hav⟩
  · rw [ite_eq_right hv]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, hav⟩ := mem_filter.mp ha
    exact hv (mem_image.mpr ⟨a, ha, hav⟩)

omit [DecidableEq ι] in
/-- Degrees of labeled graphs add over the fibers of an edgewise injective
vertex map. -/
theorem labeledPairDegree_map_vertices (p : ι → Finset α) (E : Finset ι)
    (f : α → β) (hf : ∀ i ∈ E, Set.InjOn f (p i)) (v : β) :
    labeledPairDegree (fun i => (p i).image f) E v =
      ∑ a ∈ (E.biUnion p).filter (f · = v), labeledPairDegree p E a := by
  let V := (E.biUnion p).filter (f · = v)
  have hfilter (i : ι) (hi : i ∈ E) : (p i).filter (f · = v) = V.filter (· ∈ p i) := by
    ext a
    have hsub : a ∈ p i → a ∈ E.biUnion p := fun ha => subset_biUnion_of_mem p hi ha
    simp only [V, mem_filter]
    tauto
  calc
    _ = ∑ i ∈ E, if v ∈ (p i).image f then 1 else 0 := card_filter _ _
    _ = ∑ i ∈ E, ((p i).filter (f · = v)).card := by
      apply sum_congr rfl
      intro i hi
      exact (card_filter_fiber_of_injOn (p i) f (hf i hi) v).symm
    _ = ∑ i ∈ E, ∑ a ∈ V, if a ∈ p i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [hfilter i hi, card_filter]
    _ = ∑ a ∈ V, ∑ i ∈ E, if a ∈ p i then 1 else 0 := sum_comm
    _ = _ := by simp only [labeledPairDegree, card_filter, V]

omit [DecidableEq ι] in
/-- Vertex identification preserves pair divisibility whenever no edge is
collapsed. Edge labels themselves are retained. -/
theorem IsLabeledPairDivisible.map_vertices {k : ℕ} {p : ι → Finset α}
    {E : Finset ι} (h : IsLabeledPairDivisible k p E) (f : α → β)
    (hf : ∀ i ∈ E, Set.InjOn f (p i)) :
    IsLabeledPairDivisible k (fun i => (p i).image f) E := by
  refine ⟨h.1, fun v => ?_⟩
  rw [labeledPairDegree_map_vertices p E f hf v]
  exact dvd_sum (fun a _ => h.2 a)

end ExistenceOfSteinerSystems
