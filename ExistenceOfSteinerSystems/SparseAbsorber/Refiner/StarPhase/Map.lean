/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Basic
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.VertexMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Placing local stars in a common vertex pool

Vertex maps preserve labels. They may identify different leaves, provided
that every matching window is mapped injectively.

## Main definitions

* `starVertexMap`: a leaf placement extended by one center outside its image.

## Main statements

* `localStarReserve_support_locality`: every reserve edge lies in the lifted support of one
  template block.
* `localStarRemainder_mapped_support`: the mapped remainder avoids the center.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq ι]

lemma IsLabeledStarRefiner.map_vertices {k : ℕ} {p : ι → Finset α}
    {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledStarRefiner k p R X Y H) (f : α → β)
    (hf : ∀ i ∈ X ∪ R, Set.InjOn f (p i)) :
    IsLabeledStarRefiner k (fun i => (p i).image f) R X Y H := by
  refine ⟨h.disjoint, h.remainder_subset, ?_, ?_, h.subset, h.refine⟩
  · exact h.reserve_divisible.map_vertices f (fun i hi => hf i (mem_union_right _ hi))
  · intro Q hQ
    exact (h.divisible Q hQ).map_vertices f (fun i hi => hf i (h.subset Q hQ hi))

/-- Extend a leaf placement by one center outside its image. -/
@[expose] def starVertexMap (c : α) (f : β → α) : Option β → α
  | none => c
  | some v => f v

omit [DecidableEq α] in
private lemma starVertexMap_injOn (c : α) (f : β → α) (S : Finset β)
    (hf : Set.InjOn f S) (hc : ∀ v ∈ S, f v ≠ c) :
    Set.InjOn (starVertexMap c f) (↑(insert none (S.map ⟨some, Option.some_injective β⟩)) : Set
      (Option β)) := by
  intro x hx y hy hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      have hyS : y ∈ S := by simpa using hy
      exact False.elim (hc y hyS hxy.symm)
  | some x =>
    have hxS : x ∈ S := by simpa using hx
    cases y with
    | none => exact False.elim (hc x hxS hxy)
    | some y =>
      have hyS : y ∈ S := by simpa using hy
      exact congrArg some (hf hxS hyS hxy)

private lemma localStarSupport_subset_piece_vertices {M : ℕ} {T : Finset β}
    {i : LocalStarLabel β M} {j : Fin (M + 1)} (hi : i ∈ localStarPiece M T j) :
    localStarSupport M i ⊆ insert none (T.map ⟨some, Option.some_injective β⟩) := by
  intro v hv
  cases v with
  | none => exact mem_insert_self _ _
  | some v =>
    apply mem_insert_of_mem
    exact mem_map.mpr ⟨v, (leaf_mem_localStarPiece_vertices M T j v).mp
      (mem_biUnion.mpr ⟨i, hi, hv⟩), rfl⟩

/-- Every reserve edge lies in the lifted support of one template block. -/
lemma localStarReserve_support_locality {M : ℕ} {H J : Finset (Finset β)}
    (hJ : J ⊆ H) {i : LocalStarLabel β M} (hi : i ∈ localStarReserve M H J) :
    ∃ T ∈ H, localStarSupport M i ⊆
      insert none (T.map ⟨some, Option.some_injective β⟩) := by
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨⟨e, j⟩, hej, rfl⟩ := mem_map.mp hi
    obtain ⟨T, hT, heT⟩ := mem_biUnion.mp (mem_product.mp hej).1
    refine ⟨T, hT, ?_⟩
    intro v hv
    have hv' : v ∈ e.map ⟨some, Option.some_injective β⟩ := hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv'
    exact mem_insert_of_mem (mem_map.mpr ⟨w, (mem_powersetCard.mp heT).1 hw, rfl⟩)
  · obtain ⟨T, hT, hiT⟩ := mem_biUnion.mp hi
    exact ⟨T, hJ hT, localStarSupport_subset_piece_vertices hiT⟩

omit [DecidableEq α] in
lemma localStarReserve_injOn {M : ℕ} {H J : Finset (Finset β)}
    (hJ : J ⊆ H) (c : α) (f : β → α)
    (hf : ∀ T ∈ H, Set.InjOn f T) (hc : ∀ v, f v ≠ c)
    {i : LocalStarLabel β M} (hi : i ∈ localStarReserve M H J) :
    Set.InjOn (starVertexMap c f) (localStarSupport M i) := by
  obtain ⟨T, hT, hsub⟩ := localStarReserve_support_locality hJ hi
  exact (starVertexMap_injOn c f T (hf T hT) (fun v _ => hc v)).mono hsub

omit [DecidableEq α] in
lemma localStarInput_injOn (M : ℕ) (c : α) (f : β → α)
    (hc : ∀ v, f v ≠ c) (v : β) :
    Set.InjOn (starVertexMap c f) (localStarSupport M (Sum.inl v)) := by
  apply (starVertexMap_injOn c f {v} (by
    intro a ha b hb _
    simp only [mem_singleton.mp ha, mem_singleton.mp hb]) (by
    intro w _
    exact hc w)).mono
  intro x hx
  simpa [localStarSupport] using hx

/-- The mapped remainder has no center; all of its vertices are mapped leaves. -/
lemma localStarRemainder_mapped_support {M : ℕ} {H J : Finset (Finset β)}
    (c : α) (f : β → α) {i : LocalStarLabel β M}
    (hi : i ∈ localStarRemainder M H J) {v : α}
    (hv : v ∈ (localStarSupport M i).image (starVertexMap c f)) :
    ∃ w, f w = v := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  cases w with
  | none => exact False.elim ((localStarRemainder_no_center M H J i hi) hw)
  | some w => exact ⟨w, rfl⟩

end ExistenceOfSteinerSystems
