/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Basic
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Template
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Stages
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Degrees
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.VertexMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Vertex loads under the placement of local stars

## Main definitions

* `starPhaseVertexWeight`: the center weighs its number of input labels; each leaf slot weighs one.

## Main statements

* `localStarFamily_vertex_weight`: the pieces at a vertex are bounded by its weight.
* `star_center_divisibility`: a divisible input has a divisible number of labels at each center.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β ι κ : Type} [DecidableEq α] [DecidableEq β]
  [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma biUnion_map_preserving_support (p : ι → Finset α) (p' : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) (Q : Finset ι) :
    (Q.map f).biUnion p' = Q.biUnion p := by
  ext v
  simp only [mem_biUnion, mem_map]
  constructor
  · rintro ⟨i, ⟨j, hj, rfl⟩, hv⟩
    exact ⟨j, hj, (hf j) ▸ hv⟩
  · rintro ⟨i, hi, hv⟩
    exact ⟨f i, ⟨i, hi, rfl⟩, (hf i).symm ▸ hv⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma refinementVertexDegree_map_labels (p : ι → Finset α) (p' : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, p' (f i) = p i) (H : Finset (Finset ι)) (v : α) :
    refinementVertexDegree p' (H.map (mapEmbedding f).toEmbedding) v =
      refinementVertexDegree p H v := by
  unfold refinementVertexDegree
  rw [filter_map, card_map]
  congr 1
  ext Q
  simp only [mem_filter, Function.comp_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    biUnion_map_preserving_support p p' f hf Q]

omit [DecidableEq ι] in
private lemma refinementVertexDegree_map_vertices_le [Fintype α]
    (p : ι → Finset α) (H : Finset (Finset ι)) (f : α → β) (v : β) :
    refinementVertexDegree (fun i => (p i).image f) H v ≤
      ∑ a ∈ (univ : Finset α).filter (f · = v), refinementVertexDegree p H a := by
  classical
  unfold refinementVertexDegree
  have heq : H.filter (fun Q => v ∈ Q.biUnion (fun i => (p i).image f)) =
      ((univ : Finset α).filter (f · = v)).biUnion
        (fun a => H.filter (fun Q => a ∈ Q.biUnion p)) := by
    ext Q
    simp only [mem_filter, mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hQ, i, hi, a, ha, hav⟩
      exact ⟨a, hav, hQ, i, hi, ha⟩
    · rintro ⟨a, hav, hQ, i, hi, ha⟩
      exact ⟨hQ, i, hi, a, ha, hav⟩
  rw [heq]
  exact card_biUnion_le

omit [DecidableEq ι] in
lemma labeledPairDegree_map_vertices_le_weight [Fintype α]
    (p : ι → Finset α) (E : Finset ι) (f : α → β)
    (hf : ∀ i ∈ E, Set.InjOn f (p i)) (C : ℕ) (w : α → ℕ)
    (hw : ∀ a, labeledPairDegree p E a ≤ C * w a) (v : β) :
    labeledPairDegree (fun i => (p i).image f) E v ≤
      C * ∑ a ∈ (univ : Finset α).filter (f · = v), w a := by
  rw [labeledPairDegree_map_vertices p E f hf v, mul_sum]
  apply (sum_le_sum (fun a _ => hw a)).trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  · intro a _ _
    exact Nat.zero_le _

omit [DecidableEq ι] in
lemma refinementVertexDegree_map_vertices_le_weight [Fintype α]
    (p : ι → Finset α) (H : Finset (Finset ι)) (f : α → β)
    (C : ℕ) (w : α → ℕ) (hw : ∀ a, refinementVertexDegree p H a ≤ C * w a)
    (v : β) :
    refinementVertexDegree (fun i => (p i).image f) H v ≤
      C * ∑ a ∈ (univ : Finset α).filter (f · = v), w a := by
  classical
  apply (refinementVertexDegree_map_vertices_le p H f v).trans
  rw [mul_sum]
  exact sum_le_sum (fun a _ => hw a)

/-- A center receives a weight equal to its number of input labels; each
leaf slot has weight one. -/
@[expose] def starPhaseVertexWeight (m : ℕ) {β : Type} : Option β → ℕ
  | none => m
  | some _ => 1

lemma localStarReserve_vertex_weight {m q M D : ℕ}
    {H J : Finset (Finset (MatchingTemplateVertex m q))}
    (hH : Pseudorandom.IsUniform H q) (hJ : J ⊆ H)
    (hD : ∀ v, Pseudorandom.degree H v ≤ D) (hcard : H.card ≤ m * D)
    (v : Option (MatchingTemplateVertex m q)) :
    labeledPairDegree (localStarSupport M) (localStarReserve M H J) v ≤
      (D * ((M + 1) * q)) * starPhaseVertexWeight m v := by
  cases v with
  | none =>
    apply (localStarReserve_center_degree_le hH hJ).trans
    simpa [starPhaseVertexWeight, mul_assoc, mul_left_comm, mul_comm] using
      Nat.mul_le_mul_right ((M + 1) * q) hcard
  | some v =>
    apply (localStarReserve_leaf_degree_le hH hJ v).trans
    simpa [starPhaseVertexWeight] using Nat.mul_le_mul_right ((M + 1) * q) (hD v)

lemma localStarFamily_vertex_weight {m q M D : ℕ}
    {H : Finset (Finset (MatchingTemplateVertex m q))}
    (hD : ∀ v, Pseudorandom.degree H v ≤ D) (hcard : H.card ≤ m * D)
    (v : Option (MatchingTemplateVertex m q)) :
    refinementVertexDegree (localStarSupport M) (localStarFamily M H) v ≤
      D * starPhaseVertexWeight m v := by
  cases v with
  | none =>
    exact (localStarFamily_center_participation_le M H).trans (by
      simpa [starPhaseVertexWeight, mul_comm] using hcard)
  | some v =>
    change ((localStarFamily M H).filter
      (fun Q => some v ∈ Q.biUnion (localStarSupport M))).card ≤ _
    rw [localStarFamily_leaf_participation]
    simpa [starPhaseVertexWeight] using hD v

lemma star_center_divisibility {k : ℕ} (p : ι → Finset α)
    {X S L : Finset ι} (c : α) (hc : X.filter (c ∈ p ·) = S)
    (hL : L ⊆ X) (hdiv : IsLabeledPairDivisible k p L) :
    k - 1 ∣ (L ∩ S).card := by
  have heq : L ∩ S = L.filter (c ∈ p ·) := by
    rw [← hc]
    ext i
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hL h.1, h.2⟩⟩
  rw [heq]
  exact hdiv.2 c

end ExistenceOfSteinerSystems
