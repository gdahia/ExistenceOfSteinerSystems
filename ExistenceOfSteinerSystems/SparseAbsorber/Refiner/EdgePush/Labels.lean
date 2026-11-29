/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.EdgePush.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Private labels for simultaneous clique completions

## Main definitions

* `GlobalEdgePushLabel`: original labels together with reserve labels tagged by their owner.
* `globalEdgePushReserve`: the union of the tagged local edge-push reserves.
* `globalEdgePushFamily`: the family of global edge-push cliques indexed by the input labels.

## Main statements

* `edgePushLabels_disjoint`: the reserves of distinct owners are disjoint.
* `untouched_disjoint_processed`: the untouched labels avoid the processed labels and reserves.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Original labels together with reserve labels tagged by their original label. -/
abbrev GlobalEdgePushLabel (α ι : Type*) (M : ℕ) := ι ⊕ (ι × (Fin M × Finset α))

/-- The vertex support of a global edge-push label. -/
@[expose] def globalEdgePushSupport (p : ι → Finset α) (M : ℕ) :
    GlobalEdgePushLabel α ι M → Finset α
  | Sum.inl i => p i
  | Sum.inr x => x.2.2

/-- Embed one edge-push label space into the global label space. -/
@[expose] def edgePushLabelEmbedding (M : ℕ) (i : ι) :
    EdgePushLabel α M ↪ GlobalEdgePushLabel α ι M where
  toFun x := match x with
    | none => Sum.inl i
    | some x => Sum.inr (i, x)
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all

omit [DecidableEq α] [DecidableEq ι] in
@[simp] lemma edgePushLabelEmbedding_none (M : ℕ) (i : ι) :
    edgePushLabelEmbedding (α := α) M i none = Sum.inl i := rfl

omit [DecidableEq α] [DecidableEq ι] in
@[simp] private lemma edgePushLabelEmbedding_some (M : ℕ) (i : ι) (x : Fin M × Finset α) :
    edgePushLabelEmbedding M i (some x) = Sum.inr (i, x) := rfl

omit [DecidableEq α] [DecidableEq ι] in
lemma globalEdgePushSupport_embedding (p : ι → Finset α) (M : ℕ) (i : ι)
    (x : EdgePushLabel α M) :
    globalEdgePushSupport p M (edgePushLabelEmbedding M i x) = edgePushSupport M (p i) x := by
  cases x <;> rfl

/-- The original label owning a global edge-push label. -/
@[expose] def edgePushOwner {M : ℕ} : GlobalEdgePushLabel α ι M → ι
  | Sum.inl i => i
  | Sum.inr x => x.1

omit [DecidableEq α] [DecidableEq ι] in
@[simp] private lemma edgePushOwner_embedding (M : ℕ) (i : ι) (x : EdgePushLabel α M) :
    edgePushOwner (edgePushLabelEmbedding M i x) = i := by cases x <;> rfl

omit [DecidableEq α] [DecidableEq ι] in
lemma edgePushOwner_mem_map {M : ℕ} {i : ι} {E : Finset (EdgePushLabel α M)}
    {x : GlobalEdgePushLabel α ι M} (hx : x ∈ E.map (edgePushLabelEmbedding M i)) :
    edgePushOwner x = i := by
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
  exact edgePushOwner_embedding M i j

omit [DecidableEq α] [DecidableEq ι] in
lemma edgePushLabels_disjoint (M : ℕ) (E : ι → Finset (EdgePushLabel α M)) :
    Pairwise (fun i j => Disjoint ((E i).map (edgePushLabelEmbedding M i))
      ((E j).map (edgePushLabelEmbedding M j))) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  exact hij ((edgePushOwner_mem_map hxi).symm.trans (edgePushOwner_mem_map hxj))

omit [DecidableEq ι] in
private lemma edgePushReserve_map_inl_notMem (M : ℕ) (s e : Finset α) (i j : ι) :
    Sum.inl j ∉ (edgePushReserve M s e).map (edgePushLabelEmbedding M i) := by
  intro hj
  obtain ⟨x, hx, hxeq⟩ := mem_map.mp hj
  cases x with
  | none => exact none_notMem_edgePushReserve M s e hx
  | some x => simp at hxeq

omit [DecidableEq ι] in
private lemma edgePushReserve_map_disjoint_input (M : ℕ) (s e : Finset α) (i : ι) (X : Finset ι) :
    Disjoint ((edgePushReserve M s e).map (edgePushLabelEmbedding M i))
      (X.map Function.Embedding.inl) := by
  apply disjoint_left.mpr
  intro x hx hxX
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hxX
  exact edgePushReserve_map_inl_notMem M s e i j hx

lemma singleton_input_biUnion (I : Finset ι) (M : ℕ) :
    (I.biUnion (fun i => ({Sum.inl i} : Finset (GlobalEdgePushLabel α ι M)))) =
      I.map Function.Embedding.inl := by
  ext x
  simp only [mem_biUnion, mem_singleton, mem_map, Function.Embedding.inl_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- The union of the tagged local edge-push reserves. -/
@[expose] def globalEdgePushReserve (M : ℕ) (p S : ι → Finset α) (I : Finset ι) :
    Finset (GlobalEdgePushLabel α ι M) :=
  I.biUnion (fun i => (edgePushReserve M (S i) (p i)).map (edgePushLabelEmbedding M i))

lemma globalEdgePushReserve_disjoint_input (M : ℕ) (p S : ι → Finset α)
    (I X : Finset ι) : Disjoint (globalEdgePushReserve M p S I)
      (X.map Function.Embedding.inl) := by
  apply disjoint_left.mpr
  intro x hx hxX
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (edgePushReserve_map_disjoint_input M (S i) (p i) i X) hxi hxX

lemma input_union_untouched {M : ℕ} (I X : Finset ι) (hIX : I ⊆ X) :
    (I.map Function.Embedding.inl ∪ (X \ I).map Function.Embedding.inl :
      Finset (GlobalEdgePushLabel α ι M)) = X.map Function.Embedding.inl := by
  rw [← map_union, union_sdiff_of_subset hIX]

lemma untouched_disjoint_processed {M : ℕ} (p S : ι → Finset α) (I X : Finset ι) :
    Disjoint ((X \ I).map Function.Embedding.inl : Finset (GlobalEdgePushLabel α ι M))
      (I.map Function.Embedding.inl ∪ globalEdgePushReserve M p S I) := by
  rw [disjoint_union_right]
  exact ⟨by rw [disjoint_map]; exact sdiff_disjoint,
    (globalEdgePushReserve_disjoint_input M p S I (X \ I)).symm⟩

/-- A local edge-push clique embedded in the global label space. -/
@[expose] def globalEdgePushClique {M : ℕ} (hM : 0 < M) (p S : ι → Finset α) (i : ι) :
    Finset (GlobalEdgePushLabel α ι M) :=
  (edgePushClique hM (S i) (p i)).map (edgePushLabelEmbedding M i)

/-- The family of global edge-push cliques indexed by the input labels. -/
@[expose] def globalEdgePushFamily {M : ℕ} (hM : 0 < M) (p S : ι → Finset α) (I : Finset ι) :
    Finset (Finset (GlobalEdgePushLabel α ι M)) := I.image (globalEdgePushClique hM p S)

lemma globalEdgePushFamily_biUnion {M : ℕ} (hM : 0 < M) (p S : ι → Finset α) (I : Finset ι) :
    I.biUnion (fun i =>
      ({edgePushClique hM (S i) (p i)} : Finset (Finset (EdgePushLabel α M))).map (mapEmbedding
        (edgePushLabelEmbedding M i)).toEmbedding) =
      globalEdgePushFamily hM p S I := by
  simp only [map_singleton, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    globalEdgePushFamily, biUnion_singleton]
  rfl

end ExistenceOfSteinerSystems
