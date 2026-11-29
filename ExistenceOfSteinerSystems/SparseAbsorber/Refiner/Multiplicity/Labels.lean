/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Template
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multigraph
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Private reserve labels for global multiplicity reduction

## Main definitions

* `MultiplicityLabel`: original labels and indexed copies of those labels.
* `multiplicityReserve`: all indexed copies of the input labels.
* `multiplicityFiber`: the input labels having a given support.
* `multiplicityFiberEmbedding`: an enumeration of the labels having a given support.

## Main statements

* `multiplicityTemplate_support`: every label of a placed template has the support of its fiber.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Original labels and indexed copies of those labels. -/
abbrev MultiplicityLabel (ι : Type*) (q : ℕ) := ι ⊕ (ι × Fin q)

/-- Assign each original label and its copies the same support. -/
@[expose]
def multiplicitySupport (p : ι → Finset α) (q : ℕ) : MultiplicityLabel ι q → Finset α
  | Sum.inl i => p i
  | Sum.inr ij => p ij.1

/-- The original labels embedded in the multiplicity label space. -/
@[expose] def multiplicityInput (X : Finset ι) (q : ℕ) : Finset (MultiplicityLabel ι q) :=
  X.map Function.Embedding.inl

/-- All indexed copies of the input labels. -/
def multiplicityReserve (X : Finset ι) (q : ℕ) : Finset (MultiplicityLabel ι q) :=
  (X.product univ).map Function.Embedding.inr

omit [DecidableEq ι] in
@[simp] private lemma mem_multiplicityInput_inl (X : Finset ι) (q : ℕ) (i : ι) :
    Sum.inl i ∈ multiplicityInput X q ↔ i ∈ X := by simp [multiplicityInput]

omit [DecidableEq ι] in
@[simp] private lemma mem_multiplicityInput_inr (X : Finset ι) (q : ℕ) (i : ι × Fin q) :
    Sum.inr i ∉ multiplicityInput X q := by simp [multiplicityInput]

omit [DecidableEq ι] in
@[simp] lemma mem_multiplicityReserve_inl (X : Finset ι) (q : ℕ) (i : ι) :
    Sum.inl i ∉ multiplicityReserve X q := by simp [multiplicityReserve]

omit [DecidableEq ι] in
@[simp] lemma mem_multiplicityReserve_inr (X : Finset ι) (q : ℕ) (i : ι × Fin q) :
    Sum.inr i ∈ multiplicityReserve X q ↔ i.1 ∈ X := by simp [multiplicityReserve]

omit [DecidableEq ι] in
@[simp] private lemma card_multiplicityReserve (X : Finset ι) (q : ℕ) :
    (multiplicityReserve X q).card = q * X.card := by
  simp [multiplicityReserve, Nat.mul_comm]

omit [DecidableEq ι] in
lemma multiplicityInput_disjoint_reserve (X : Finset ι) (q : ℕ) :
    Disjoint (multiplicityInput X q) (multiplicityReserve X q) := disjoint_map_inl_map_inr _ _

omit [DecidableEq ι] in
private lemma degree_multiplicityInput (p : ι → Finset α) (X : Finset ι) (q : ℕ) (v : α) :
    labeledPairDegree (multiplicitySupport p q) (multiplicityInput X q) v =
      labeledPairDegree p X v := by
  exact labeledPairDegree_map_preserving_support p (multiplicitySupport p q)
    Function.Embedding.inl (fun _ => rfl) X v

omit [DecidableEq ι] in
lemma degree_multiplicityReserve (p : ι → Finset α) (X : Finset ι) (q : ℕ) (v : α) :
    labeledPairDegree (multiplicitySupport p q) (multiplicityReserve X q) v =
      q * labeledPairDegree p X v := by
  unfold labeledPairDegree multiplicityReserve
  rw [filter_map, card_map]
  simp only [Function.comp_apply, Function.Embedding.inr_apply]
  have hf : (X.product (univ : Finset (Fin q))).filter
      (fun j => v ∈ multiplicitySupport p q (Sum.inr j)) =
        (X.filter (fun i => v ∈ p i)).product univ := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjX, hjv⟩ := mem_filter.mp hj
      apply mem_product.mpr
      exact ⟨mem_filter.mpr ⟨(mem_product.mp hjX).1, hjv⟩, mem_univ _⟩
    · intro hj
      obtain ⟨hjX, _⟩ := mem_product.mp hj
      obtain ⟨hiX, hiv⟩ := mem_filter.mp hjX
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hiX, mem_univ _⟩, hiv⟩
  rw [hf, product_eq_sprod, card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_comm _ _

lemma degree_multiplicityTotal (p : ι → Finset α) (X : Finset ι) (q : ℕ) (v : α) :
    labeledPairDegree (multiplicitySupport p q)
      (multiplicityInput X q ∪ multiplicityReserve X q) v =
        (q + 1) * labeledPairDegree p X v := by
  rw [labeledPairDegree_union _ (multiplicityInput_disjoint_reserve X q),
    degree_multiplicityInput, degree_multiplicityReserve]
  ring

/-- The input labels having the specified support. -/
@[expose] def multiplicityFiber (p : ι → Finset α) (X : Finset ι) (e : Finset α) : Finset ι :=
  X.filter (p · = e)

private lemma multiplicityFiber_union (p : ι → Finset α) (X : Finset ι) :
    (X.image p).biUnion (multiplicityFiber p X) = X := by
  ext i
  simp only [mem_biUnion, multiplicityFiber, mem_filter]
  constructor
  · rintro ⟨e, he, hi, hpi⟩
    exact hi
  · intro hi
    exact ⟨p i, mem_image.mpr ⟨i, hi, rfl⟩, hi, rfl⟩

lemma multiplicityInput_biUnion (p : ι → Finset α) (X : Finset ι) (q : ℕ) :
    (X.image p).biUnion (fun e => multiplicityInput (multiplicityFiber p X e) q) =
      multiplicityInput X q := by
  ext i
  cases i <;> simp only [mem_biUnion, mem_multiplicityInput_inl, mem_multiplicityInput_inr,
    and_false, exists_false]
  case inl i =>
    change (∃ e ∈ X.image p, i ∈ multiplicityFiber p X e) ↔ i ∈ X
    rw [← mem_biUnion, multiplicityFiber_union]

lemma multiplicityReserve_biUnion (p : ι → Finset α) (X : Finset ι) (q : ℕ) :
    (X.image p).biUnion (fun e => multiplicityReserve (multiplicityFiber p X e) q) =
      multiplicityReserve X q := by
  ext i
  cases i <;> simp only [mem_biUnion, mem_multiplicityReserve_inl, mem_multiplicityReserve_inr,
    and_false, exists_false]
  case inr i =>
    change (∃ e ∈ X.image p, i.1 ∈ multiplicityFiber p X e) ↔ i.1 ∈ X
    rw [← mem_biUnion, multiplicityFiber_union]

lemma multiplicityComponent_support (p : ι → Finset α) (X : Finset ι) (q : ℕ)
    (e : Finset α) {i : MultiplicityLabel ι q}
    (hi : i ∈ multiplicityInput (multiplicityFiber p X e) q ∪
      multiplicityReserve (multiplicityFiber p X e) q) : multiplicitySupport p q i = e := by
  cases i with
  | inl i =>
    have h : i ∈ multiplicityFiber p X e := by simpa using hi
    exact (mem_filter.mp h).2
  | inr i =>
    have h : i.1 ∈ multiplicityFiber p X e := by simpa using hi
    exact (mem_filter.mp h).2

lemma multiplicityComponents_disjoint (p : ι → Finset α) (X : Finset ι) (q : ℕ) :
    Pairwise (fun e f => Disjoint
      (multiplicityInput (multiplicityFiber p X e) q ∪ multiplicityReserve (multiplicityFiber p
        X e) q)
      (multiplicityInput (multiplicityFiber p X f) q ∪ multiplicityReserve (multiplicityFiber p
        X f) q)) := by
  intro e f hef
  apply disjoint_left.mpr
  intro i hie hif
  exact hef ((multiplicityComponent_support p X q e hie).symm.trans
    (multiplicityComponent_support p X q f hif))

/-- Embed a matching template by replacing each slot with its original label. -/
@[expose] def matchingTemplateLabelEmbedding {m : ℕ} (q : ℕ) (f : Fin m ↪ ι) :
    MatchingTemplateVertex m q ↪ MultiplicityLabel ι q :=
  Function.Embedding.sumMap f (Function.Embedding.prodMap f (Function.Embedding.refl _))

omit [DecidableEq ι] in
lemma matchingTemplateLabelEmbedding_input {m : ℕ} (q : ℕ) (f : Fin m ↪ ι) :
    (matchingInput m q).map (matchingTemplateLabelEmbedding q f) =
      multiplicityInput (univ.map f) q := by
  rw [matchingInput, multiplicityInput, map_map, map_map]
  rfl

omit [DecidableEq ι] in
lemma matchingTemplateLabelEmbedding_reserve {m : ℕ} (q : ℕ) (f : Fin m ↪ ι) :
    (matchingReserve m q).map (matchingTemplateLabelEmbedding q f) =
      multiplicityReserve (univ.map f) q := by
  ext i
  cases i with
  | inl i => simp [matchingReserve, matchingTemplateLabelEmbedding, multiplicityReserve, mem_map]
  | inr i =>
    obtain ⟨i, t⟩ := i
    simp [matchingReserve, matchingTemplateLabelEmbedding, multiplicityReserve, mem_map,
      Prod.exists]

/-- Enumerate the labels having the specified support. -/
noncomputable def multiplicityFiberEmbedding (p : ι → Finset α) (X : Finset ι) (e : Finset α) :
    Fin (multiplicityFiber p X e).card ↪ ι :=
  ((multiplicityFiber p X e).equivFin).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ multiplicityFiber p X e))

omit [DecidableEq ι] in
private lemma multiplicityFiberEmbedding_mem (p : ι → Finset α) (X : Finset ι) (e : Finset α)
    (i : Fin (multiplicityFiber p X e).card) :
    multiplicityFiberEmbedding p X e i ∈ multiplicityFiber p X e :=
  (((multiplicityFiber p X e).equivFin).symm i).property

omit [DecidableEq ι] in
lemma multiplicityFiberEmbedding_range (p : ι → Finset α) (X : Finset ι) (e : Finset α) :
    univ.map (multiplicityFiberEmbedding p X e) = multiplicityFiber p X e := by
  ext i
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact multiplicityFiberEmbedding_mem p X e j
  · intro hi
    refine ⟨(multiplicityFiber p X e).equivFin ⟨i, hi⟩, ?_⟩
    simp [multiplicityFiberEmbedding]

omit [DecidableEq ι] in
lemma multiplicityTemplate_support (p : ι → Finset α) (X : Finset ι) (e : Finset α)
    (q : ℕ) (j : MatchingTemplateVertex (multiplicityFiber p X e).card q) :
    multiplicitySupport p q (matchingTemplateLabelEmbedding q (multiplicityFiberEmbedding p X
      e) j) = e := by
  cases j with
  | inl j => exact (mem_filter.mp (multiplicityFiberEmbedding_mem p X e j)).2
  | inr j => exact (mem_filter.mp (multiplicityFiberEmbedding_mem p X e j.1)).2

end ExistenceOfSteinerSystems
