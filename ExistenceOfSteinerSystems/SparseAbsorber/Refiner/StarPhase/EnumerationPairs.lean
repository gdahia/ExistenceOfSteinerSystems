/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Construction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Enumerating edges with one endpoint outside a pool

## Main definitions

* `starEnumerationEmbedding`: an enumeration of the labels in a finite set.
* `starFiberEnumeration`: the enumerations of disjoint finite fibers joined into one embedding.

## Main statements

* `starFiberEnumeration_fiber`: each fiber of the joined enumeration is the prescribed set.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

lemma pair_other_endpoint_in_pool {e U : Finset α} {c : α}
    (he : e.card = 2) (hc : c ∈ e) (hcU : c ∉ U)
    (hmeet : ∃ v ∈ e, v ∈ U) : ∃ v : U, e = {c, (v : α)} := by
  obtain ⟨v, hv, hvU⟩ := hmeet
  have hcv : c ≠ v := fun h => hcU (h ▸ hvU)
  have hsub : ({c, v} : Finset α) ⊆ e := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact hv
  refine ⟨⟨v, hvU⟩, (eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [he, card_pair hcv]

omit [DecidableEq α] in
lemma pair_outside_pool_unique {e U : Finset α} {c d : α}
    (he : e.card = 2) (hc : c ∈ e) (hcU : c ∉ U)
    (hd : d ∈ e) (hdU : d ∉ U) (hmeet : ∃ v ∈ e, v ∈ U) : c = d := by
  classical
  obtain ⟨v, rfl⟩ := pair_other_endpoint_in_pool he hc hcU hmeet
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with hdc | hdv
  · exact hdc.symm
  · exact False.elim (hdU (hdv ▸ v.property))

/-- Enumerate the labels in a finite set. -/
@[expose]
noncomputable def starEnumerationEmbedding (E : Finset ι) : Fin E.card ↪ ι :=
  E.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ E))

omit [DecidableEq ι] in
lemma starEnumerationEmbedding_mem (E : Finset ι) (j : Fin E.card) :
    starEnumerationEmbedding E j ∈ E := (E.equivFin.symm j).property

omit [DecidableEq ι] in
lemma starEnumerationEmbedding_surj (E : Finset ι) {i : ι} (hi : i ∈ E) :
    ∃ j, starEnumerationEmbedding E j = i := by
  exact ⟨E.equivFin ⟨i, hi⟩, by simp [starEnumerationEmbedding]⟩

private lemma starEnumerationEmbedding_image (E : Finset ι) :
    univ.image (starEnumerationEmbedding E) = E := by
  ext i
  constructor
  · rintro hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact starEnumerationEmbedding_mem E j
  · intro hi
    obtain ⟨j, rfl⟩ := starEnumerationEmbedding_surj E hi
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩

/-- Join enumerations of disjoint finite fibers into one embedding. -/
@[expose]
noncomputable def starFiberEnumeration {s : ℕ} (F : Fin s → Finset ι)
    (hF : Pairwise (fun i j => Disjoint (F i) (F j))) :
    StarPhaseInput (fun i => (F i).card) ↪ ι where
  toFun x := starEnumerationEmbedding (F x.1) x.2
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    change starEnumerationEmbedding (F i) j = starEnumerationEmbedding (F i') j' at h
    have hii : i = i' := by
      by_contra hne
      exact disjoint_left.mp (hF hne) (starEnumerationEmbedding_mem (F i) j)
        (h.symm ▸ starEnumerationEmbedding_mem (F i') j')
    subst i'
    have hjj : j = j' := (starEnumerationEmbedding (F i)).injective h
    subst j'
    rfl

lemma starFiberEnumeration_fiber {s : ℕ} (F : Fin s → Finset ι)
    (hF : Pairwise (fun i j => Disjoint (F i) (F j))) (i : Fin s) :
    starPhaseInputFiber (starFiberEnumeration F hF) i = F i := by
  change univ.image (starEnumerationEmbedding (F i)) = F i
  exact starEnumerationEmbedding_image (F i)

end ExistenceOfSteinerSystems
