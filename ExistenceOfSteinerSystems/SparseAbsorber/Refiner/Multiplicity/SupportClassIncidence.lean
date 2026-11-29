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
# Incidence bounds for unions of support classes

## Main statements

* `packet_participation_biUnion_class_le`: label participation stays bounded over a union of
  support classes.
* `labeled_family_vertex_incidence_le`: vertex incidence is bounded by participation times degree.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

lemma filter_biUnion_class_subset (I : Finset κ) (S : κ → Finset ι) (p : ι → κ)
    (hS : ∀ e ∈ I, ∀ i ∈ S e, p i = e) (e : κ) :
    ((I.biUnion S).filter (p · = e)) ⊆ S e := by
  intro i hi
  obtain ⟨hiS, hpi⟩ := mem_filter.mp hi
  obtain ⟨f, hf, hif⟩ := mem_biUnion.mp hiS
  have hfe : f = e := (hS f hf i hif).symm.trans hpi
  exact hfe ▸ hif

omit [DecidableEq κ] in
lemma packet_participation_biUnion_class_le (I : Finset κ)
    (H : κ → Finset (Finset ι)) (p : ι → κ) (B : ℕ)
    (hH : ∀ e ∈ I, ∀ Q ∈ H e, ∀ i ∈ Q, p i = e)
    (hB : ∀ e i, ((H e).filter (i ∈ ·)).card ≤ B) (i : ι) :
    ((I.biUnion H).filter (i ∈ ·)).card ≤ B := by
  have hsub : ((I.biUnion H).filter (i ∈ ·)) ⊆ (H (p i)).filter (i ∈ ·) := by
    intro Q hQ
    obtain ⟨hQH, hiQ⟩ := mem_filter.mp hQ
    obtain ⟨e, he, hQe⟩ := mem_biUnion.mp hQH
    have hpe := hH e he Q hQe i hiQ
    exact mem_filter.mpr ⟨hpe ▸ hQe, hiQ⟩
  exact (card_le_card hsub).trans (hB (p i) i)

lemma labeled_family_vertex_incidence_le (p : ι → Finset α)
    (H : Finset (Finset ι)) (E : Finset ι) (B : ℕ)
    (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hpart : ∀ i ∈ E, (H.filter (i ∈ ·)).card ≤ B) (v : α) :
    (H.filter (fun Q => v ∈ Q.biUnion p)).card ≤ B * labeledPairDegree p E v := by
  have hcover : H.filter (fun Q => v ∈ Q.biUnion p) ⊆
      (E.filter (fun i => v ∈ p i)).biUnion (fun i => H.filter (i ∈ ·)) := by
    intro Q hQ
    obtain ⟨hQH, hQv⟩ := mem_filter.mp hQ
    obtain ⟨i, hiQ, hvi⟩ := mem_biUnion.mp hQv
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hsub Q hQH hiQ, hvi⟩,
      mem_filter.mpr ⟨hQH, hiQ⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ i ∈ E.filter (fun i => v ∈ p i), (H.filter (i ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ E.filter (fun i => v ∈ p i), B :=
      sum_le_sum (fun i hi => hpart i (mem_filter.mp hi).1)
    _ = _ := by simp [labeledPairDegree, Nat.mul_comm]

end ExistenceOfSteinerSystems
