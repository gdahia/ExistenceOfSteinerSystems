/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Iterating finite refinement stages

A chain of stages is assembled without increasing its constant label
participation. Vertex participation, in contrast, adds across stages; the
numerical iteration estimates control that sum.

## Main definitions

* `refinementVertexDegree`: the number of refinement pieces whose support contains a vertex.

## Main statements

* `iterate_labeled_refiners`: finitely many stages assemble with their common participation
  bound.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

lemma IsLabeledPairRefinerWithRemainder.identity (k : ℕ) (p : ι → Finset α) (X : Finset ι) :
    IsLabeledPairRefinerWithRemainder k p ∅ X X ∅ := by
  refine ⟨by simp, by simp, ?_, by simp, by simp, ?_⟩
  · simp [IsLabeledPairDivisible, labeledPairDegree]
  · intro L hL _
    exact ⟨∅, by simp, by simp, by simp, by simpa using hL⟩

lemma HasRefinementParticipation.identity (C : ℕ) (X : Finset ι) :
    HasRefinementParticipation C ∅ X X ∅ := by
  constructor <;> simp [Pseudorandom.degree]

lemma HasRefinementParticipation.mono {C D : ℕ} {R X Y : Finset ι}
    {H : Finset (Finset ι)} (h : HasRefinementParticipation C R X Y H) (hCD : C ≤ D) :
    HasRefinementParticipation D R X Y H := by
  exact ⟨fun Q hQ => (h.piece_card Q hQ).trans hCD, h.old_card, h.old_remainder,
    fun i hi => (h.old_degree i hi).trans hCD,
    fun i hi => (h.remainder_degree i hi).trans hCD,
    fun i hi => (h.degree i hi).trans (Nat.mul_le_mul_left 2 hCD)⟩

/-- Assemble finitely many stages, retaining their common participation bound. -/
theorem iterate_labeled_refiners (k C : ℕ) (p : ι → Finset α)
    (X R : ℕ → Finset ι) (H : ℕ → Finset (Finset ι)) (t : ℕ)
    (hstep : ∀ i < t, IsLabeledPairRefinerWithRemainder k p (R i) (X i) (X (i + 1)) (H i))
    (hpart : ∀ i < t, HasRefinementParticipation C (R i) (X i) (X (i + 1)) (H i))
    (hnew : ∀ i < t, Disjoint (R i) (X 0 ∪ (range i).biUnion R)) :
    IsLabeledPairRefinerWithRemainder k p ((range t).biUnion R) (X 0) (X t)
      ((range t).biUnion H) ∧
    HasRefinementParticipation C ((range t).biUnion R) (X 0) (X t)
      ((range t).biUnion H) := by
  induction t with
  | zero =>
    simpa using And.intro (IsLabeledPairRefinerWithRemainder.identity k p (X 0))
      (HasRefinementParticipation.identity C (X 0))
  | succ t ih =>
    obtain ⟨hprev, hprevpart⟩ := ih (fun i hi => hstep i (by omega))
      (fun i hi => hpart i (by omega)) (fun i hi => hnew i (by omega))
    have hfull := hprev.trans (hstep t (by omega)) (hnew t (by omega))
    have hfullpart := HasRefinementParticipation.trans hprev (hstep t (by omega))
      hprevpart (hpart t (by omega)) (hnew t (by omega))
    simpa only [range_add_one, biUnion_insert, union_comm] using And.intro hfull hfullpart

/-- Number of refinement pieces whose support contains a vertex. -/
@[expose] def refinementVertexDegree (p : ι → Finset α) (H : Finset (Finset ι)) (v : α) : ℕ :=
  (H.filter (fun Q => v ∈ Q.biUnion p)).card

omit [DecidableEq κ] in
lemma refinementVertexDegree_biUnion_le (p : ι → Finset α) (I : Finset κ)
    (H : κ → Finset (Finset ι)) (v : α) :
    refinementVertexDegree p (I.biUnion H) v ≤ ∑ i ∈ I, refinementVertexDegree p (H i) v := by
  unfold refinementVertexDegree
  have heq : (I.biUnion H).filter (fun Q => v ∈ Q.biUnion p) =
      I.biUnion (fun i => (H i).filter (fun Q => v ∈ Q.biUnion p)) := by
    ext Q
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [heq]
  exact card_biUnion_le

omit [DecidableEq ι] in
private lemma sum_refinementVertexDegree [Fintype α] (p : ι → Finset α)
    (H : Finset (Finset ι)) :
    ∑ v : α, refinementVertexDegree p H v = ∑ Q ∈ H, (Q.biUnion p).card := by
  unfold refinementVertexDegree
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro Q _
  simp only [← card_filter]
  congr 1
  ext v
  simp

omit [DecidableEq ι] in
/-- Nonempty pieces turn a vertex participation bound into a family-size bound. -/
private lemma card_le_sum_refinementVertexDegree [Fintype α] (p : ι → Finset α)
    (H : Finset (Finset ι)) (hne : ∀ Q ∈ H, (Q.biUnion p).Nonempty) :
    H.card ≤ ∑ v : α, refinementVertexDegree p H v := by
  rw [sum_refinementVertexDegree]
  calc
    H.card = ∑ _Q ∈ H, 1 := by simp
    _ ≤ ∑ Q ∈ H, (Q.biUnion p).card := sum_le_sum (fun Q hQ => (hne Q hQ).card_pos)

omit [DecidableEq ι] in
private lemma card_le_card_mul_refinementDegree [Fintype α] (p : ι → Finset α)
    (H : Finset (Finset ι)) (hne : ∀ Q ∈ H, (Q.biUnion p).Nonempty)
    (d : ℕ) (hd : ∀ v, refinementVertexDegree p H v ≤ d) :
    H.card ≤ Fintype.card α * d := by
  calc
    H.card ≤ ∑ v : α, refinementVertexDegree p H v := card_le_sum_refinementVertexDegree p H hne
    _ ≤ ∑ _v : α, d := sum_le_sum (fun v _ => hd v)
    _ = Fintype.card α * d := by simp

end ExistenceOfSteinerSystems
