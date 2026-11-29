/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Quantitative bounds for private edge replacement

Bounded participation of each label becomes bounded participation of each
replacement edge. Vertex participation is then controlled by graph degree.

## Main statements

* `replacement_vertex_incidence_le`: vertex participation after replacement is controlled by the
  degree of the replacement graph.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

private lemma family_vertex_incidence_le (H : Finset (Finset (Finset α)))
    (E : Finset (Finset α)) (C : ℕ) (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hpart : ∀ e ∈ E, (H.filter (e ∈ ·)).card ≤ C) (v : α) :
    (H.filter (fun Q => v ∈ Q.biUnion id)).card ≤ C * Pseudorandom.degree E v := by
  have hcover : H.filter (fun Q => v ∈ Q.biUnion id) ⊆
      (E.filter (v ∈ ·)).biUnion (fun e => H.filter (e ∈ ·)) := by
    intro Q hQ
    obtain ⟨hQH, hQv⟩ := mem_filter.mp hQ
    obtain ⟨e, heQ, hve⟩ := mem_biUnion.mp hQv
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨hsub Q hQH heQ, hve⟩,
      mem_filter.mpr ⟨hQH, heQ⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ e ∈ E.filter (v ∈ ·), (H.filter (e ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ E.filter (v ∈ ·), C := sum_le_sum
      (fun e he => hpart e (mem_filter.mp he).1)
    _ = _ := by simp [Pseudorandom.degree, Nat.mul_comm]

private lemma replacement_edge_participation_le (E : Finset ι) (H : Finset (Finset ι))
    (G : ι → Finset (Finset α)) (C : ℕ)
    (hG : (E : Set ι).PairwiseDisjoint G) (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hpart : ∀ i ∈ E, (H.filter (i ∈ ·)).card ≤ C)
    {e : Finset α} (he : e ∈ E.biUnion G) :
    ((H.image (fun Q => Q.biUnion G)).filter (e ∈ ·)).card ≤ C := by
  obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
  have hcover : (H.image (fun Q => Q.biUnion G)).filter (e ∈ ·) ⊆
      (H.filter (i ∈ ·)).image (fun Q => Q.biUnion G) := by
    intro P hP
    obtain ⟨hPH, heP⟩ := mem_filter.mp hP
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hPH
    obtain ⟨j, hjQ, hej⟩ := mem_biUnion.mp heP
    have hji : j = i := by
      by_contra hne
      exact disjoint_left.mp (hG (hsub Q hQH hjQ) hi hne) hej hei
    exact mem_image.mpr ⟨Q, mem_filter.mpr ⟨hQH, hji ▸ hjQ⟩, rfl⟩
  exact (card_le_card hcover).trans (card_image_le.trans (hpart i hi))

/-- Replacing labels by private graphs keeps vertex participation controlled
by the degree of the replacement graph. -/
theorem replacement_vertex_incidence_le (E : Finset ι) (H : Finset (Finset ι))
    (G : ι → Finset (Finset α)) (C : ℕ)
    (hG : (E : Set ι).PairwiseDisjoint G) (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hpart : ∀ i ∈ E, (H.filter (i ∈ ·)).card ≤ C) (v : α) :
    ((H.image (fun Q => Q.biUnion G)).filter (fun Q => v ∈ Q.biUnion id)).card ≤
      C * Pseudorandom.degree (E.biUnion G) v := by
  apply family_vertex_incidence_le
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    exact biUnion_subset_biUnion_of_subset_left G (hsub Q hQH)
  · intro e he
    exact replacement_edge_participation_le E H G C hG hsub hpart he

omit [DecidableEq ι] in
lemma replacement_piece_support_le (Q : Finset ι) (G : ι → Finset (Finset α))
    (C V : ℕ) (hQ : Q.card ≤ C) (hG : ∀ i ∈ Q, ((G i).biUnion id).card ≤ V) :
    ((Q.biUnion G).biUnion id).card ≤ C * V := by
  rw [biUnion_biUnion]
  calc
    _ ≤ ∑ i ∈ Q, ((G i).biUnion id).card := card_biUnion_le
    _ ≤ ∑ _i ∈ Q, V := sum_le_sum hG
    _ = Q.card * V := by simp
    _ ≤ _ := Nat.mul_le_mul_right V hQ

end ExistenceOfSteinerSystems
