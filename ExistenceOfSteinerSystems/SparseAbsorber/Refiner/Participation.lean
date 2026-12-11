/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Participation bounds through successive refinement stages

Original edges appearing in refinement pieces cannot remain in the remainder.
Consequently an input edge contributes to only one later stage. Keeping a
separate bound on remainder edges prevents a logarithmic loss in the number
of pieces containing each edge label.

## Main definitions

* `HasRefinementParticipation`: participation data that stay bounded under any number of stages.

## Main statements

* `HasRefinementParticipation.trans`: composition preserves a constant participation bound.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {ι : Type*} [DecidableEq ι]

lemma degree_family_eq_zero {H : Finset (Finset ι)} {i : ι}
    (h : ∀ Q ∈ H, i ∉ Q) : Pseudorandom.degree H i = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro Q hQ
  obtain ⟨hQH, hiQ⟩ := mem_filter.mp hQ
  exact h Q hQH hiQ

/-- Participation data that remain bounded under arbitrarily many refinement
stages. New reserve labels can contribute once as new edges and once later. -/
structure HasRefinementParticipation (C : ℕ) (R X Y : Finset ι)
    (H : Finset (Finset ι)) : Prop where
  piece_card : ∀ ⦃Q⦄, Q ∈ H → Q.card ≤ C
  old_card : ∀ ⦃Q⦄, Q ∈ H → (Q ∩ X).card ≤ 1
  old_remainder : ∀ ⦃Q⦄, Q ∈ H → Disjoint Q (X ∩ Y)
  old_degree : ∀ ⦃i⦄, i ∈ X → Pseudorandom.degree H i ≤ C
  remainder_degree : ∀ ⦃i⦄, i ∈ Y → Pseudorandom.degree H i ≤ C
  degree : ∀ ⦃i⦄, i ∈ X ∪ R → Pseudorandom.degree H i ≤ 2 * C

private lemma degree_zero_of_old_remainder {C : ℕ} {R X Y : Finset ι}
    {H : Finset (Finset ι)} (h : HasRefinementParticipation C R X Y H)
    {i : ι} (hiX : i ∈ X) (hiY : i ∈ Y) : Pseudorandom.degree H i = 0 :=
  degree_family_eq_zero (fun _ hQ hiQ =>
    disjoint_left.mp (h.old_remainder hQ) hiQ (mem_inter.mpr ⟨hiX, hiY⟩))

private lemma degree_zero_of_not_input_reserve {R X : Finset ι} {H : Finset (Finset ι)}
    (hsub : ∀ Q ∈ H, Q ⊆ X ∪ R) {i : ι} (hi : i ∉ X ∪ R) :
    Pseudorandom.degree H i = 0 :=
  degree_family_eq_zero (fun Q hQ hiQ => hi (hsub Q hQ hiQ))

/-- Composition preserves a constant participation bound, rather than adding
a new constant at every stage. -/
theorem HasRefinementParticipation.trans {α : Type*} [DecidableEq α]
    {k C : ℕ} {p : ι → Finset α} {X R₁ Y₁ R₂ Y₂ : Finset ι}
    {H₁ H₂ : Finset (Finset ι)}
    (h₁ : IsLabeledPairRefinerWithRemainder k p R₁ X Y₁ H₁)
    (h₂ : IsLabeledPairRefinerWithRemainder k p R₂ Y₁ Y₂ H₂)
    (hp₁ : HasRefinementParticipation C R₁ X Y₁ H₁)
    (hp₂ : HasRefinementParticipation C R₂ Y₁ Y₂ H₂)
    (hnew : Disjoint R₂ (X ∪ R₁)) :
    HasRefinementParticipation C (R₁ ∪ R₂) X Y₂ (H₁ ∪ H₂) := by
  have hzero₁ {i : ι} (hi : i ∈ R₂) : Pseudorandom.degree H₁ i = 0 :=
    degree_zero_of_not_input_reserve h₁.subset (fun hiXR => disjoint_left.mp hnew hi hiXR)
  have hzero₂ {i : ι} (hi : i ∈ X ∪ R₁) (hin : i ∉ Y₁) :
      Pseudorandom.degree H₂ i = 0 := by
    apply degree_zero_of_not_input_reserve h₂.subset
    intro hiYR
    rcases mem_union.mp hiYR with hiY | hiR
    · exact hin hiY
    · exact disjoint_left.mp hnew hiR hi
  have hXY : X ∩ Y₂ ⊆ Y₁ ∩ Y₂ := by
    intro i hi
    obtain ⟨hiX, hiY₂⟩ := mem_inter.mp hi
    rcases mem_union.mp (h₂.remainder_subset hiY₂) with hiY₁ | hiR₂
    · exact mem_inter.mpr ⟨hiY₁, hiY₂⟩
    · exact False.elim (disjoint_left.mp hnew hiR₂ (mem_union_left _ hiX))
  constructor
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact hp₁.piece_card hQ
    · exact hp₂.piece_card hQ
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact hp₁.old_card hQ
    · apply (card_le_card (show Q ∩ X ⊆ Q ∩ Y₁ from ?_)).trans (hp₂.old_card hQ)
      intro i hi
      obtain ⟨hiQ, hiX⟩ := mem_inter.mp hi
      rcases mem_union.mp (h₂.subset hQ hiQ) with hiY₁ | hiR₂
      · exact mem_inter.mpr ⟨hiQ, hiY₁⟩
      · exact False.elim (disjoint_left.mp hnew hiR₂ (mem_union_left _ hiX))
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · apply (hp₁.old_remainder hQ).mono_right
      intro i hi
      exact mem_inter.mpr ⟨(mem_inter.mp hi).1, (mem_inter.mp (hXY hi)).1⟩
    · exact (hp₂.old_remainder hQ).mono_right hXY
  · intro i hiX
    have hd := degree_union_le H₁ H₂ i
    by_cases hiY₁ : i ∈ Y₁
    · rw [degree_zero_of_old_remainder hp₁ hiX hiY₁, zero_add] at hd
      exact hd.trans (hp₂.old_degree hiY₁)
    · rw [hzero₂ (mem_union_left _ hiX) hiY₁, add_zero] at hd
      exact hd.trans (hp₁.old_degree hiX)
  · intro i hiY₂
    have hd := degree_union_le H₁ H₂ i
    rcases mem_union.mp (h₂.remainder_subset hiY₂) with hiY₁ | hiR₂
    · rw [degree_zero_of_old_remainder hp₂ hiY₁ hiY₂, add_zero] at hd
      exact hd.trans (hp₁.remainder_degree hiY₁)
    · rw [hzero₁ hiR₂, zero_add] at hd
      exact hd.trans (hp₂.remainder_degree hiY₂)
  · intro i hi
    have hd := degree_union_le H₁ H₂ i
    by_cases hiY₁ : i ∈ Y₁
    · have hda := hp₁.remainder_degree hiY₁
      have hdb := hp₂.old_degree hiY₁
      omega
    · rcases mem_union.mp hi with hiX | hiR
      · rw [hzero₂ (mem_union_left _ hiX) hiY₁, add_zero] at hd
        exact hd.trans (hp₁.degree (mem_union_left _ hiX))
      · rcases mem_union.mp hiR with hiR₁ | hiR₂
        · rw [hzero₂ (mem_union_right _ hiR₁) hiY₁, add_zero] at hd
          exact hd.trans (hp₁.degree (mem_union_right _ hiR₁))
        · rw [hzero₁ hiR₂, zero_add] at hd
          exact hd.trans (hp₂.degree (mem_union_right _ hiR₂))

end ExistenceOfSteinerSystems
