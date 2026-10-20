/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerMultigraph

/-!
# Composition of refiners with remainder

A partial refiner confines its unpartitioned edges to a specified remainder.
The leftover is divisible, so a second refiner can act on it. This module
formalizes composition without making any assumptions about multiplicities.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma labeledSubsetDegree_union (p : ι → Finset α) {E F : Finset ι}
    (hEF : Disjoint E F) (v : Finset α) :
    labeledSubsetDegree p (E ∪ F) v = labeledSubsetDegree p E v + labeledSubsetDegree p F v := by
  unfold labeledSubsetDegree
  rw [filter_union, card_union_of_disjoint (hEF.mono (filter_subset _ _) (filter_subset _ _))]

lemma IsLabeledDivisible.union {r k : ℕ} {p : ι → Finset α} {E F : Finset ι}
    (hE : IsLabeledDivisible r k p E) (hF : IsLabeledDivisible r k p F)
    (hEF : Disjoint E F) : IsLabeledDivisible r k p (E ∪ F) := by
  intro s hs
  rw [labeledSubsetDegree_union p hEF]
  exact dvd_add (hE s hs) (hF s hs)

lemma IsLabeledDivisible.sdiff {r k : ℕ} {p : ι → Finset α} {E F : Finset ι}
    (hE : IsLabeledDivisible r k p E) (hF : IsLabeledDivisible r k p F)
    (hFE : F ⊆ E) : IsLabeledDivisible r k p (E \ F) := by
  intro s hs
  unfold labeledSubsetDegree
  have hf : (E \ F).filter (s ⊆ p ·) =
      E.filter (s ⊆ p ·) \ F.filter (s ⊆ p ·) := by
    ext i
    simp
    tauto
  rw [hf, card_sdiff_of_subset (filter_subset_filter _ hFE)]
  exact Nat.dvd_sub (hE s hs) (hF s hs)

lemma IsLabeledDivisible.biUnion {r k : ℕ} {p : ι → Finset α}
    (J : Finset (Finset ι)) (hJ : ∀ Q ∈ J, IsLabeledDivisible r k p Q)
    (hdisj : (J : Set (Finset ι)).PairwiseDisjoint id) :
    IsLabeledDivisible r k p (J.biUnion id) := by
  induction J using Finset.induction_on with
  | empty => simp [IsLabeledDivisible, labeledSubsetDegree]
  | @insert Q J hQ ih =>
    rw [biUnion_insert]
    apply (hJ Q (mem_insert_self _ _)).union
      (ih (fun P hP => hJ P (mem_insert_of_mem hP))
        (fun P hP T hT hPT => hdisj (mem_insert_of_mem hP) (mem_insert_of_mem hT) hPT))
    apply disjoint_left.mpr
    intro e heQ heJ
    obtain ⟨P, hP, heP⟩ := mem_biUnion.mp heJ
    exact disjoint_left.mp (hdisj (mem_insert_self _ _) (mem_insert_of_mem hP)
      (fun hQP => hQ (hQP ▸ hP))) heQ heP

/-- A refiner that need only partition the edges outside a remainder `Y`. -/
structure IsLabeledRefinerWithRemainder (r k : ℕ) (p : ι → Finset α)
    (R X Y : Finset ι) (H : Finset (Finset ι)) : Prop where
  disjoint : Disjoint R X
  remainder_subset : Y ⊆ X ∪ R
  reserve_divisible : IsLabeledDivisible r k p R
  divisible : ∀ Q ∈ H, IsLabeledDivisible r k p Q
  subset : ∀ Q ∈ H, Q ⊆ X ∪ R
  refine : ∀ L ⊆ X, IsLabeledDivisible r k p L →
    ∃ J ⊆ H, (J : Set (Finset ι)).PairwiseDisjoint id ∧
      J.biUnion id ⊆ L ∪ R ∧ (L ∪ R) \ J.biUnion id ⊆ Y

/-- The uncovered part is still divisible. -/
lemma IsLabeledRefinerWithRemainder.leftover_divisible
    {r k : ℕ} {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledRefinerWithRemainder r k p R X Y H)
    {L : Finset ι} (hLX : L ⊆ X) (hL : IsLabeledDivisible r k p L)
    {J : Finset (Finset ι)} (hJH : J ⊆ H)
    (hJdisj : (J : Set (Finset ι)).PairwiseDisjoint id)
    (hJsub : J.biUnion id ⊆ L ∪ R) :
    IsLabeledDivisible r k p ((L ∪ R) \ J.biUnion id) := by
  exact (hL.union h.reserve_divisible (h.disjoint.symm.mono_left hLX)).sdiff
    (IsLabeledDivisible.biUnion J (fun Q hQ => h.divisible Q (hJH hQ)) hJdisj) hJsub

/-- Compose two stages, applying the second one to the first leftover. -/
theorem IsLabeledRefinerWithRemainder.trans
    {r k : ℕ} {p : ι → Finset α} {X R₁ Y₁ R₂ Y₂ : Finset ι}
    {H₁ H₂ : Finset (Finset ι)}
    (h₁ : IsLabeledRefinerWithRemainder r k p R₁ X Y₁ H₁)
    (h₂ : IsLabeledRefinerWithRemainder r k p R₂ Y₁ Y₂ H₂)
    (hnew : Disjoint R₂ (X ∪ R₁)) :
    IsLabeledRefinerWithRemainder r k p (R₁ ∪ R₂) X Y₂ (H₁ ∪ H₂) := by
  have hR : Disjoint R₁ R₂ := (hnew.mono_right subset_union_right).symm
  have hsub₂ : Y₁ ∪ R₂ ⊆ X ∪ (R₁ ∪ R₂) := by
    intro e he
    rcases mem_union.mp he with heY | heR
    · rcases mem_union.mp (h₁.remainder_subset heY) with heX | heR
      · exact mem_union_left _ heX
      · exact mem_union_right _ (mem_union_left _ heR)
    · exact mem_union_right _ (mem_union_right _ heR)
  refine ⟨?_, h₂.remainder_subset.trans hsub₂, h₁.reserve_divisible.union h₂.reserve_divisible hR,
    ?_, ?_, ?_⟩
  · exact disjoint_union_left.mpr ⟨h₁.disjoint, hnew.mono_right subset_union_left⟩
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact h₁.divisible Q hQ
    · exact h₂.divisible Q hQ
  · intro Q hQ e he
    rcases mem_union.mp hQ with hQ | hQ
    · have := h₁.subset Q hQ he
      simp only [mem_union] at *
      tauto
    · exact hsub₂ (h₂.subset Q hQ he)
  · intro L hLX hL
    obtain ⟨J₁, hJ₁, hd₁, hsub₁, hrem₁⟩ := h₁.refine L hLX hL
    let L₁ := (L ∪ R₁) \ J₁.biUnion id
    have hL₁ : IsLabeledDivisible r k p L₁ :=
      h₁.leftover_divisible hLX hL hJ₁ hd₁ hsub₁
    obtain ⟨J₂, hJ₂, hd₂, hsub₂', hrem₂⟩ := h₂.refine L₁ hrem₁ hL₁
    have hcross : Disjoint (J₁.biUnion id) (J₂.biUnion id) := by
      apply disjoint_left.mpr
      intro e he₁ he₂
      rcases mem_union.mp (hsub₂' he₂) with heL | heR
      · exact (mem_sdiff.mp heL).2 he₁
      · have heXR : e ∈ X ∪ R₁ := by
          rcases mem_union.mp (hsub₁ he₁) with heL | heR
          · exact mem_union_left _ (hLX heL)
          · exact mem_union_right _ heR
        exact disjoint_left.mp hnew heR heXR
    refine ⟨J₁ ∪ J₂, union_subset_union hJ₁ hJ₂, ?_, ?_, ?_⟩
    · intro Q hQ T hT hQT
      rcases mem_union.mp hQ with hQ | hQ <;> rcases mem_union.mp hT with hT | hT
      · exact hd₁ hQ hT hQT
      · exact hcross.mono (subset_biUnion_of_mem id hQ) (subset_biUnion_of_mem id hT)
      · exact hcross.symm.mono (subset_biUnion_of_mem id hQ) (subset_biUnion_of_mem id hT)
      · exact hd₂ hQ hT hQT
    · rw [union_biUnion]
      intro e he
      rcases mem_union.mp he with he₁ | he₂
      · have := hsub₁ he₁
        simp only [mem_union] at *
        tauto
      · rcases mem_union.mp (hsub₂' he₂) with heL | heR
        · have := (mem_sdiff.mp heL).1
          simp only [mem_union] at *
          tauto
        · exact mem_union_right _ (mem_union_right _ heR)
    · intro e he
      apply hrem₂
      obtain ⟨heLR, henot⟩ := mem_sdiff.mp he
      rw [union_biUnion, mem_union, not_or] at henot
      apply mem_sdiff.mpr
      refine ⟨?_, henot.2⟩
      rcases mem_union.mp heLR with heL | heR
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ heL, henot.1⟩)
      · rcases mem_union.mp heR with heR₁ | heR₂
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ heR₁, henot.1⟩)
        · exact mem_union_right _ heR₂

/-- An empty remainder yields a full refiner. -/
lemma IsLabeledRefinerWithRemainder.toRefiner
    {r k : ℕ} {p : ι → Finset α} {R X : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledRefinerWithRemainder r k p R X ∅ H) :
    IsLabeledRefiner r k p R X H := by
  refine ⟨h.disjoint, h.divisible, h.subset, ?_⟩
  intro L hLX hL
  obtain ⟨J, hJ, hd, hsub, hrem⟩ := h.refine L hLX hL
  refine ⟨J, hJ, hd, ?_⟩
  rw [union_comm]
  apply subset_antisymm hsub
  intro e he
  by_contra heJ
  exact notMem_empty e (hrem (mem_sdiff.mpr ⟨he, heJ⟩))

end ExistenceOfDesigns.Uniform
