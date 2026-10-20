/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledAlgebra

/-! # Assembling private labeled absorbers into an omni-absorber -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
lemma IsLabeledCliqueDecomposition.biUnion {r k : ℕ} (p : ι → Finset α)
    (I : Finset κ) (E : κ → Finset ι) (H : κ → Finset (Finset ι))
    (hH : ∀ i ∈ I, IsLabeledCliqueDecomposition r k p (E i) (H i))
    (hdisj : (I : Set κ).PairwiseDisjoint E) :
    IsLabeledCliqueDecomposition r k p (I.biUnion E) (I.biUnion H) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | @insert i I hi ih =>
    rw [biUnion_insert, biUnion_insert]
    apply (hH i (mem_insert_self _ _)).union
      (ih (fun j hj => hH j (mem_insert_of_mem hj))
        (fun j hj l hl hjl => hdisj (mem_insert_of_mem hj) (mem_insert_of_mem hl) hjl))
    apply disjoint_left.mpr
    intro e hei heI
    obtain ⟨j, hj, hej⟩ := mem_biUnion.mp heI
    exact disjoint_left.mp (hdisj (mem_insert_self _ _)
      (mem_insert_of_mem hj) (by intro h; subst j; exact hi hj)) hei hej

lemma IsLabeledCliqueDecomposition.subset {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledCliqueDecomposition r k p E H) {Q : Finset ι} (hQ : Q ∈ H) : Q ⊆ E := by
  rw [← h.cover]
  exact subset_biUnion_of_mem id hQ

/-- Both switches of every private absorber are retained in one fixed family. -/
theorem IsLabeledRefiner.toOmni {r k : ℕ} {p : ι → Finset α}
    {R X : Finset ι} {H : Finset (Finset ι)} (h : IsLabeledRefiner r k p R X H)
    (A : Finset ι → Finset ι) (off on : Finset ι → Finset (Finset ι))
    (hbase : ∀ Q ∈ H, Disjoint (A Q) (X ∪ R))
    (hprivate : (H : Set (Finset ι)).PairwiseDisjoint A)
    (hoff : ∀ Q ∈ H, IsLabeledCliqueDecomposition r k p (A Q) (off Q))
    (hon : ∀ Q ∈ H, IsLabeledCliqueDecomposition r k p (A Q ∪ Q) (on Q)) :
    IsLabeledOmniAbsorber r k p (R ∪ H.biUnion A) X
      (H.biUnion (fun Q => off Q ∪ on Q)) := by
  classical
  have hcliques : ∀ B ∈ H.biUnion (fun Q => off Q ∪ on Q),
      ∃ t, IsLabeledClique r k p B t := by
    intro B hB
    obtain ⟨Q, hQ, hB⟩ := mem_biUnion.mp hB
    exact (mem_union.mp hB).elim ((hoff Q hQ).cliques B) ((hon Q hQ).cliques B)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcliques⟩
  · apply disjoint_union_left.mpr
    refine ⟨h.disjoint, ?_⟩
    apply disjoint_left.mpr
    intro e he heX
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (hbase Q hQ) heQ (mem_union_left _ heX)
  · intro B hB
    obtain ⟨t, ht⟩ := hcliques B hB
    exact ht.divisible
  · intro B hB e he
    obtain ⟨Q, hQ, hB⟩ := mem_biUnion.mp hB
    have hsub : B ⊆ A Q ∪ Q := by
      rcases mem_union.mp hB with hB | hB
      · exact ((hoff Q hQ).subset hB).trans subset_union_left
      · exact (hon Q hQ).subset hB
    rcases mem_union.mp (hsub he) with heA | heQ
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨Q, hQ, heA⟩))
    · rcases mem_union.mp (h.subset Q hQ heQ) with heX | heR
      · exact mem_union_left _ heX
      · exact mem_union_right _ (mem_union_left _ heR)
  · intro L hLX hL
    obtain ⟨J, hJH, hJdisj, hJcover⟩ := h.refine L hLX hL
    let E := fun Q => A Q ∪ if Q ∈ J then Q else ∅
    let blocks := fun Q => if Q ∈ J then on Q else off Q
    have hblocks : ∀ Q ∈ H, IsLabeledCliqueDecomposition r k p (E Q) (blocks Q) := by
      intro Q hQ
      by_cases hQJ : Q ∈ J
      · simpa [E, blocks, hQJ] using hon Q hQ
      · simpa [E, blocks, hQJ] using hoff Q hQ
    have hEDisj : (H : Set (Finset ι)).PairwiseDisjoint E := by
      intro Q hQ T hT hQT
      apply disjoint_left.mpr
      intro e heQ heT
      have hs (Q : Finset ι) (he : e ∈ E Q) :
          e ∈ A Q ∨ Q ∈ J ∧ e ∈ Q := by
        by_cases hQJ : Q ∈ J <;> simpa [E, hQJ] using he
      rcases hs Q heQ with heQA | ⟨hQJ, heQQ⟩ <;>
        rcases hs T heT with heTA | ⟨hTJ, heTT⟩
      · exact disjoint_left.mp (hprivate hQ hT hQT) heQA heTA
      · exact disjoint_left.mp (hbase Q hQ) heQA (h.subset T hT heTT)
      · exact disjoint_left.mp (hbase T hT) heTA (h.subset Q hQ heQQ)
      · exact disjoint_left.mp (hJdisj hQJ hTJ hQT) heQQ heTT
    have hcover : H.biUnion E = (R ∪ H.biUnion A) ∪ L := by
      have hsub : H.biUnion E = H.biUnion A ∪ J.biUnion id := by
        ext e
        have hm (Q : Finset ι) : e ∈ E Q ↔ e ∈ A Q ∨ Q ∈ J ∧ e ∈ Q := by
          by_cases hQJ : Q ∈ J <;> simp [E, hQJ]
        simp only [mem_biUnion, mem_union, hm]
        constructor
        · rintro ⟨Q, hQ, heQ | ⟨hQJ, heQ⟩⟩
          · exact Or.inl ⟨Q, hQ, heQ⟩
          · exact Or.inr ⟨Q, hQJ, heQ⟩
        · rintro (⟨Q, hQ, heQ⟩ | ⟨Q, hQ, heQ⟩)
          · exact ⟨Q, hQ, Or.inl heQ⟩
          · exact ⟨Q, hJH hQ, Or.inr ⟨hQ, heQ⟩⟩
      rw [hsub, hJcover]
      ac_rfl
    have hdec := IsLabeledCliqueDecomposition.biUnion p H E blocks hblocks hEDisj
    refine ⟨H.biUnion blocks, ?_, hdec.disjoint, hdec.cover.trans hcover⟩
    apply biUnion_mono
    intro Q hQ
    dsimp [blocks]
    split_ifs
    · exact subset_union_right
    · exact subset_union_left

end ExistenceOfDesigns.Uniform
