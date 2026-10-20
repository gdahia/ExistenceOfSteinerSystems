/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformAbsorption
public import ExistenceOfSteinerSystems.UniformSparsity

/-!
# Turning refiners into universal absorbers

A refiner partitions every divisible leftover together with a fixed graph into
pieces from a fixed finite family. Private absorbers for those pieces can be
switched independently. This module proves that assembly operation, including
its degree bound; constructing a sparse refiner remains a separate step.
-/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Combine a finite family of decompositions of disjoint edge sets. -/
lemma IsDecomposition.biUnion {r k : ℕ} (I : Finset ι)
    (E B : ι → Finset (Finset α))
    (hB : ∀ i ∈ I, IsDecomposition r k (E i) (B i))
    (hdisj : (I : Set ι).PairwiseDisjoint E) :
    IsDecomposition r k (I.biUnion E) (I.biUnion B) := by
  induction I using Finset.induction_on with
  | empty => simp [IsDecomposition, Pseudorandom.IsUniform, Pseudorandom.IsMatching]
  | @insert i I hi ih =>
    rw [biUnion_insert, biUnion_insert]
    apply (hB i (mem_insert_self _ _)).union
      (ih (fun j hj => hB j (mem_insert_of_mem hj)) (fun j hj l hl hjl => hdisj (mem_insert_of_mem hj) (mem_insert_of_mem hl) hjl))
    apply disjoint_left.mpr
    intro e hei heI
    obtain ⟨j, hj, hej⟩ := mem_biUnion.mp heI
    exact disjoint_left.mp (hdisj (mem_insert_self _ _)
      (mem_insert_of_mem hj) (by intro h; subst j; exact hi hj)) hei hej

/-- The graph `R` refines each divisible subset of `X` into disjoint pieces
chosen from the fixed family `H`. -/
structure IsRefiner (r k : ℕ) (R X : Finset (Finset α))
    (H : Finset (Finset (Finset α))) : Prop where
  disjoint : Disjoint R X
  divisible : ∀ Q ∈ H, IsDivisible r k Q
  subset : ∀ Q ∈ H, Q ⊆ X ∪ R
  refine : ∀ L ⊆ X, IsDivisible r k L →
    ∃ J ⊆ H, (J : Set (Finset (Finset α))).PairwiseDisjoint id ∧
      J.biUnion id = R ∪ L

/-- Every piece gets a private absorber, disjoint from the whole template and
from the other private absorbers. The selected pieces use their on-decomposition;
all other pieces use their off-decomposition. -/
theorem IsRefiner.absorber {r k : ℕ} {R X : Finset (Finset α)}
    {H : Finset (Finset (Finset α))} (h : IsRefiner r k R X H)
    (A : Finset (Finset α) → Finset (Finset α))
    (hbase : ∀ Q ∈ H, Disjoint (A Q) (X ∪ R))
    (hprivate : (H : Set (Finset (Finset α))).PairwiseDisjoint A)
    (hoff : ∀ Q ∈ H, ∃ B, IsDecomposition r k (A Q) B)
    (hon : ∀ Q ∈ H, ∃ B, IsDecomposition r k (A Q ∪ Q) B) :
    IsAbsorber r k (R ∪ H.biUnion A) X := by
  classical
  constructor
  · apply disjoint_left.mpr
    intro e he heX
    rcases mem_union.mp he with heR | heA
    · exact disjoint_left.mp h.disjoint heR heX
    · obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp heA
      exact disjoint_left.mp (hbase Q hQ) heQ (mem_union_left _ heX)
  · intro L hLX hL
    obtain ⟨J, hJH, hJdisj, hJcover⟩ := h.refine L hLX hL
    let E : Finset (Finset α) → Finset (Finset α) :=
      fun Q => A Q ∪ if Q ∈ J then Q else ∅
    have hdec : ∀ Q ∈ H, ∃ B, IsDecomposition r k (E Q) B := by
      intro Q hQ
      by_cases hQJ : Q ∈ J
      · simpa [E, hQJ] using hon Q hQ
      · simpa [E, hQJ] using hoff Q hQ
    choose B hB using hdec
    let blocks : Finset (Finset α) → Finset (Finset α) :=
      fun Q => if hQ : Q ∈ H then B Q hQ else ∅
    have hblocks : ∀ Q ∈ H, IsDecomposition r k (E Q) (blocks Q) := by
      intro Q hQ
      simpa [blocks, hQ] using hB Q hQ
    have hEDisj : (H : Set (Finset (Finset α))).PairwiseDisjoint E := by
      intro Q hQ T hT hQT
      apply disjoint_left.mpr
      intro e heQ heT
      have hs (Q : Finset (Finset α)) (he : e ∈ E Q) :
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
        have hm (Q : Finset (Finset α)) :
            e ∈ E Q ↔ e ∈ A Q ∨ Q ∈ J ∧ e ∈ Q := by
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
    exact ⟨H.biUnion blocks, hcover ▸ IsDecomposition.biUnion H E blocks hblocks hEDisj⟩

end SteinerSystems.Uniform
