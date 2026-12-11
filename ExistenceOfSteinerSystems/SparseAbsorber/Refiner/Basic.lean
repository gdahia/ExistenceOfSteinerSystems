/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Absorber
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Turning refiners into universal absorbers

A refiner partitions every divisible leftover together with a fixed graph into
pieces from a fixed finite family. Private absorbers for those pieces can be
switched independently. This module proves that assembly operation, including
its degree bound; constructing a sparse refiner remains a separate step.

## Main definitions

* `IsPairRefiner`: `R` refines each divisible subset of `X` into disjoint pieces from `H`.

## Main statements

* `IsPairRefiner.absorber`: private absorbers for the pieces turn a refiner into an absorber.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Combine a finite family of decompositions of disjoint edge sets. -/
private lemma IsPairDecomposition.biUnion {k : ℕ} {I : Finset ι}
    {E B : ι → Finset (Finset α)}
    (hB : ∀ i ∈ I, IsPairDecomposition k (E i) (B i))
    (hdisj : (I : Set ι).PairwiseDisjoint E) :
    IsPairDecomposition k (I.biUnion E) (I.biUnion B) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [IsPairDecomposition, Pseudorandom.IsUniform, Pseudorandom.IsMatching]
  | @insert i I hi ih =>
    rw [biUnion_insert, biUnion_insert]
    apply (hB i (mem_insert_self _ _)).union
      (ih (fun j hj => hB j (mem_insert_of_mem hj)) (fun j hj l hl hjl => hdisj
        (mem_insert_of_mem hj) (mem_insert_of_mem hl) hjl))
    apply disjoint_left.mpr
    intro e hei heI
    obtain ⟨j, hj, hej⟩ := mem_biUnion.mp heI
    exact disjoint_left.mp (hdisj (mem_insert_self _ _)
      (mem_insert_of_mem hj) (by intro h; subst j; exact hi hj)) hei hej

omit [DecidableEq ι] in
/-- Degree is subadditive over an arbitrary finite family of edge sets. -/
lemma degree_biUnion_le (I : Finset ι) (E : ι → Finset (Finset α)) (v : α) :
    Pseudorandom.degree (I.biUnion E) v ≤ ∑ i ∈ I, Pseudorandom.degree (E i) v := by
  unfold Pseudorandom.degree
  have heq : (I.biUnion E).filter (v ∈ ·) = I.biUnion (fun i => (E i).filter (v ∈ ·)) := by
    ext e
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [heq]
  exact card_biUnion_le

lemma degree_union_le (E F : Finset (Finset α)) (v : α) :
    Pseudorandom.degree (E ∪ F) v ≤
      Pseudorandom.degree E v + Pseudorandom.degree F v := by
  unfold Pseudorandom.degree
  rw [filter_union]
  exact card_union_le _ _

/-- The graph `R` refines each divisible subset of `X` into disjoint pieces
chosen from the fixed family `H`. -/
structure IsPairRefiner (k : ℕ) (R X : Finset (Finset α))
    (H : Finset (Finset (Finset α))) : Prop where
  disjoint : Disjoint R X
  divisible : ∀ ⦃Q⦄, Q ∈ H → IsPairDivisible k Q
  subset : ∀ ⦃Q⦄, Q ∈ H → Q ⊆ X ∪ R
  refine : ∀ ⦃L⦄, L ⊆ X → IsPairDivisible k L →
    ∃ J ⊆ H, (J : Set (Finset (Finset α))).PairwiseDisjoint id ∧
      J.biUnion id = R ∪ L

/-- Every piece gets a private absorber, disjoint from the whole template and
from the other private absorbers. The selected pieces use their on-decomposition;
all other pieces use their off-decomposition. -/
theorem IsPairRefiner.absorber {k : ℕ} {R X : Finset (Finset α)}
    {H : Finset (Finset (Finset α))} (h : IsPairRefiner k R X H)
    {A : Finset (Finset α) → Finset (Finset α)}
    (hbase : ∀ Q ∈ H, Disjoint (A Q) (X ∪ R))
    (hprivate : (H : Set (Finset (Finset α))).PairwiseDisjoint A)
    (hoff : ∀ Q ∈ H, ∃ B, IsPairDecomposition k (A Q) B)
    (hon : ∀ Q ∈ H, ∃ B, IsPairDecomposition k (A Q ∪ Q) B) :
    IsAbsorber k (R ∪ H.biUnion A) X := by
  classical
  constructor
  · apply disjoint_left.mpr
    intro e he heX
    rcases mem_union.mp he with heR | heA
    · exact disjoint_left.mp h.disjoint heR heX
    · obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp heA
      exact disjoint_left.mp (hbase Q hQ) heQ (mem_union_left _ heX)
  · intro L hLX hL
    obtain ⟨J, hJH, hJdisj, hJcover⟩ := h.refine hLX hL
    let E : Finset (Finset α) → Finset (Finset α) :=
      fun Q => A Q ∪ if Q ∈ J then Q else ∅
    have hdec : ∀ Q ∈ H, ∃ B, IsPairDecomposition k (E Q) B := by
      intro Q hQ
      by_cases hQJ : Q ∈ J
      · simpa [E, hQJ] using hon Q hQ
      · simpa [E, hQJ] using hoff Q hQ
    choose B hB using hdec
    let blocks : Finset (Finset α) → Finset (Finset α) :=
      fun Q => if hQ : Q ∈ H then B Q hQ else ∅
    have hblocks : ∀ Q ∈ H, IsPairDecomposition k (E Q) (blocks Q) := by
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
      · exact disjoint_left.mp (hbase Q hQ) heQA (h.subset hT heTT)
      · exact disjoint_left.mp (hbase T hT) heTA (h.subset hQ heQQ)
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
    exact ⟨H.biUnion blocks, hcover ▸ IsPairDecomposition.biUnion hblocks hEDisj⟩

/-- The assembled absorber inherits the sum of the private degree costs. -/
private lemma refiner_absorber_degree_le (R : Finset (Finset α))
    (H : Finset (Finset (Finset α)))
    (A : Finset (Finset α) → Finset (Finset α)) (v : α) :
    Pseudorandom.degree (R ∪ H.biUnion A) v ≤
      Pseudorandom.degree R v + ∑ Q ∈ H, Pseudorandom.degree (A Q) v := by
  exact (degree_union_le _ _ _).trans (Nat.add_le_add_left (degree_biUnion_le H A v) _)

end ExistenceOfSteinerSystems
