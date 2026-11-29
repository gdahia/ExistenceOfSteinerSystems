/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SplittingFamily.Basic
public import ExistenceOfSteinerSystems.SplittingFamily.EdgeCopyPairing
import ExistenceOfSteinerSystems.IntegerSpan.Map
import ExistenceOfSteinerSystems.SplittingFamily.IncidenceVector
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Positive and negative copies after splitting

For a positive root, the quadratic blocks are positive and the other affine blocks
are negative. A negative root reverses these signs. Copy indices retain the identity
of the attachment, even when vertex sets coincide.

## Main definitions

* `BlockCopies`: the separately indexed blocks of the chosen sign from each attached switch.
* `splitClique`: the vertex set of a block in the common vertex set.

## Main statements

* `sum_splitCliqueVector_eq_add`: the split copies have the same signed incidence as the old
  graph.
* `nonempty_equiv_splitEdgeCopies_sum_fin`: the split family pairs positive and negative copies
  through every edge.
-/

public section

namespace SimpleGraph.SplittingFamily

open SplittingSwitch

/-- The blocks on one side of the splitting identity. -/
@[expose]
def blocks (q : ℕ) (positive : Bool) : Finset (Finset (Fin q × ZMod (p q))) :=
  if positive then D₁ q else (D₀ q).erase (Q₀ q 0 0)

/-- Each attached switch contributes separately indexed blocks of the chosen sign. -/
abbrev BlockCopies {ι : Type*} (q : ℕ) (positive : ι → Bool) :=
  Σ i, ↥(blocks q (positive i))

variable {α ι : Type*} {q : ℕ}

/-- The vertex set of a block in the common ambient graph. -/
@[expose]
noncomputable def splitClique (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    {positive : ι → Bool} : BlockCopies q positive → Finset (Vertex α ι q)
  | ⟨i, s⟩ => s.val.map (embedding C hC i)

private lemma card_blocks_le (q : ℕ) (positive : Bool) : (blocks q positive).card ≤ p q ^ 2 := by
  cases positive
  · exact Finset.card_erase_le.trans (card_D₀_le q)
  · exact card_D₁_le q

private lemma card_blockCopies_le [Fintype ι] (q : ℕ) (positive : ι → Bool) :
    Fintype.card (BlockCopies q positive) ≤ Fintype.card ι * p q ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  refine le_trans ?_ (by simp : (∑ _ : ι, p q ^ 2) ≤ Fintype.card ι * p q ^ 2)
  apply Finset.sum_le_sum
  intro i hi
  exact card_blocks_le q (positive i)

private lemma card_splitClique (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    {positive : ι → Bool} (b : BlockCopies q positive) : (splitClique C hC b).card = q := by
  obtain ⟨i, s, hs⟩ := b
  simp only [splitClique, Finset.card_map]
  cases hb : positive i
  · obtain ⟨hne, a, d, rfl⟩ := (by simpa [blocks, hb] using hs :
      s ≠ Q₀ q 0 0 ∧ ∃ a d, Q₀ q a d = s)
    exact (isNClique_Q₀ q a d).card_eq
  · obtain ⟨a, d, rfl⟩ := mem_D₁.mp (by simpa [blocks, hb] using hs)
    exact (isNClique_Q₁ q a d).card_eq

variable [DecidableEq α] [DecidableEq ι]

private lemma sum_blocks_sub_sum_blocks_not (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    (i : ι) (positive : Bool) :
    (∑ s ∈ blocks q positive, cliqueVector (s.map (embedding C hC i))) -
      (∑ s ∈ blocks q (!positive), cliqueVector (s.map (embedding C hC i))) =
        if positive then cliqueVector ((C i).map (rootInclusion α ι q))
          else -cliqueVector ((C i).map (rootInclusion α ι q)) := by
  rw [cliqueVector_root_eq_sub C hC i]
  cases positive <;> simp [blocks, neg_sub]

private lemma sum_splitCliqueVector [Fintype ι] (C : ι → Finset α)
    (hC : ∀ i, (C i).card = q) (positive : ι → Bool) :
    (∑ b : BlockCopies q positive, cliqueVector (splitClique C hC b)) =
      ∑ i, ∑ s ∈ blocks q (positive i), cliqueVector (s.map (embedding C hC i)) := by
  rw [Fintype.sum_sigma]
  congr with i
  exact congrFun (Finset.sum_coe_sort (blocks q (positive i))
    (fun s ↦ cliqueVector (s.map (embedding C hC i)))) _

/-- The positive and negative split copies have the same signed incidence as the old graph. -/
lemma sum_splitCliqueVector_eq_add [Finite α] [Fintype ι]
    (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (positive : ι → Bool)
    (G : SimpleGraph α) [DecidableRel G.Adj]
    [DecidableRel (G.map (rootInclusion α ι q)).Adj]
    (h : ∑ i, (if positive i then cliqueVector (C i) else -cliqueVector (C i)) =
      graphVector G) :
    (∑ b : BlockCopies q positive, cliqueVector (splitClique C hC b)) =
      graphVector (G.map (rootInclusion α ι q)) +
        ∑ b : BlockCopies q (fun i ↦ !positive i), cliqueVector (splitClique C hC b) := by
  let := Fintype.ofFinite α
  rw [← sub_eq_iff_eq_add]
  rw [sum_splitCliqueVector, sum_splitCliqueVector]
  rw [← Finset.sum_sub_distrib]
  simp_rw [sum_blocks_sub_sum_blocks_not]
  simpa [apply_ite] using congrArg (mapEdgeVector (rootInclusion α ι q)) h

omit [DecidableEq ι] in
/-- The split family pairs positive and negative copies through every edge. -/
lemma nonempty_equiv_splitEdgeCopies_sum_fin [Finite α] [Fintype ι]
    (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (positive : ι → Bool)
    (G : SimpleGraph α) [DecidableRel G.Adj]
    [DecidableRel (G.map (rootInclusion α ι q)).Adj]
    (h : ∑ i, (if positive i then cliqueVector (C i) else -cliqueVector (C i)) =
      graphVector G) (e : Sym2 (Vertex α ι q)) :
    Nonempty
      (EdgeCopies (splitClique C hC (positive := positive)) e ≃
        EdgeCopies (splitClique C hC (positive := fun i ↦ !positive i)) e ⊕
          Fin (if e ∈ (G.map (rootInclusion α ι q)).edgeSet then 1 else 0)) := by
  classical
  exact nonempty_equiv_edgeCopies_sum_fin (sum_splitCliqueVector_eq_add C hC positive G h) e

end SimpleGraph.SplittingFamily
