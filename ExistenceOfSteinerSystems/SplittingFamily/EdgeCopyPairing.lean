/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.GraphVector
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Pairing clique copies through an edge

A signed clique sum representing a graph has one more positive copy through each graph
edge, and equally many positive and negative copies through every other pair.
An equivalence pairs the negative copies with positive copies and records the remainder.

## Main definitions

* `EdgeCopies`: the indices of clique copies containing a given nonloop pair.

## Main statements

* `nonempty_equiv_edgeCopies_sum_fin`: the negative copies through an edge pair with positive
  copies, leaving one positive copy for a graph edge.
-/

public section

namespace SimpleGraph

variable {α ι κ : Type*} [DecidableEq α]

/-- Indices of clique copies containing a given nonloop unordered pair. -/
abbrev EdgeCopies (C : ι → Finset α) (e : Sym2 α) :=
  {i // e ∈ (C i).sym2 ∧ ¬e.IsDiag}

private lemma card_edgeCopies [Fintype ι] (C : ι → Finset α) (e : Sym2 α) :
    (Fintype.card (EdgeCopies C e) : ℤ) = ∑ i, cliqueVector (C i) e := by
  simp [EdgeCopies, cliqueVector, Fintype.card_subtype]

/-- The excess of positive copies through an edge is its coefficient in the remainder graph. -/
private lemma card_edgeCopies_eq_add [Fintype ι] [Fintype κ] {G : SimpleGraph α}
    [DecidableRel G.Adj] {P : ι → Finset α} {N : κ → Finset α}
    (h : ∑ i, cliqueVector (P i) = graphVector G + ∑ j, cliqueVector (N j)) (e : Sym2 α) :
    Fintype.card (EdgeCopies P e) = Fintype.card (EdgeCopies N e) +
      if e ∈ G.edgeSet then 1 else 0 := by
  apply Int.natCast_inj.mp
  have he := congrArg (fun w ↦ w e) h
  simp only [Finset.sum_apply, Pi.add_apply, ← card_edgeCopies, graphVector] at he
  simpa [add_comm] using he

/-- Pair all negative copies through an edge, with one positive copy left for a graph edge. -/
lemma nonempty_equiv_edgeCopies_sum_fin [Fintype ι] [Fintype κ] {G : SimpleGraph α}
    [DecidableRel G.Adj] {P : ι → Finset α} {N : κ → Finset α}
    (h : ∑ i, cliqueVector (P i) = graphVector G + ∑ j, cliqueVector (N j)) (e : Sym2 α) :
    Nonempty (EdgeCopies P e ≃ EdgeCopies N e ⊕ Fin (if e ∈ G.edgeSet then 1 else 0)) := by
  apply Fintype.card_eq.mp
  simpa using card_edgeCopies_eq_add h e

/-- A nonloop pair contained in a set of at most two vertices uses all its vertices. -/
private lemma toFinset_eq_of_mem_sym2_of_card_le_two {s : Finset α} (hs : s.card ≤ 2)
    {e : Sym2 α} (he : e ∈ s.sym2) (hne : ¬e.IsDiag) : e.toFinset = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_sym2_iff.mp he x (Sym2.mem_toFinset.mp hx)
  · simpa [Sym2.card_toFinset_of_not_isDiag e hne] using hs

/-- A clique meeting the old vertices in at most two points contains at most one old edge. -/
private lemma eq_of_mem_sym2_inter_of_card_le_two {s Z : Finset α} (hs : (s ∩ Z).card ≤ 2)
    {e f : Sym2 α} (he : e ∈ (s ∩ Z).sym2) (hne : ¬e.IsDiag)
    (hf : f ∈ (s ∩ Z).sym2) (hnf : ¬f.IsDiag) : e = f := by
  have h := (toFinset_eq_of_mem_sym2_of_card_le_two hs he hne).trans
    (toFinset_eq_of_mem_sym2_of_card_le_two hs hf hnf).symm
  apply Sym2.ext
  intro x
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]

end SimpleGraph
