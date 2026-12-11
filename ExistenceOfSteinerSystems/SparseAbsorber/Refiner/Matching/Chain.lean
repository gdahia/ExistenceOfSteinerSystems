/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Data.Finset.Powerset
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A chain of matching windows

Successive bins absorb optional input vertices. Only a small remainder in the
last bin is passed to the next step, so each vertex participates in few windows.

## Main definitions

* `chainWindow`: the preceding reserve bin together with the current input and reserve bin.

## Main statements

* `exists_chain_matching`: a matching of the chain leaving fewer than one block, all in the last
  bin.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- The preceding reserve bin, or the empty set at the start of the chain. -/
@[expose]
def chainPrevious (B : ℕ → Finset α) (i : ℕ) : Finset α :=
  if i = 0 then ∅ else B (i-1)

/-- The preceding reserve bin together with the current input and reserve bin. -/
@[expose]
def chainWindow (B U : ℕ → Finset α) (i : ℕ) : Finset α :=
  chainPrevious B i ∪ (U i ∪ B i)

private lemma chainPrevious_subset (B U : ℕ → Finset α) (m : ℕ) :
    chainPrevious B m ⊆ (range m).biUnion (fun i => U i ∪ B i) := by
  by_cases hm : m = 0
  · simp [chainPrevious, hm]
  · simp only [chainPrevious, hm, ↓reduceIte]
    exact (subset_union_right : B (m-1) ⊆ U (m-1) ∪ B (m-1)).trans
      (subset_biUnion_of_mem (fun i => U i ∪ B i)
        (mem_range.mpr (show m - 1 < m by omega)))

private lemma chain_prefix_disjoint {B U : ℕ → Finset α} {m : ℕ}
    (h : ((range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => U i ∪ B i)) :
    Disjoint ((range m).biUnion (fun i => U i ∪ B i)) (U m ∪ B m) := by
  rw [disjoint_biUnion_left]
  intro i hi
  exact h (mem_range.mpr (by have := mem_range.mp hi; omega))
    (mem_range.mpr (by omega)) (by have := mem_range.mp hi; omega)

private lemma chain_cover_step {V T : Finset α} (C : Finset α) {S : Finset α} (hT : T ⊆ V)
    (hS : Disjoint V S) :
    (V \ T) ∪ ((T ∪ C) \ S) = (V ∪ C) \ S := by
  ext x
  by_cases hxS : x ∈ S
  · have hxV : x ∉ V := fun hx => disjoint_left.mp hS hx hxS
    simp [hxS, hxV]
  · simp only [mem_union, mem_sdiff, hxS, not_false_eq_true, and_true]
    constructor
    · rintro (⟨hv, _⟩ | ht | hc)
      · exact Or.inl hv
      · exact Or.inl (hT ht)
      · exact Or.inr hc
    · rintro (hv | hc)
      · by_cases ht : x ∈ T
        · exact Or.inr (Or.inl ht)
        · exact Or.inl ⟨hv, ht⟩
      · exact Or.inr (Or.inr hc)

/-- The induction invariant for the chain: all uncovered vertices lie in the
last bin, with fewer than one full block remaining. -/
theorem exists_chain_matching {q : ℕ} (hq : 0 < q) {B U : ℕ → Finset α} {m : ℕ}
    (hB : ∀ i < m, (B i).card = q) (hU : ∀ i < m, (U i).card ≤ 1)
    (hUB : ∀ i < m, Disjoint (U i) (B i))
    (hdisj : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => U i ∪ B i)) :
    ∃ M : Finset (Finset α), ∃ T ⊆ chainPrevious B m,
      M ⊆ (range m).biUnion (fun i => (chainWindow B U i).powersetCard q) ∧
      Pseudorandom.IsUniform M q ∧ Pseudorandom.IsMatching M ∧
      M.biUnion id = ((range m).biUnion (fun i => U i ∪ B i)) \ T ∧ T.card < q := by
  induction m with
  | zero =>
    refine ⟨∅, ∅, empty_subset _, empty_subset _, ?_, ?_, by simp, hq⟩
    · intro e he; simp at he
    · intro e he; simp at he
  | succ m ih =>
    obtain ⟨M, T, hT, hM, hu, hm, hc, ht⟩ := ih
      (fun i hi => hB i (by omega)) (fun i hi => hU i (by omega))
      (fun i hi => hUB i (by omega))
      (fun i hi j hj hij => hdisj
        (mem_range.mpr (by have := mem_range.mp hi; omega))
        (mem_range.mpr (by have := mem_range.mp hj; omega)) hij)
    let V := (range m).biUnion (fun i => U i ∪ B i)
    have hTV : T ⊆ V := hT.trans (chainPrevious_subset B U m)
    have hd : Disjoint V (U m ∪ B m) := chain_prefix_disjoint hdisj
    have hAcard : (T ∪ U m).card ≤ q :=
      (card_union_le _ _).trans (by have := hU m (by omega); omega)
    have hAB : Disjoint (T ∪ U m) (B m) :=
      disjoint_union_left.mpr ⟨hd.mono hTV subset_union_right, hUB m (by omega)⟩
    obtain ⟨P, S, hSB, hpu, hpm, hpc, hsc⟩ :=
      matching_step_with_remainder hq hAcard (hB m (by omega)) hAB
    have hPS : P.biUnion id ⊆ T ∪ (U m ∪ B m) := by
      rw [hpc, union_assoc]
      exact sdiff_subset
    have hVP : Disjoint (M.biUnion id) (P.biUnion id) := by
      rw [hc]
      apply Disjoint.mono_right hPS
      apply disjoint_union_right.mpr
      exact ⟨sdiff_disjoint, hd.mono_left sdiff_subset⟩
    refine ⟨M ∪ P, S, ?_, ?_, ?_, matching_union_of_disjoint_vertices hm hpm hVP, ?_, ?_⟩
    · simpa only [chainPrevious, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hSB
    · apply union_subset
      · exact hM.trans (biUnion_subset_biUnion_of_subset_left _ (range_mono (by omega)))
      · intro e he
        apply mem_biUnion.mpr
        refine ⟨m, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨?_, hpu e he⟩⟩
        exact ((subset_biUnion_of_mem id he).trans hPS).trans
          (union_subset_union hT (Subset.refl _))
    · intro e he
      rcases mem_union.mp he with he | he
      · exact hu e he
      · exact hpu e he
    · rw [union_biUnion, hc, hpc, range_add_one, biUnion_insert]
      change (V \ T) ∪ ((T ∪ U m) ∪ B m) \ S = ((U m ∪ B m) ∪ V) \ S
      rw [union_assoc, chain_cover_step (U m ∪ B m) hTV
        (hd.mono_right (hSB.trans subset_union_right)), union_comm V]
    · rw [hsc]
      exact Nat.mod_lt _ hq

end ExistenceOfSteinerSystems
