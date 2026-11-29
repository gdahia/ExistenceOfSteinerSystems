/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Construction
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.EnumerationPairs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Partitioning the edges meeting a pool into stars

## Main statements

* `exists_star_phase_enumeration`: the edges inside `U ∪ W` separate from stars centered outside
  this union.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma star_phase_input_count_le {s : ℕ} {m : Fin s → ℕ}
    (input : StarPhaseInput m ↪ ι) (X : Finset ι)
    (hinput : ∀ i j, input ⟨i, j⟩ ∈ X) : ∑ i, m i ≤ X.card := by
  have hsub : univ.map input ⊆ X := by
    intro e he
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp he
    exact hinput i j
  simpa only [card_map, card_univ, Fintype.card_sigma, Fintype.card_fin] using card_le_card hsub

omit [DecidableEq ι] in
private lemma star_phase_old_load_le {s : ℕ} {m : Fin s → ℕ}
    (input : StarPhaseInput m ↪ ι) (p : ι → Finset α) (U : Finset α)
    (E : Finset ι) (old : ∀ i, Fin (m i) → U)
    (hinput : ∀ i j, input ⟨i, j⟩ ∈ E)
    (hold : ∀ i j, (old i j : α) ∈ p (input ⟨i, j⟩)) (v : α) :
    (∑ i, (univ.filter (fun j => (old i j : α) = v)).card) ≤ labeledPairDegree p E v := by
  classical
  let T : Finset (StarPhaseInput m) := univ.filter (fun x => (old x.1 x.2 : α) = v)
  have hcard : T.card = ∑ i, (univ.filter (fun j => (old i j : α) = v)).card := by
    have hT : T = univ.sigma (fun i => univ.filter (fun j => (old i j : α) = v)) := by
      ext x
      simp [T]
    rw [hT, card_sigma]
  have hsub : T.map input ⊆ E.filter (fun e => v ∈ p e) := by
    intro e he
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_map.mp he
    have hv : (old i j : α) = v := (mem_filter.mp hij).2
    exact mem_filter.mpr ⟨hinput i j, hv ▸ hold i j⟩
  rw [← hcard]
  exact (card_map input).symm.le.trans (card_le_card hsub)

/-- Separate edges contained in `U ∪ W` from stars centered outside this union.
Every input edge meets `U`, so its center outside `U` is unique. -/
theorem exists_star_phase_enumeration (p : ι → Finset α) (X : Finset ι) (U W : Finset α)
    (hX : ∀ e ∈ X, (p e).card = 2) (hmeet : ∀ e ∈ X, ∃ v ∈ p e, v ∈ U) :
    ∃ s : ℕ, ∃ m : Fin s → ℕ, ∃ c : Fin s ↪ α,
    ∃ input : StarPhaseInput m ↪ ι, ∃ old : ∀ i, Fin (m i) → U, ∃ B : Finset ι,
      (∀ i, c i ∉ U ∪ W) ∧
      (∀ i j, p (input ⟨i, j⟩) = {c i, (old i j : α)}) ∧
      B ⊆ X ∧
      (∀ i, starPhaseInputFiber input i ⊆ X) ∧
      X = B ∪ univ.biUnion (starPhaseInputFiber input) ∧
      Disjoint B (univ.biUnion (starPhaseInputFiber input)) ∧
      (∀ e ∈ B, p e ⊆ U ∪ W) ∧
      (∀ i, X.filter (fun e => c i ∈ p e) = starPhaseInputFiber input i) ∧
      (∑ i, m i) ≤ X.card ∧
      (∀ i, m i = labeledPairDegree p X (c i)) ∧
      (∀ v, (∑ i, (univ.filter (fun j => (old i j : α) = v)).card) ≤
        labeledPairDegree p X v) ∧
      ∀ i, c i ∈ X.biUnion p := by
  classical
  let C := (X.biUnion p) \ (U ∪ W)
  let c : Fin C.card ↪ α := starEnumerationEmbedding C
  have hc (i : Fin C.card) : c i ∈ C := starEnumerationEmbedding_mem C i
  have hcnot (i : Fin C.card) : c i ∉ U ∪ W := (mem_sdiff.mp (hc i)).2
  have hcU (i : Fin C.card) : c i ∉ U := fun hi => hcnot i (mem_union_left _ hi)
  let F : Fin C.card → Finset ι := fun i => X.filter (fun e => c i ∈ p e)
  have hF : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro e hei hej
    obtain ⟨heX, hci⟩ := mem_filter.mp hei
    have hcj := (mem_filter.mp hej).2
    exact hij (c.injective (pair_outside_pool_unique (hX e heX) hci (hcU i)
      hcj (hcU j) (hmeet e heX)))
  let input := starFiberEnumeration F hF
  have hinputF (i : Fin C.card) (j : Fin (F i).card) : input ⟨i, j⟩ ∈ F i :=
    starEnumerationEmbedding_mem (F i) j
  have hinputX (i : Fin C.card) (j : Fin (F i).card) : input ⟨i, j⟩ ∈ X :=
    (mem_filter.mp (hinputF i j)).1
  have hinputc (i : Fin C.card) (j : Fin (F i).card) : c i ∈ p (input ⟨i, j⟩) :=
    (mem_filter.mp (hinputF i j)).2
  have hother : ∀ i j, ∃ v : U, p (input ⟨i, j⟩) = {c i, (v : α)} := by
    intro i j
    exact pair_other_endpoint_in_pool (hX _ (hinputX i j)) (hinputc i j) (hcU i)
      (hmeet _ (hinputX i j))
  choose old hold using hother
  let B := X.filter (fun e => p e ⊆ U ∪ W)
  have hfiber (i : Fin C.card) : starPhaseInputFiber input i = F i :=
    starFiberEnumeration_fiber F hF i
  have hpartition : X = B ∪ univ.biUnion (starPhaseInputFiber input) := by
    ext e
    constructor
    · intro heX
      by_cases heB : p e ⊆ U ∪ W
      · exact mem_union_left _ (mem_filter.mpr ⟨heX, heB⟩)
      · obtain ⟨v, hve, hvout⟩ := not_subset.mp heB
        have hvC : v ∈ C := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, heX, hve⟩, hvout⟩
        obtain ⟨i, hi⟩ := starEnumerationEmbedding_surj C hvC
        apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨i, mem_univ _, ?_⟩
        rw [hfiber]
        exact mem_filter.mpr ⟨heX, hi.symm ▸ hve⟩
    · intro he
      rcases mem_union.mp he with heB | heF
      · exact (mem_filter.mp heB).1
      · obtain ⟨i, _, hei⟩ := mem_biUnion.mp heF
        rw [hfiber] at hei
        exact (mem_filter.mp hei).1
  have hdisj : Disjoint B (univ.biUnion (starPhaseInputFiber input)) := by
    apply disjoint_left.mpr
    intro e heB heF
    obtain ⟨i, _, hei⟩ := mem_biUnion.mp heF
    rw [hfiber] at hei
    exact hcnot i ((mem_filter.mp heB).2 (mem_filter.mp hei).2)
  refine ⟨C.card, fun i => (F i).card, c, input, old, B, hcnot, hold,
    filter_subset _ _, ?_, hpartition, hdisj, ?_, ?_,
    star_phase_input_count_le input X hinputX, ?_, ?_, ?_⟩
  · intro i
    rw [hfiber]
    exact filter_subset _ _
  · intro e he
    exact (mem_filter.mp he).2
  · intro i
    exact (hfiber i).symm
  · intro i
    rfl
  · intro v
    exact star_phase_old_load_le input p U X old hinputX
      (fun i j => by rw [hold]; exact mem_insert_of_mem (mem_singleton_self _)) v
  · intro i
    exact (mem_sdiff.mp (hc i)).1

end ExistenceOfSteinerSystems
