/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import ExistenceOfSteinerSystems.IntegerSpan.GraphVector
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Decompositions from incidence-vector sums

If a finite family of clique vectors sums to the incidence vector of a graph,
then the family covers each edge exactly once. This converts the final positive
sum in the absorber construction into a graph decomposition.

## Main statements

* `isCliqueDecomposition_range_of_sum_cliqueVector_eq`: a finite family with the graph's incidence
  sum is a clique decomposition.
-/

public section

namespace SimpleGraph

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- The incidence sum counts the indices whose blocks contain a given pair. -/
private lemma card_filter_mem_of_sum_cliqueVector_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {C : ι → Finset α} (h : ∑ i, cliqueVector (C i) = graphVector G)
    {x y : α} (hxy : x ≠ y) :
    (Finset.univ.filter (fun i ↦ x ∈ C i ∧ y ∈ C i)).card = if G.Adj x y then 1 else 0 := by
  apply Int.natCast_inj.mp
  simpa [Finset.sum_apply, cliqueVector, graphVector_mk, hxy] using
    congrArg (fun w ↦ w s(x, y)) h

/-- A finite family with the graph's incidence sum is a clique decomposition. -/
lemma isCliqueDecomposition_range_of_sum_cliqueVector_eq {G : SimpleGraph α}
    [DecidableRel G.Adj] {q : ℕ} {C : ι → Finset α} (hcard : ∀ i, (C i).card = q)
    (h : ∑ i, cliqueVector (C i) = graphVector G) :
    G.IsCliqueDecomposition q (Set.range C) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro s ⟨i, rfl⟩
    refine ⟨?_, hcard i⟩
    intro x hx y hy hxy
    have hpos : 0 < (Finset.univ.filter (fun i ↦ x ∈ C i ∧ y ∈ C i)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩⟩
    rw [card_filter_mem_of_sum_cliqueVector_eq h hxy] at hpos
    grind
  · intro x y hxy
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
      (by simpa [hxy] using card_filter_mem_of_sum_cliqueVector_eq h hxy.ne)
    have hmem (j : ι) : (x ∈ C j ∧ y ∈ C j) ↔ j = i := by
      simpa using Finset.ext_iff.mp hi j
    obtain ⟨hx, hy⟩ := (hmem i).mpr rfl
    refine ⟨C i, ⟨⟨i, rfl⟩, hx, hy⟩, ?_⟩
    rintro s ⟨⟨j, rfl⟩, hxs, hys⟩
    exact congrArg C ((hmem j).mp ⟨hxs, hys⟩)

end SimpleGraph
