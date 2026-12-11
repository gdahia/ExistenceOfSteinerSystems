/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Switch.Cancellation.Basic
import ExistenceOfSteinerSystems.CliqueDecomposition.Gluing
import ExistenceOfSteinerSystems.CliqueDecomposition.Map
import Mathlib.Tactic.Lemma

/-!
# The two decompositions of the cancellation switch

The first decomposition retains the positive root. The second retains the negative root.
In each case the shared clique is removed from exactly one copy.

## Main definitions

* `SimpleGraph.CancellationSwitch.Dplus`: the decomposition retaining the positive root.
* `SimpleGraph.CancellationSwitch.Dminus`: the decomposition retaining the negative root.

## Main statements

* `SimpleGraph.CancellationSwitch.isCliqueDecomposition_Dplus`,
  `SimpleGraph.CancellationSwitch.isCliqueDecomposition_Dminus`: both are clique decompositions
  of the switch.
-/

public section

namespace SimpleGraph.CancellationSwitch

open SplittingSwitch

/-- The decomposition retaining the positive root. -/
@[expose] def Dplus (q : ℕ) : Set (Finset (Vertex q)) :=
  (Finset.map (left q)) '' {s | ∃ a d, Q₀ q a d = s} ∪
    (((Finset.map (right q)) '' {s | ∃ a d, Q₀ q a d = s}) \
      {(Q₀ q 0 0).map (right q)})

/-- The decomposition retaining the negative root. -/
@[expose] def Dminus (q : ℕ) : Set (Finset (Vertex q)) :=
  (((Finset.map (left q)) '' {s | ∃ a d, Q₁ q a d = s}) \
      {(Q₀ q 0 0).map (right q)}) ∪
    (Finset.map (right q)) '' {s | ∃ a d, Q₁ q a d = s}

lemma isCliqueDecomposition_Dplus (q : ℕ) : (T q).IsCliqueDecomposition q (Dplus q) := by
  exact ((isCliqueDecomposition_Q₀ q).map (left q)).sup_sdiff_singleton
    ((isCliqueDecomposition_Q₀ q).map (right q))
    ⟨Q₀ q 0 0, ⟨0, 0, rfl⟩, rfl⟩ (inf_map_eq_cliqueGraph q)

lemma isCliqueDecomposition_Dminus (q : ℕ) : (T q).IsCliqueDecomposition q (Dminus q) := by
  apply ((isCliqueDecomposition_Q₁ q).map (left q)).sdiff_singleton_sup
    ((isCliqueDecomposition_Q₁ q).map (right q))
  · rw [map_zero_right_eq_map_C_left]
    exact ⟨C q, ⟨0, -1, rfl⟩, rfl⟩
  · exact inf_map_eq_cliqueGraph q

lemma Qplus_mem_Dplus (q : ℕ) : Qplus q ∈ Dplus q := by
  left
  exact ⟨Q₀ q 0 0, ⟨0, 0, rfl⟩, rfl⟩

lemma Qminus_mem_Dminus (q : ℕ) : Qminus q ∈ Dminus q := by
  right
  exact ⟨C q, ⟨0, -1, rfl⟩, rfl⟩

lemma isNClique_Qplus (q : ℕ) : (T q).IsNClique q (Qplus q) := by
  exact (isNClique_Q₀ (q := q) 0 0).map.mono le_sup_left

lemma isNClique_Qminus (q : ℕ) : (T q).IsNClique q (Qminus q) := by
  exact (isNClique_Q₁ (q := q) 0 (-1)).map.mono le_sup_right

end SimpleGraph.CancellationSwitch
