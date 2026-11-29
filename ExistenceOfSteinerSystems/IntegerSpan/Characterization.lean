/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.Divisibility
import ExistenceOfSteinerSystems.IntegerSpan.DegreeReduction
import ExistenceOfSteinerSystems.IntegerSpan.ZeroDegree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The integer-span characterization

Lemma 2.1 of the source note characterizes the integer span of clique vectors by degree and
total-weight divisibility. The vertex set has size at least `q + 2`. The proof is constructive:
a divisible vector `w` is a combination of at most `2 ^ 8 * totalAbsEdgeWeight w` cliques.

## Main statements

* `IsCliqueDivisibleVector.hasBoundedCliqueCombination`: a divisible vector `w` is a combination
  of at most `2 ^ 8 * totalAbsEdgeWeight w` cliques.
* `mem_cliqueSpan_iff_isCliqueDivisibleVector`: an integer edge vector lies in the clique span
  exactly when it is divisible.
-/

public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Integer-span lemma**, with a bound: a divisible vector `w` on at least `q + 2` vertices is
a combination of at most `2 ^ 8 * totalAbsEdgeWeight w` cliques of size `q`. -/
lemma IsCliqueDivisibleVector.hasBoundedCliqueCombination {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) {w : Sym2 α → ℤ} (hw : IsCliqueDivisibleVector q w) :
    HasBoundedCliqueCombination q (2 ^ 8 * totalAbsEdgeWeight w) w := by
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by grind : 0 < Fintype.card α)
  obtain ⟨z, hz, hwz, hdiag, hdegree⟩ :=
    exists_hasBoundedCliqueCombination_sub_diag_eq_zero_edgeDegree_eq_zero hq
      (by grind : q + 1 ≤ Fintype.card α) c w hw
  have h := (hasBoundedCliqueCombination_of_edgeDegree_eq_zero hq hcard (w - z) hdiag
    hdegree).add hz
  rw [sub_add_cancel] at h
  exact h.mono (by grind)

/-- An integer edge vector belongs to the clique span exactly when it is divisible. -/
lemma mem_cliqueSpan_iff_isCliqueDivisibleVector (q : ℕ) (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) (w : Sym2 α → ℤ) :
    w ∈ cliqueSpan α q ↔ IsCliqueDivisibleVector q w :=
  ⟨isCliqueDivisibleVector_of_mem_cliqueSpan,
    fun hw ↦ (hw.hasBoundedCliqueCombination hq hcard).mem_cliqueSpan⟩

end SimpleGraph
