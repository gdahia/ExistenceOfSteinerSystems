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
total-weight divisibility. The vertex set has size at least `q + 2`.

## Main statements

* `mem_cliqueSpan_iff_isCliqueDivisibleVector`: an integer edge vector lies in the clique span
  exactly when it is divisible.
-/

public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An integer edge vector belongs to the clique span exactly when it is divisible. -/
lemma mem_cliqueSpan_iff_isCliqueDivisibleVector (q : ℕ) (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) (w : Sym2 α → ℤ) :
    w ∈ cliqueSpan α q ↔ IsCliqueDivisibleVector q w := by
  constructor
  · exact isCliqueDivisibleVector_of_mem_cliqueSpan
  · intro hw
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by grind : 0 < Fintype.card α)
    obtain ⟨z, hz, hdiag, hdegree⟩ :=
      exists_mem_cliqueSpan_sub_diag_eq_zero_edgeDegree_eq_zero hq
        (by grind : q + 1 ≤ Fintype.card α) c w hw
    have hrem := mem_cliqueSpan_of_edgeDegree_eq_zero hq hcard (w - z) hdiag hdegree
    simpa using (cliqueSpan α q).add_mem hrem hz

end SimpleGraph
