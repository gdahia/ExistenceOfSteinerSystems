/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.GraphVector
public import ExistenceOfSteinerSystems.SplittingFamily.Basic
import ExistenceOfSteinerSystems.CliqueDecomposition.IncidenceVector
import ExistenceOfSteinerSystems.IntegerSpan.Map
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Incidence identities for attached splitting switches

The two finite block families replace each prescribed root by a signed clique sum.
The identity holds in the common vertex set of all attachments.

## Main statements

* `cliqueVector_root_eq_sub`: the signed splitting identity in the common vertex set.
* `sum_smul_sub_eq_graphVector`: replacing every root by its splitting identity preserves a signed
  graph representation.
-/

public section

namespace SimpleGraph.SplittingSwitch

private lemma cliqueVector_zero_eq_sub (q : ℕ) :
    cliqueVector (Q₀ q 0 0) =
      (∑ s ∈ D₁ q, cliqueVector s) - ∑ s ∈ (D₀ q).erase (Q₀ q 0 0), cliqueVector s := by
  apply (isCliqueDecomposition_D₀ q).cliqueVector_eq_sub_sum_erase
    (isCliqueDecomposition_D₁ q)
  exact mem_D₀.mpr ⟨0, 0, rfl⟩

end SimpleGraph.SplittingSwitch

namespace SimpleGraph.SplittingFamily

open SplittingSwitch

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {q : ℕ}

/-- The signed splitting identity in the common ambient vertex set. -/
lemma cliqueVector_root_eq_sub (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι) :
    cliqueVector ((C i).map (rootInclusion α ι q)) =
      (∑ s ∈ D₁ q, cliqueVector (s.map (embedding C hC i))) -
        ∑ s ∈ (D₀ q).erase (Q₀ q 0 0), cliqueVector (s.map (embedding C hC i)) := by
  simpa [map_zero_eq_map_root, rootInclusion] using
    congrArg (mapEdgeVector (embedding C hC i)) (cliqueVector_zero_eq_sub q)

/-- Replacing every root by its splitting identity preserves a signed graph representation. -/
lemma sum_smul_sub_eq_graphVector [Finite α] [Fintype ι]
    (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (c : ι → ℤ)
    (G : SimpleGraph α) [DecidableRel G.Adj]
    [DecidableRel (G.map (rootInclusion α ι q)).Adj]
    (h : ∑ i, c i • cliqueVector (C i) = graphVector G) :
    ∑ i, c i • ((∑ s ∈ D₁ q, cliqueVector (s.map (embedding C hC i))) -
      ∑ s ∈ (D₀ q).erase (Q₀ q 0 0), cliqueVector (s.map (embedding C hC i))) =
        graphVector (G.map (rootInclusion α ι q)) := by
  let := Fintype.ofFinite α
  simp_rw [← cliqueVector_root_eq_sub C hC]
  simpa using congrArg (mapEdgeVector (rootInclusion α ι q)) h

end SimpleGraph.SplittingFamily
