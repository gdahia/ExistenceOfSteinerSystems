/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
import ExistenceOfSteinerSystems.CompleteGraph

/-!
# Wilson's theorem for clique decompositions

The statement of `Challenge.lean`, which is the library theorem
`SimpleGraph.exists_isCliqueDecomposition_iff_dvd` with a prime added to its name. The definition
`SimpleGraph.IsCliqueDecomposition` is that of the library.

## Main statements

* `SimpleGraph.exists_isCliqueDecomposition_iff_dvd'`: Wilson's theorem for clique
  decompositions.
-/

public section

namespace SimpleGraph

/-- **Wilson's theorem for clique decompositions.** For each `q ≥ 2` there is a threshold `n₀`
such that, for every `n ≥ n₀`, the complete graph on `Fin n` has a decomposition into cliques of
size `q` if and only if `q - 1 ∣ n - 1` and `q.choose 2 ∣ n.choose 2`. -/
theorem exists_isCliqueDecomposition_iff_dvd' (q : ℕ) (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 :=
  exists_isCliqueDecomposition_iff_dvd q hq

end SimpleGraph
