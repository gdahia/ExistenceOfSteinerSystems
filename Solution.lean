/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns

/-!
# Proof of Wilson's theorem for clique decompositions

The library proves the existence of a clique decomposition of every sufficiently large
admissible complete graph, and the divisibility conditions that such a decomposition
forces. `ExistenceOfDesigns.WilsonExistence` supplies both directions; the theorem below
restates the statement of `Challenge.lean`.
-/

@[expose] public section

namespace SimpleGraph

/-- **Wilson's theorem for clique decompositions.** For every fixed $q \ge 2$, all sufficiently
large complete graphs admit a decomposition into $q$-cliques exactly when the two divisibility
conditions hold. -/
theorem eventually_exists_isCliqueDecomposition_iff_dvd' (q : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 :=
  eventually_exists_isCliqueDecomposition_iff_dvd q hq

end SimpleGraph
