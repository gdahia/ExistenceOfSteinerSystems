/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib

/-!
# Wilson's clique decomposition theorem

For each $q ≥ 2$, every sufficiently large complete graph admits a decomposition into
$q$-cliques exactly when $q-1$ divides $n-1$ and $\binom q2$ divides $\binom n2$.
The proofs are in `Solution.lean`.
-/

@[expose] public section

namespace SimpleGraph

/-- Every edge of `G` belongs to exactly one clique in `𝒞`, and each clique has size `q`. -/
def IsCliqueDecomposition {α : Type*} (G : SimpleGraph α) (q : ℕ)
    (𝒞 : Set (Finset α)) : Prop :=
  (∀ s ∈ 𝒞, G.IsNClique q s) ∧
    ∀ ⦃x y⦄, G.Adj x y → ∃! s, s ∈ 𝒞 ∧ x ∈ s ∧ y ∈ s

/-- Theorem 1.1 of the note: the divisibility conditions characterize all sufficiently
large orders admitting a clique decomposition. -/
theorem eventually_exists_isCliqueDecomposition_iff_dvd' (q : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  sorry

end SimpleGraph
