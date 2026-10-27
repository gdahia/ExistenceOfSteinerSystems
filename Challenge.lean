/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib

/-!
# Wilson's clique decomposition theorem

For each $q \ge 2$ there is a threshold $n_0$ such that, for every $n \ge n_0$, the complete
graph $K_n$ has a decomposition into $q$-cliques exactly when $q-1$ divides $n-1$ and
$\binom q2$ divides $\binom n2$. The proofs are in `Solution.lean`.
-/

@[expose] public section

namespace SimpleGraph

/-- Every edge of `G` belongs to exactly one clique in `𝒞`, and each clique has size `q`. -/
def IsCliqueDecomposition {α : Type*} (G : SimpleGraph α) (q : ℕ)
    (𝒞 : Set (Finset α)) : Prop :=
  (∀ s ∈ 𝒞, G.IsNClique q s) ∧
    ∀ ⦃x y⦄, G.Adj x y → ∃! s, s ∈ 𝒞 ∧ x ∈ s ∧ y ∈ s

/-- **Wilson's theorem for clique decompositions.** For each integer $q \ge 2$ there is a
threshold $n_0$ such that, for every $n \ge n_0$, the complete graph on $n$ vertices has a
decomposition into $q$-cliques if and only if $q-1$ divides $n-1$ and $\binom q2$ divides
$\binom n2$. -/
theorem exists_isCliqueDecomposition_iff_dvd' (q : ℕ) (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  sorry

end SimpleGraph
