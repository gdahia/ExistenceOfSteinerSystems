/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Wilson's theorem for clique decompositions

For each `q ≥ 2` there is a threshold `n₀` such that, for every `n ≥ n₀`, the complete graph on
`Fin n` has a decomposition into cliques of size `q` exactly when `q - 1 ∣ n - 1` and
`q.choose 2 ∣ n.choose 2`. The proofs are in `Solution.lean`.

## Main definitions

* `SimpleGraph.IsCliqueDecomposition`: every edge of `G` lies in exactly one member of a family
  of cliques of size `q`.

## Main statements

* `SimpleGraph.exists_isCliqueDecomposition_iff_dvd'`: Wilson's theorem for clique
  decompositions, with a `sorry` placeholder.
-/

@[expose] public section

namespace SimpleGraph

/-- `𝒞` is a family of cliques of size `q` of `G`, and every edge of `G` lies in exactly one
member of `𝒞`. -/
def IsCliqueDecomposition {α : Type*} (G : SimpleGraph α) (q : ℕ) (𝒞 : Set (Finset α)) : Prop :=
  (∀ s ∈ 𝒞, G.IsNClique q s) ∧ ∀ ⦃x y⦄, G.Adj x y → ∃! s, s ∈ 𝒞 ∧ x ∈ s ∧ y ∈ s

/-- **Wilson's theorem for clique decompositions.** For each `q ≥ 2` there is a threshold `n₀`
such that, for every `n ≥ n₀`, the complete graph on `Fin n` has a decomposition into cliques of
size `q` if and only if `q - 1 ∣ n - 1` and `q.choose 2 ∣ n.choose 2`. -/
theorem exists_isCliqueDecomposition_iff_dvd' (q : ℕ) (hq : 2 ≤ q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  sorry

end SimpleGraph
