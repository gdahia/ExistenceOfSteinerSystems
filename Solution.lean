/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition
public import Mathlib.Order.Filter.AtTopBot.Defs
import ExistenceOfSteinerSystems.Wilson

/-!
# Proof of Wilson's theorem on the existence of Steiner systems

This module proves the declarations stated in `Challenge.lean`: the all-admissible-order
theorems `Hypergraph.eventually_exists_isSteinerSystem_of_admissible` and
`SimpleGraph.eventually_exists_isCliqueDecomposition_of_admissible`, and their
`k * (k - 1) ∣ n - 1` corollaries, from `ExistenceOfSteinerSystems.Wilson`. The
predicates `Hypergraph.IsSteinerSystem` and `SimpleGraph.IsCliqueDecomposition` are defined in
`ExistenceOfSteinerSystems.SteinerSystem` and `ExistenceOfSteinerSystems.CliqueDecomposition`.
-/

@[expose] public section

open Filter

namespace Hypergraph

/-- **Wilson's theorem.** Every sufficiently large admissible order has a Steiner system
`S(2, k, n)`. -/
theorem eventually_exists_isSteinerSystem_of_admissible' (k : ℕ) :
    ∀ᶠ n in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.IsSteinerSystem k :=
  eventually_exists_isSteinerSystem_of_admissible k

/-- A corollary of Wilson's theorem. For every $k$ and every large $n$ with
$k(k - 1) \mid n - 1$, there is a Steiner system $S(2, k, n)$: a partition of the edges of
$K_n$ into cliques of size $k$. -/
theorem eventually_exists_isSteinerSystem' (k : ℕ) :
    ∀ᶠ n in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.IsSteinerSystem k :=
  eventually_exists_isSteinerSystem k

end Hypergraph

namespace SimpleGraph

/-- **Wilson's theorem**, for clique decompositions at every sufficiently large admissible
order. -/
theorem eventually_exists_isCliqueDecomposition_of_admissible' (k : ℕ) :
    ∀ᶠ n in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 :=
  eventually_exists_isCliqueDecomposition_of_admissible k

/-- A corollary of Wilson's theorem, for clique decompositions. For every $k$ and every large
$n$ with $k(k - 1) \mid n - 1$, the edges of $K_n$ can be partitioned into cliques of size $k$. -/
theorem eventually_exists_isCliqueDecomposition' (k : ℕ) :
    ∀ᶠ n in atTop, k * (k - 1) ∣ n - 1 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 :=
  eventually_exists_isCliqueDecomposition k

end SimpleGraph
