/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Wilson's theorem on the existence of Steiner systems

For every $k$ and every sufficiently large $n$ satisfying
$k - 1 \mid n - 1$ and $\binom{k}{2} \mid \binom{n}{2}$, the edges of the complete graph
$K_n$ can be partitioned into cliques of size $k$. The case $k(k - 1) \mid n - 1$ is retained
as a corollary. This is the existence theorem of R. M. Wilson,
*An existence theory for pairwise balanced designs*,
I, II and III, J. Combin. Theory Ser. A 13 (1972), 220–245 and 246–273, and 18 (1975), 71–79.

Hypergraphs are Mathlib's `Hypergraph` and cliques are Mathlib's `SimpleGraph.IsNClique`. The
predicates `Hypergraph.IsSteinerSystem` and `SimpleGraph.IsCliqueDecomposition` are the ones
defined in `ExistenceOfSteinerSystems.SteinerSystem` and
`ExistenceOfSteinerSystems.CliqueDecomposition`, with the same `variable` lines. This module
imports Mathlib alone and the proofs are in the companion `Solution` module.
-/

@[expose] public section

open Filter

namespace Hypergraph

variable {α : Type*}

/-- The edges of `H` have `k` vertices each and every pair of distinct vertices of `H` lies in
exactly one edge. -/
def IsSteinerSystem (H : Hypergraph α) (k : ℕ) : Prop :=
  (∀ e ∈ E(H), e.ncard = k) ∧
    ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → ∃! e, e ∈ E(H) ∧ x ∈ e ∧ y ∈ e

/-- **Wilson's theorem.** Every sufficiently large admissible order has a Steiner system
`S(2, k, n)`. -/
theorem eventually_exists_isSteinerSystem_of_admissible' (k : ℕ) :
    ∀ᶠ n in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.IsSteinerSystem k :=
  sorry

/-- A corollary of Wilson's theorem. For every $k$ and every large $n$ with
$k(k - 1) \mid n - 1$, there is a Steiner system $S(2, k, n)$: a partition of the edges of
$K_n$ into cliques of size $k$. -/
theorem eventually_exists_isSteinerSystem' (k : ℕ) :
    ∀ᶠ n in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.IsSteinerSystem k :=
  sorry

end Hypergraph

namespace SimpleGraph

variable {α : Type*}

/-- `𝒞` is a family of cliques of size `k` of `G` and every edge of `G` lies in exactly one
member of `𝒞`. -/
def IsCliqueDecomposition (G : SimpleGraph α) (k : ℕ) (𝒞 : Set (Finset α)) : Prop :=
  (∀ s ∈ 𝒞, G.IsNClique k s) ∧ ∀ ⦃x y⦄, G.Adj x y → ∃! s, s ∈ 𝒞 ∧ x ∈ s ∧ y ∈ s

/-- **Wilson's theorem**, for clique decompositions at every sufficiently large admissible
order. -/
theorem eventually_exists_isCliqueDecomposition_of_admissible' (k : ℕ) :
    ∀ᶠ n in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 :=
  sorry

/-- A corollary of Wilson's theorem, for clique decompositions. For every $k$ and every large
$n$ with $k(k - 1) \mid n - 1$, the edges of $K_n$ can be partitioned into cliques of size $k$. -/
theorem eventually_exists_isCliqueDecomposition' (k : ℕ) :
    ∀ᶠ n in atTop, k * (k - 1) ∣ n - 1 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 :=
  sorry

end SimpleGraph
