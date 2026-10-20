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
# The existence conjecture for combinatorial designs

For fixed `2 ≤ r < k` and positive index `ℓ`, every sufficiently large order
satisfying the binomial divisibility conditions admits a family of distinct
`k`-blocks covering each `r`-set exactly `ℓ` times. Clique decomposition of the
complete graph is retained as the `r = 2`, index-one corollary.

This statement-only module imports Mathlib alone. Its definitions agree with
the library definitions, and `Solution.lean` proves both declarations.
-/

@[expose] public section
open Filter

namespace Hypergraph

/-- A simple block design: each `r`-set of vertices lies in exactly `ℓ` distinct
blocks, and every block has size `k`. -/
def IsDesign {α : Type*} (H : Hypergraph α) (r k ℓ : ℕ) : Prop :=
  (∀ e ∈ E(H), e.ncard = k) ∧
    ∀ s : Finset α, (s : Set α) ⊆ V(H) → s.card = r →
      {e : Set α | e ∈ E(H) ∧ (s : Set α) ⊆ e}.ncard = ℓ

end Hypergraph

namespace ExistenceOfDesigns.Uniform

/-- The necessary binomial conditions for a design of index `ℓ`. -/
def IsMultiplicityAdmissible (r k ℓ n : ℕ) : Prop :=
  ∀ i < r, (k - i).choose (r - i) ∣ ℓ * (n - i).choose (r - i)

end ExistenceOfDesigns.Uniform

namespace Hypergraph

/-- **The existence conjecture for combinatorial designs.** Every sufficiently
large admissible order admits a simple design of the prescribed parameters. -/
theorem eventually_exists_isDesign_of_admissible'
    (r k ℓ : ℕ) (hr : 2 ≤ r) (hrk : r < k) (hℓ : 0 < ℓ) :
    ∀ᶠ n : ℕ in atTop, ExistenceOfDesigns.Uniform.IsMultiplicityAdmissible r k ℓ n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsDesign r k ℓ :=
  sorry

end Hypergraph

namespace SimpleGraph

variable {α : Type*}

/-- `𝒞` is a family of cliques of size `k` of `G` and every edge of `G` lies in exactly one
member of `𝒞`. -/
def IsCliqueDecomposition (G : SimpleGraph α) (k : ℕ) (𝒞 : Set (Finset α)) : Prop :=
  (∀ s ∈ 𝒞, G.IsNClique k s) ∧ ∀ ⦃x y⦄, G.Adj x y → ∃! s, s ∈ 𝒞 ∧ x ∈ s ∧ y ∈ s

/-- **Clique-decomposition corollary.** Every sufficiently large complete graph
satisfying the degree and edge-count divisibility conditions decomposes into `k`-cliques. -/
theorem eventually_exists_isCliqueDecomposition_of_admissible' (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 :=
  sorry

end SimpleGraph
