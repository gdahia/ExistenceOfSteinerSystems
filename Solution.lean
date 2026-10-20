/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.DesignCorollaries

/-!
# Proof of the existence conjecture and its clique-decomposition corollary

The main theorem is supplied by `DesignExistence.lean`. `DesignCorollaries.lean`
specializes it to strength two and index one, then converts the resulting
Steiner system into a clique decomposition. Both statements match `Challenge.lean`.
-/

@[expose] public section
open Filter

namespace Hypergraph

/-- **The existence conjecture for combinatorial designs.** Every sufficiently
large admissible order admits a simple design of the prescribed parameters. -/
theorem eventually_exists_isDesign_of_admissible'
    (r k ℓ : ℕ) (hr : 2 ≤ r) (hrk : r < k) (hℓ : 0 < ℓ) :
    ∀ᶠ n : ℕ in atTop, SteinerSystems.Uniform.IsMultiplicityAdmissible r k ℓ n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsDesign r k ℓ :=
  eventually_exists_isDesign_of_admissible r k ℓ hr hrk hℓ

end Hypergraph

namespace SimpleGraph

/-- **Clique-decomposition corollary.** Every sufficiently large complete graph
satisfying the degree and edge-count divisibility conditions decomposes into `k`-cliques. -/
theorem eventually_exists_isCliqueDecomposition_of_admissible' (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 :=
  eventually_exists_isCliqueDecomposition_of_designs k

end SimpleGraph
