/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.CliqueDecompositionDivisibility
public import ExistenceOfDesigns.SparseAbsorberExistence

/-!
# Wilson's theorem on clique decompositions

For each fixed $q \ge 2$, every sufficiently large complete graph decomposes into
$q$-cliques exactly when $q - 1$ divides $n - 1$ and $\binom q2$ divides $\binom n2$.
The sufficiency is the existence theorem for Steiner systems of strength two; the necessity
is a counting argument on the blocks.
-/

@[expose] public section

namespace SimpleGraph

open Filter

/-- **Wilson's theorem for clique decompositions.** For every fixed $q \ge 2$, all sufficiently
large complete graphs admit a decomposition into $q$-cliques exactly when the two divisibility
conditions hold. -/
theorem eventually_exists_isCliqueDecomposition_iff_dvd (q : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  have hsufficiency : ∀ᶠ n : ℕ in Filter.atTop,
      q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 →
        ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞 := by
    rcases Nat.lt_or_ge q 3 with hlt | hge
    · have hq2 : q = 2 := by omega
      subst q
      filter_upwards [] with n
      intro _
      exact ⟨_, isCliqueDecomposition_two _⟩
    · filter_upwards [ExistenceOfDesigns.eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible
          q hge (ExistenceOfDesigns.has_sparse_absorbers q hge)
          (ExistenceOfDesigns.has_robust_clique_packings q hge)] with n hn
      intro hdiv
      obtain ⟨H, hV, hH⟩ := hn hdiv.1 hdiv.2
      exact ⟨{s | (s : Set (Fin n)) ∈ H.edgeSet}, hH.isCliqueDecomposition hV⟩
  have hnecessity : ∀ᶠ n : ℕ in Filter.atTop,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) →
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
    filter_upwards [] with n
    intro hex
    obtain ⟨𝒞, h𝒞⟩ := hex
    exact ExistenceOfDesigns.isCliqueDecomposition_top_dvd hq h𝒞
  filter_upwards [hsufficiency, hnecessity] with n hs hn
  exact ⟨hn, hs⟩

end SimpleGraph
