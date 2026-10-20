/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformColoredPartialCliqueEmbedding
public import ExistenceOfSteinerSystems.UniformColoredPartialCliqueBudget
public import ExistenceOfSteinerSystems.UniformColoredPartialCliqueInterface

/-! # Sparse placement for finitely colored groups of rooted partial cliques -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter

/-- Each color is embedded simultaneously, sharing one fresh set across the
bounded group of pieces incident to each request. -/
theorem has_colored_partialClique_placements (r N h C q : ℕ)
    (hr : 0 < r) (hN : 0 < N) (hC : 0 < C) :
    HasColoredPartialCliquePlacements r N h C q := by
  obtain ⟨K, L, _, hL, γ, hγ, hbudget⟩ :=
    exists_colored_partialClique_budget_constants r h N C q hr hN hC
  refine ⟨L^q, pow_pos hL q, γ, hγ, ?_⟩
  filter_upwards [hbudget] with n hn
  intro τ ι _ _ I J group root roots color F D hD hDsmall
    hF hFdegree hgroup hcolor hroot hsize hdegree
  have hbudget' : ∀ t ≤ q, L^t*D ≤ K*(L^t*D)+C ∧
      (r*2^(h+q*N))*(2*(L^t*D)+(2^(r-1)*(K*(L^t*D)+C))*(h+q*N+N))*
          (univ : Finset (Fin n)).card^(N-1)*(K*(L^t*D)) +
        C*(r*2^(h+q*N)*2^N)*(L^t*D)*(univ : Finset (Fin n)).card^N <
          ((univ : Finset (Fin n)).card-C*(h+q*N)).choose N*(K*(L^t*D)) := by
    intro t ht
    have hh := hn D hD hDsmall t ht
    exact ⟨hh.2.2.1, by simpa only [card_univ, Fintype.card_fin] using hh.2.1⟩
  obtain ⟨E⟩ := exists_colored_partialClique_placement_of_budget r N h C q K L D hr hL
    univ I J group root roots color F hF hFdegree hgroup hcolor hroot
    (fun _ _ => subset_univ _) hsize hdegree hbudget'
    (fun t ht => (hn D hD hDsmall t ht).2.2.2)
  exact ⟨E.fresh, E.workingRoots, fun j hj => ⟨E.fresh_card j hj, E.root_disjoint j hj⟩,
    E.avoids, E.disjoint, E.degree, E.roots_subset, E.shared, E.working_degree⟩

end SteinerSystems.Uniform
