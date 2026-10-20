/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformGroupedPartialCliqueFamily

/-! # A quantitative interface for colored groups of partial cliques -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- Existence of bounded colored partial-clique placements in sufficiently large vertex sets. -/
def HasColoredPartialCliquePlacements (r N h C q : ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (τ ι : Type) [DecidableEq τ] [DecidableEq ι]
      (I : Finset τ) (J : Finset ι) (group : τ → Finset ι)
      (root : τ → Finset (Fin n)) (roots : ι → Finset (Fin n))
      (color : τ → Fin q) (F : Finset (Finset (Fin n))) (D : ℕ),
      0 < D → (D : ℝ) ≤ γ*n →
      F ⊆ univ.powersetCard r →
      (∀ s, s.card = r-1 → subsetDegree F s ≤ D) →
      (∀ j ∈ I, (group j).Nonempty ∧ (group j).card ≤ C ∧ group j ⊆ J) →
      (∀ j ∈ I, ∀ l ∈ I, j ≠ l → color j = color l → Disjoint (group j) (group l)) →
      (∀ j ∈ I, ∀ i ∈ group j, root j ⊆ roots i) →
      (∀ i ∈ J, r-1 ≤ (roots i).card ∧ (roots i).card ≤ h) →
      (∀ s, s.card = r-1 → (J.filter (fun i => s ⊆ roots i)).card ≤ D) →
      ∃ fresh : τ → Finset (Fin n), ∃ workingRoots : ι → Finset (Fin n),
        (∀ j ∈ I, (fresh j).card = N ∧ Disjoint (root j) (fresh j)) ∧
        (∀ j ∈ I, Disjoint (partialClique r (root j) (fresh j)) F) ∧
        (I : Set τ).PairwiseDisjoint (fun j => partialClique r (root j) (fresh j)) ∧
        (∀ s, s.card = r-1 →
          subsetDegree (I.biUnion (fun j => partialClique r (root j) (fresh j))) s ≤ K*D) ∧
        (∀ i ∈ J, roots i ⊆ workingRoots i) ∧
        (∀ j ∈ I, ∀ i ∈ group j, fresh j ⊆ workingRoots i) ∧
        (∀ s, s.card = r-1 → (J.filter (fun i => s ⊆ workingRoots i)).card ≤ K*D)

end ExistenceOfDesigns.Uniform
