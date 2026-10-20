/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementChoice
public import ExistenceOfDesigns.UniformRefinerPlacementBounds

/-! # Simultaneous placement of whole local refiners by permutations

Each component receives a single permutation of the shared fresh pool. All
its pieces move together. Pattern families encode the pieces compatible with
the fixed old vertices of each constraint.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {ι β τ : Type*} [Fintype ι] [Fintype β] [Fintype τ]
  [DecidableEq ι] [DecidableEq β]

omit [DecidableEq ι] in
theorem exists_permutation_placements
    (s : τ → Finset β) (H : τ → ι → Finset (Finset β))
    (C : ℕ) (hC : ∀ t i, ∀ b ∈ H t i, b.card ≤ C)
    (hN : 0 < Fintype.card β) (hs : ∀ t, 2 * (s t).card ≤ Fintype.card β)
    (u : τ → ℝ) (hu : ∀ t, 0 < u t)
    (hmean : ∀ t, (∑ i, ((H t i).card : ℝ) *
      (2 * (C : ℝ) / Fintype.card β) ^ (s t).card) ≤ u t)
    (hbudget : (∑ t, Real.exp (-u t / 4)) < 1) :
    ∃ σ : ι → Equiv.Perm β, ∀ t,
      (((univ : Finset ι).filter
        (fun i => ∃ b ∈ H t i, s t ⊆ b.map (σ i).toEmbedding)).card : ℝ) < 2 * u t := by
  classical
  let bad : τ → ι → Finset (Equiv.Perm β) :=
    fun t i => univ.filter (fun π => ∃ b ∈ H t i, s t ⊆ b.map π.toEmbedding)
  obtain ⟨σ, hσ, hgood⟩ := exists_finite_placement_of_exponential_budget
    (fun _ : ι => (univ : Finset (Equiv.Perm β)))
    (fun _ => ⟨Equiv.refl β, mem_univ _⟩) bad
    (fun _ _ => subset_univ _) u hu (by
      intro t
      apply le_trans _ (hmean t)
      apply sum_le_sum
      intro i hi
      simpa only [bad, card_univ] using
        perm_pattern_probability_le_power (s t) (H t i) C (hC t i) hN (hs t)) hbudget
  refine ⟨σ, ?_⟩
  intro t
  simpa only [bad, mem_filter, mem_univ, true_and] using hgood t

omit [Fintype β] [DecidableEq ι] in
/-- Uniformly bounded local loads are at most the bound times the number
of components whose patterns meet a constraint. -/
lemma sum_local_load_le_hit_count
    (s : Finset β) (H : ι → Finset (Finset β)) (σ : ι → Equiv.Perm β)
    (load : ι → ℕ) (B : ℕ) (hB : ∀ i, load i ≤ B)
    (hzero : ∀ i, ¬ (∃ b ∈ H i, s ⊆ b.map (σ i).toEmbedding) → load i = 0) :
    (∑ i, load i) ≤ B * ((univ : Finset ι).filter
      (fun i => ∃ b ∈ H i, s ⊆ b.map (σ i).toEmbedding)).card := by
  classical
  calc
    _ ≤ ∑ i, if ∃ b ∈ H i, s ⊆ b.map (σ i).toEmbedding then B else 0 := by
      apply sum_le_sum
      intro i hi
      split_ifs with h
      · exact hB i
      · rw [hzero i h]
    _ = _ := by rw [← sum_filter, sum_const]; simp [Nat.mul_comm]

omit [DecidableEq ι] [DecidableEq β] in
/-- A single choice of whole-component permutations controls every local
family or remainder load with the same pattern witnesses. -/
theorem exists_permutation_placements_with_loads
    (s : τ → Finset β) (H : τ → ι → Finset (Finset β))
    (C B : ℕ) (hC : ∀ t i, ∀ b ∈ H t i, b.card ≤ C)
    (hN : 0 < Fintype.card β) (hs : ∀ t, 2 * (s t).card ≤ Fintype.card β)
    (load : τ → ι → Equiv.Perm β → ℕ) (hB : ∀ t i π, load t i π ≤ B)
    (hzero : ∀ t i π,
      ¬ (∃ b ∈ H t i, s t ⊆ b.map π.toEmbedding) → load t i π = 0)
    (u : τ → ℝ) (hu : ∀ t, 0 < u t)
    (hmean : ∀ t, (∑ i, ((H t i).card : ℝ) *
      (2 * (C : ℝ) / Fintype.card β) ^ (s t).card) ≤ u t)
    (hbudget : (∑ t, Real.exp (-u t / 4)) < 1) :
    ∃ σ : ι → Equiv.Perm β, ∀ t,
      (∑ i, (load t i (σ i) : ℝ)) ≤ 2 * B * u t := by
  classical
  obtain ⟨σ, hσ⟩ := exists_permutation_placements s H C hC hN hs u hu hmean hbudget
  refine ⟨σ, ?_⟩
  intro t
  have hload := sum_local_load_le_hit_count (s t) (H t) σ (fun i => load t i (σ i))
    B (fun i => hB t i (σ i)) (fun i => hzero t i (σ i))
  have hload' :
      (∑ i, (load t i (σ i) : ℝ)) ≤ B *
        (((univ : Finset ι).filter
          (fun i => ∃ b ∈ H t i, s t ⊆ b.map (σ i).toEmbedding)).card : ℝ) := by
    exact_mod_cast hload
  calc
    _ ≤ _ := hload'
    _ ≤ (B : ℝ) * (2 * u t) :=
      mul_le_mul_of_nonneg_left (hσ t).le (Nat.cast_nonneg _)
    _ = _ := by ring

end ExistenceOfDesigns.Uniform
