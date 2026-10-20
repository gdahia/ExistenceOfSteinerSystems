/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPlacementGeometry
public import ExistenceOfDesigns.UniformRefinerPlacement

/-! # Simultaneous placement in a shared pool with all old vertices fixed -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ ι τ : Type*} [DecidableEq α] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype τ]

omit [DecidableEq κ] in
omit [DecidableEq ι] in
theorem exists_pool_permutations_with_loads
    (W : Finset α) (s : τ → Finset α) (E : ι → Finset κ)
    (root : ι → κ → Finset α) (C B : ℕ)
    (hC : ∀ i q, q ∈ E i → (root i q).card ≤ C)
    (hW : W.Nonempty) (hs : ∀ t, 2 * ((s t).subtype (· ∈ W)).card ≤ W.card)
    (load : τ → ι → Equiv.Perm ↥W → ℕ) (hB : ∀ t i π, load t i π ≤ B)
    (hzero : ∀ t i π,
      ¬ (∃ q ∈ E i, s t ⊆ (root i q).map (Equiv.Perm.ofSubtype π).toEmbedding) →
        load t i π = 0)
    (u : τ → ℝ) (hu : ∀ t, 0 < u t)
    (hmean : ∀ t, (∑ i, (((E i).filter (fun q => s t \ W ⊆ root i q)).card : ℝ) *
      (2 * (C : ℝ) / W.card) ^ ((s t).subtype (· ∈ W)).card) ≤ u t)
    (hbudget : (∑ t, Real.exp (-u t / 4)) < 1) :
    ∃ σ : ι → Equiv.Perm ↥W, ∀ t,
      (∑ i, (load t i (σ i) : ℝ)) ≤ 2 * B * u t := by
  classical
  apply exists_permutation_placements_with_loads
    (fun t => (s t).subtype (· ∈ W))
    (fun t i => poolPlacementPatterns W (s t) (E i) (root i)) C B
    (fun t i => poolPlacementPatterns_size W (s t) (E i) (root i) C (hC i))
    (by simpa using card_pos.mpr hW) (by simpa using hs) load hB
    (fun t i π hn => hzero t i π (fun h => hn
      ((poolPlacementPatterns_hit_iff W (s t) (E i) (root i) π).mp h))) u hu
  · intro t
    apply le_trans _ (hmean t)
    apply sum_le_sum
    intro i hi
    simp only [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (poolPlacementPatterns_card_le W (s t) (E i) (root i)))
      (by positivity)
  · exact hbudget

omit [DecidableEq κ] in
omit [DecidableEq ι] in
/-- A logarithmic buffer makes the simultaneous probability budget automatic. -/
theorem exists_pool_permutations_with_logarithmic_loads
    (W : Finset α) (s : τ → Finset α) (E : ι → Finset κ)
    (root : ι → κ → Finset α) (C B : ℕ)
    (hC : ∀ i q, q ∈ E i → (root i q).card ≤ C)
    (hW : W.Nonempty) (hs : ∀ t, 2 * ((s t).subtype (· ∈ W)).card ≤ W.card)
    (load : τ → ι → Equiv.Perm ↥W → ℕ) (hB : ∀ t i π, load t i π ≤ B)
    (hzero : ∀ t i π,
      ¬ (∃ q ∈ E i, s t ⊆ (root i q).map (Equiv.Perm.ofSubtype π).toEmbedding) →
        load t i π = 0)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hmean : ∀ t, (∑ i, (((E i).filter (fun q => s t \ W ⊆ root i q)).card : ℝ) *
      (2 * (C : ℝ) / W.card) ^ ((s t).subtype (· ∈ W)).card) ≤ μ) :
    ∃ σ : ι → Equiv.Perm ↥W, ∀ t,
      (∑ i, (load t i (σ i) : ℝ)) ≤
        2 * B * (μ + 4 * Real.log (Fintype.card τ + 1) + 4) := by
  classical
  have hlog : 0 ≤ Real.log (Fintype.card τ + 1 : ℝ) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (Fintype.card τ); linarith)
  exact exists_pool_permutations_with_loads W s E root C B hC hW hs load hB hzero
    (fun _ => μ + 4 * Real.log (Fintype.card τ + 1) + 4)
    (fun _ => by linarith) (fun t => (hmean t).trans (by linarith))
    (placement_logarithmic_budget μ hμ)

end ExistenceOfDesigns.Uniform
