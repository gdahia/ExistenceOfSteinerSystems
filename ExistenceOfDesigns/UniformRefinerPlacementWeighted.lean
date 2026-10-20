/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementLoadMean
public import ExistenceOfDesigns.UniformRefinerPlacementChoice
public import ExistenceOfDesigns.UniformRefinerPlacementLoadProbability

/-! # Simultaneous placement using expected total loads -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Pseudorandom
variable {α κ ι τ : Type*} [DecidableEq α] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype τ]

lemma placement_log_budget :
    (∑ _s : τ, Real.exp (-(Real.log (Fintype.card τ + 1) + 1))) < 1 := by
  have h := placement_logarithmic_budget (τ := τ) 0 (by norm_num)
  convert h using 1
  apply sum_congr rfl
  intro s hs
  congr 1
  ring

omit [DecidableEq ι] in
theorem exists_uniform_bounded_load_choice {β : Type*} [Fintype β] [Nonempty β]
    (load : τ → ι → β → ℕ) (B : ℕ) (hload : ∀ s i a, load s i a ≤ B)
    (μ : τ → ℝ)
    (hmean : ∀ s, (∑ i, (∑ a, (load s i a : ℝ)) / Fintype.card β) ≤ μ s) :
    ∃ ω : ι → β, ∀ s, (∑ i, (load s i (ω i) : ℝ)) <
      2 * μ s + 2 * (max B 1 : ℕ) * (Real.log (Fintype.card τ + 1) + 1) := by
  classical
  let P := placementDistribution (fun _ : ι => (univ : Finset β))
  have hP : IsPMF P := placementDistribution_isPMF _ (fun _ => univ_nonempty)
  obtain ⟨ω, hω, hgood⟩ := exists_bounded_load_choice P hP
    (fun s i a => (load s i a : ℝ)) ((max B 1 : ℕ) : ℝ) (by exact_mod_cast (lt_of_lt_of_le
      Nat.zero_lt_one (le_max_right B 1)))
    (fun s i a => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((hload s i a).trans (le_max_left _ _))⟩)
    μ (fun _ => Real.log (Fintype.card τ + 1) + 1) (fun s => by
      apply le_trans _ (hmean s)
      apply sum_le_sum
      intro i hi
      simp only [P, placementDistribution, mem_univ, ↓reduceIte, card_univ, one_div]
      rw [← mul_sum]
      exact le_of_eq (by rw [div_eq_mul_inv, mul_comm])) placement_log_budget
  exact ⟨ω, hgood⟩

omit [DecidableEq κ] in
omit [DecidableEq ι] in
theorem exists_pool_permutations_with_expected_loads
    (W : Finset α) (s : τ → Finset α) (E : ι → Finset κ)
    (root : ι → κ → Finset α) (K B : ℕ)
    (hK : ∀ i q, q ∈ E i → (root i q).card ≤ K)
    (hW : W.Nonempty) (hs : ∀ t, 2 * ((s t).subtype (· ∈ W)).card ≤ W.card)
    (hB : ∀ t i (π : Equiv.Perm ↥W),
      ((E i).filter (fun q => s t ⊆ (root i q).map (Equiv.Perm.ofSubtype π).toEmbedding)).card ≤ B)
    (μ : τ → ℝ)
    (hmean : ∀ t, (∑ i, (((E i).filter (fun q => s t \ W ⊆ root i q)).card : ℝ) *
      (2 * (K : ℝ) / W.card) ^ ((s t).subtype (· ∈ W)).card) ≤ μ t) :
    ∃ σ : ι → Equiv.Perm ↥W, ∀ t,
      (∑ i, (((E i).filter (fun q =>
        s t ⊆ (root i q).map (Equiv.Perm.ofSubtype (σ i)).toEmbedding)).card : ℝ)) <
      2 * μ t + 2 * (max B 1 : ℕ) * (Real.log (Fintype.card τ + 1) + 1) := by
  classical
  apply exists_uniform_bounded_load_choice _ B hB μ
  intro t
  apply le_trans _ (hmean t)
  apply sum_le_sum
  intro i hi
  exact pool_permutation_load_mean_le W (s t) (E i) (root i) K (hK i) hW (hs t)

end ExistenceOfDesigns.Uniform
