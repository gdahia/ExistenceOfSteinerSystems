/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPhasePermutation
public import ExistenceOfDesigns.UniformRefinerPlacementBothRanks
public import ExistenceOfDesigns.UniformRefinerComponentBounds

/-! # Simultaneous degree and multiplicity bounds for a flatness phase -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
namespace PreparedFlatPhase
variable {r k i C K U C₀ D DL : ℕ} (F : PreparedFlatPhase α ι r k i C K U C₀ D DL)

lemma permuted_reserve_uniform
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) :
    ∀ e ∈ F.placement.centers.biUnion F.reserve,
      (F.permutedSupport σ e).card = r ∧ F.permutedSupport σ e ⊆ F.placement.V := by
  intro e he
  obtain ⟨S, hS, heS⟩ := mem_biUnion.mp he
  rw [F.permutedSupport_reserve σ hS heS]
  exact ⟨by simpa only [card_map] using (F.reserve_uniform S hS e heS).1,
    map_poolPermutation_subset (σ S) (sdiff_subset.trans F.placement.pool_subset)
      (F.reserve_uniform S hS e heS).2⟩

lemma permuted_reserve_fresh
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) :
    ∀ e ∈ F.placement.centers.biUnion F.reserve,
      (F.permutedSupport σ e ∩ (F.placement.Z \ F.placement.Y)).Nonempty := by
  intro e he
  obtain ⟨S, hS, heS⟩ := mem_biUnion.mp he
  rw [F.permutedSupport_reserve σ hS heS]
  exact map_poolPermutation_fresh _ _ (σ S) (F.reserve_fresh S hS e heS)

lemma permuted_reserve_bound
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) (s : Finset α) :
    labeledSubsetDegree (F.permutedSupport σ) (F.placement.centers.biUnion F.reserve) s ≤
      K * ∑ S ∈ F.placement.centers,
        ((F.placement.pieces S).filter (fun Q =>
          s ⊆ (S ∪ F.placement.root S Q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card :=
  component_reserve_degree_le _ _ _ _ _ _ _ F.reserve_private F.reserve_bound s

lemma permuted_family_bound
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) (s : Finset α) :
    refinementSubsetDegree (F.permutedSupport σ) (F.placement.centers.biUnion
      F.placement.pieces) s ≤
      ∑ S ∈ F.placement.centers,
        ((F.placement.pieces S).filter (fun Q =>
          s ⊆ (S ∪ F.placement.root S Q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card := by
  apply (component_family_degree_le F.placement.support F.placement.centers F.reserve
    (fun S => Equiv.Perm.ofSubtype (σ S)) F.placement.input
    (labeledLinkEdges F.placement.support F.placement.input) F.placement.pieces
    F.reserve_disjoint F.reserve_private (fun _ _ => filter_subset _ _) (F.input_fixed σ)
    (fun S hS => (F.local_refiner S hS).subset) s).trans
  apply sum_le_sum
  intro S hS
  apply le_of_eq
  congr 1
  exact filter_congr (fun Q hQ => by rw [F.root_eq S hS Q hQ])

/-- The same placement simultaneously controls reserve codegrees, reserve
support multiplicities, and both corresponding family incidences. -/
theorem exists_bounded_placement (c : ℝ) (hc : 0 < c) (hn : 0 < F.placement.V.card)
    (hW : c * F.placement.V.card ≤ ((F.placement.Z \ F.placement.Y).card : ℝ))
    (hWr : 2 * r ≤ (F.placement.Z \ F.placement.Y).card) :
    let μ : ℝ := ((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) / c)) ^ r
    let tail : ℝ := 2 * (max U 1 : ℕ) *
      (Real.log ((F.placement.V.card.choose (r - 1) + F.placement.V.card.choose r : ℕ) + 1) + 1)
    ∃ σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y),
      ∀ s ⊆ F.placement.V, s.card = r - 1 ∨ s.card = r →
      let bound : ℝ := (if s.card = r then (U : ℝ) else DL) +
        2 * (if s.card = r then μ / F.placement.V.card else μ) + tail
      (labeledSubsetDegree (F.permutedSupport σ) (F.placement.centers.biUnion F.reserve) s : ℝ) ≤
        K * bound ∧
      (refinementSubsetDegree (F.permutedSupport σ)
        (F.placement.centers.biUnion F.placement.pieces) s : ℝ) ≤ bound := by
  classical
  dsimp only
  obtain ⟨σ, hσ⟩ := F.placement.exists_global_placement_both_ranks C₀ F.old_upper c hc hn hW hWr
  refine ⟨σ, ?_⟩
  intro s hsV hs
  have hb := hσ s hsV hs
  have hR := F.permuted_reserve_bound σ s
  have hH := F.permuted_family_bound σ s
  have hR' : (labeledSubsetDegree (F.permutedSupport σ)
      (F.placement.centers.biUnion F.reserve) s : ℝ) ≤
      K * ∑ S ∈ F.placement.centers,
        (((F.placement.pieces S).filter (fun Q => s ⊆
          (S ∪ F.placement.root S Q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card : ℝ) := by
    exact_mod_cast hR
  have hH' : (refinementSubsetDegree (F.permutedSupport σ)
      (F.placement.centers.biUnion F.placement.pieces) s : ℝ) ≤
      ∑ S ∈ F.placement.centers,
        (((F.placement.pieces S).filter (fun Q => s ⊆
          (S ∪ F.placement.root S Q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card : ℝ) := by
    exact_mod_cast hH
  exact ⟨hR'.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)), hH'.trans hb⟩

end PreparedFlatPhase
end ExistenceOfDesigns.Uniform
