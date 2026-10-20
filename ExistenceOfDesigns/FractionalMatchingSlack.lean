/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.RegularityBoostWeighted

/-! # Matchings from nearly saturated fractional weights -/

@[expose] public section
namespace ExistenceOfDesigns
open Finset Pseudorandom

lemma weightedCopy_weight_pos {I : Type} {w : I → ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (i : WeightedCopies w Δ) : 0 < w i.1 := by
  have hfloor : 0 < ⌊Δ * w i.1⌋₊ := (Nat.zero_le i.2.val).trans_lt i.2.isLt
  exact (mul_pos_iff_of_pos_left hΔ).mp (Nat.pos_of_floor_pos hfloor)

/-- Fractional degrees with a uniform saturation deficit, small weighted codegrees and a polynomial
number of indices suffice for a matching with simultaneous local leftover bounds.
All numerical conditions are explicit. -/
theorem exists_matching_of_fractional_edges_slack
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : ℕ) (hr : 1 ≤ r) :
    ∃ Δ₀ : ℝ, ∀ Δ : ℝ, Δ₀ ≤ Δ →
    ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
      (L : I → Finset V) (w : I → ℝ) (D ζ : ℝ),
      (∀ i, (L i).card = r) →
      (∀ i, 0 ≤ w i) →
      (∀ v, (∑ i : I, if v ∈ L i then w i else 0) ≤ 1) →
      (∀ v u, v ≠ u →
        Δ * (∑ i : I, if v ∈ L i ∧ u ∈ L i then w i else 0) ≤ Δ ^ (1 - δ)) →
      Δ * (∑ i, w i) ≤ Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      ∀ (J : Type) [Fintype J] (S : J → Finset V),
      (∀ j, ∀ v ∈ S j, 1 - ζ ≤ (∑ i : I, if v ∈ L i then w i else 0)) →
      (∀ j, ∀ v ∈ S j, ((univ.filter (fun i => v ∈ L i)).card : ℝ) ≤ D) →
      (Fintype.card J : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      (∀ j, (r + 1 : ℝ) * Δ ^ (1 + δ) ≤ ((1 - ζ) * Δ - D) * (S j).card) →
      ∃ M ⊆ (univ.filter (fun i => 0 < w i)).image L, IsMatching M ∧
        ∀ j, ((S j \ M.biUnion id).card : ℝ) ≤
          (ζ + D / Δ + Δ ^ (-(δ / (50 * (r + 1) ^ 2)))) * (S j).card := by
  obtain ⟨Δ₀, hΔ₀⟩ := exists_matching_of_repeated_edges δ hδ0 hδ1 r hr
  refine ⟨max Δ₀ 1, ?_⟩
  intro Δ hΔ V I _ _ _ _ L w D ζ huni hw hdegree hcode hcard J _ S hnear hD hJ hmass
  have hΔpos : 0 < Δ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hΔ)
  let L' := weightedCopyLabel L w Δ
  have huni' : ∀ i, (L' i).card = r := fun i => huni i.1
  have hdegree' : ∀ v,
      ((univ.filter (fun i : WeightedCopies w Δ => v ∈ L' i)).card : ℝ) ≤ Δ := by
    intro v
    apply (weightedCopy_filter_upper L w hΔpos.le hw (v ∈ ·)).trans
    simpa using mul_le_mul_of_nonneg_left (hdegree v) hΔpos.le
  have hcode' : ∀ v u, v ≠ u →
      ((univ.filter (fun i : WeightedCopies w Δ => v ∈ L' i ∧ u ∈ L' i)).card : ℝ) ≤
        Δ ^ (1 - δ) := by
    intro v u hvu
    exact (weightedCopy_filter_upper L w hΔpos.le hw (fun Q => v ∈ Q ∧ u ∈ Q)).trans
      (hcode v u hvu)
  have hmin' : ∀ j, ∀ v ∈ S j, (1 - (ζ + D / Δ)) * Δ ≤
      ((univ.filter (fun i : WeightedCopies w Δ => v ∈ L' i)).card : ℝ) := by
    intro j v hv
    have h := weightedCopy_filter_lower L w Δ (v ∈ ·)
    have hscaled := mul_le_mul_of_nonneg_left (hnear j v hv) hΔpos.le
    have hi := hD j v hv
    have heq : (1 - (ζ + D / Δ)) * Δ = (1 - ζ) * Δ - D := by field_simp; ring
    rw [heq]
    linarith
  have hmass' : ∀ j, (r + 1 : ℝ) * Δ ^ (1 + δ) ≤
      (1 - (ζ + D / Δ)) * Δ * (S j).card := by
    intro j
    have heq : (1 - (ζ + D / Δ)) * Δ = (1 - ζ) * Δ - D := by field_simp; ring
    rw [heq]
    exact hmass j
  obtain ⟨M, hMsub, hM, hleave⟩ :=
    hΔ₀ Δ ((le_max_left _ _).trans hΔ) V (WeightedCopies w Δ) L'
      huni' hdegree' hcode'
      ((weightedCopies_card_upper w hΔpos.le hw).trans hcard)
      J S (ζ + D / Δ) hmin' hJ hmass'
  refine ⟨M, ?_, hM, hleave⟩
  intro Q hQ
  obtain ⟨i, _, rfl⟩ := mem_image.mp (hMsub hQ)
  exact mem_image.mpr ⟨i.1, mem_filter.mpr ⟨mem_univ _, weightedCopy_weight_pos hΔpos i⟩, rfl⟩


end ExistenceOfDesigns
