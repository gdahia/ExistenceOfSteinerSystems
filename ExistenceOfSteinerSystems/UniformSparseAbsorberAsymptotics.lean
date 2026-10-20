/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformSparseAbsorberReduction
public import ExistenceOfSteinerSystems.UniformPartialCliqueExistence
public import ExistenceOfSteinerSystems.UniformProofObligations
public import Mathlib.Algebra.Order.Floor.Ring

/-! # From sparse bounded-piece refiners to sparse universal absorbers -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter

/-- Refiners with bounded pieces and arbitrarily small codegrees of both their
reserve and their family of vertex supports. -/
def HasSparseRefiners (r k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard r →
      HasCodegreeBound r X (ρ * n) →
      ∃ R : Finset (Finset (Fin n)), ∃ H : Finset (Finset (Finset (Fin n))),
        IsRefiner r k R X H ∧ Pseudorandom.IsUniform (X ∪ R) r ∧
        (∀ Q ∈ H, (Q.biUnion id).card ≤ C) ∧ HasCodegreeBound r R (δ * n) ∧
        ∀ s, s.card = r - 1 → ((H.filter (fun Q => s ⊆ Q.biUnion id)).card : ℝ) ≤ δ * n

/-- Embed finite absorbers in the partial cliques rooted at the refiner pieces. -/
theorem HasSparseRefiners.hasSparseAbsorbers {r k : ℕ} (hr : 0 < r)
    (href : HasSparseRefiners r k) (hfinite : HasFiniteAbsorbers r k) :
    HasSparseAbsorbers r k := by
  classical
  obtain ⟨C, hC⟩ := href
  obtain ⟨N, hN, hfinite⟩ := hfinite.absorber_of_partialCliques C
  obtain ⟨K, hK, ε₀, γ, hε₀, hγ, hembed⟩ := exists_partialClique_embedding_constants r C N hr hN
  intro ε hε
  let δ : ℝ := min (ε / (4 * ((K : ℝ) + 1))) (min (γ / 2) (ε₀ / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (half_pos hγ) (half_pos hε₀))
  have hδγ : δ ≤ γ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε₀ : δ ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδε : (1 + 2 * (K : ℝ)) * δ ≤ ε := by
    have hd : δ ≤ ε / (4 * ((K : ℝ) + 1)) := min_le_left _ _
    have hp : 0 < 4 * ((K : ℝ) + 1) := by positivity
    have hb := (le_div_iff₀ hp).mp hd
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  obtain ⟨ρ, hρ, href⟩ := hC δ hδ
  refine ⟨min ρ (ε₀ / 2), lt_min hρ (half_pos hε₀), ?_⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [href, hembed, hlim.eventually_ge_atTop (1 / δ)] with n hnref hnembed hnδ
  intro X hX hXdeg
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδn : 1 ≤ δ * n := by
    have hb := (div_le_iff₀ hδ).mp hnδ
    nlinarith
  obtain ⟨R, H, hR, hunif, hsize, hRdeg, hHdeg⟩ := hnref X hX
    (hXdeg.mono_bound (mul_le_mul_of_nonneg_right (min_le_left _ _) hnnonneg))
  let H' := H.erase ∅
  let D := ⌊δ * n⌋₊ + 1
  let F := ⌊ε₀ * n⌋₊
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDup : (D : ℝ) ≤ 2 * δ * n := by
    have hf := Nat.floor_le (show 0 ≤ δ * n by positivity)
    dsimp [D]
    push_cast
    nlinarith
  have hDγ : (D : ℝ) ≤ γ * n := hDup.trans (by nlinarith [mul_le_mul_of_nonneg_right hδγ hnnonneg])
  have hFε : (F : ℝ) ≤ ε₀ * n := Nat.floor_le (by positivity)
  have hFD : ∀ s, s.card = r - 1 → subsetDegree (X ∪ R) s ≤ F := by
    intro s hs
    apply Nat.le_floor
    have hsum := (hXdeg.union hRdeg) s hs
    have hc : min ρ (ε₀ / 2) * n + δ * n ≤ ε₀ * n := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right ρ (ε₀ / 2)) hnnonneg
      have h2 := mul_le_mul_of_nonneg_right hδε₀ hnnonneg
      nlinarith
    exact hsum.trans hc
  have hroots : ∀ Q ∈ H', r - 1 ≤ (Q.biUnion id).card ∧ (Q.biUnion id).card ≤ C := by
    intro Q hQ
    obtain ⟨hne, hQH⟩ := mem_erase.mp hQ
    obtain ⟨e, heQ⟩ := nonempty_iff_ne_empty.mpr hne
    have hc := hunif e (hR.subset Q hQH heQ)
    have hs : e.card ≤ (Q.biUnion id).card :=
      card_le_card (subset_biUnion_of_mem id heQ)
    exact ⟨by omega, hsize Q hQH⟩
  have hdegrees : ∀ s, s.card = r - 1 →
      (H'.filter (fun Q => s ⊆ Q.biUnion id)).card ≤ D := by
    intro s hs
    have hle := card_le_card (filter_subset_filter (fun Q => s ⊆ Q.biUnion id) (erase_subset ∅ H))
    have hb := Nat.le_floor (hHdeg s hs)
    dsimp [H', D]
    exact hle.trans (hb.trans (Nat.le_succ _))
  have hFsub : X ∪ R ⊆ univ.powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _, hunif e he⟩
  obtain ⟨fresh, hfresh, hprivate, hload⟩ := hnembed (Finset (Finset (Fin n))) H'
    (fun Q => Q.biUnion id) D F (X ∪ R) hDpos hDγ hFε hFsub hFD hroots hdegrees
  obtain ⟨A, hAE, hA, hdeg⟩ := hfinite n X R H' fresh hR.erase_empty hunif
    (fun Q hQ => hsize Q (mem_of_mem_erase hQ)) hfresh hprivate
  refine ⟨A, hAE, hA, ?_⟩
  intro s hs
  have ha : subsetDegree A s ≤ subsetDegree R s + K * D :=
    (hdeg s).trans (Nat.add_le_add_left (hload s hs) _)
  have ha' : (subsetDegree A s : ℝ) ≤ subsetDegree R s + (K : ℝ) * D := by exact_mod_cast ha
  have hmul := mul_le_mul_of_nonneg_left hDup (Nat.cast_nonneg (α := ℝ) K)
  have hεn := mul_le_mul_of_nonneg_right hδε hnnonneg
  nlinarith [hRdeg s hs]

end SteinerSystems.Uniform
