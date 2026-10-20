/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPlacementProbability

/-! # Choosing local placements from prescribed finite sets -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Pseudorandom
variable {ι α τ : Type*} [Fintype ι] [Fintype α] [Fintype τ]
  [DecidableEq ι] [DecidableEq α]

/-- The uniform probability mass on the allowed vertices for an index. -/
noncomputable def placementDistribution (Ω : ι → Finset α) (i : ι) (a : α) : ℝ :=
  if a ∈ Ω i then 1 / ((Ω i).card : ℝ) else 0

omit [Fintype ι] [DecidableEq ι] in
lemma placementDistribution_isPMF (Ω : ι → Finset α) (hΩ : ∀ i, (Ω i).Nonempty) :
    IsPMF (placementDistribution Ω) := by
  constructor
  · intro i a
    unfold placementDistribution
    split_ifs <;> positivity
  · intro i
    have hcard : ((Ω i).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_ne_zero.mpr (hΩ i))
    simp [placementDistribution, hcard]

omit [Fintype ι] [Fintype α] [DecidableEq ι] in
lemma placementDistribution_bad_mass (Ω : ι → Finset α) (bad : Finset α)
    (i : ι) (hbad : bad ⊆ Ω i) :
    (∑ a ∈ bad, placementDistribution Ω i a) =
      (bad.card : ℝ) / (Ω i).card := by
  calc
    _ = ∑ _a ∈ bad, (1 : ℝ) / (Ω i).card := by
      apply sum_congr rfl
      intro a ha
      simp [placementDistribution, hbad ha]
    _ = _ := by simp; ring

omit [DecidableEq ι] [Fintype α] in
/-- A finite product distribution selects one allowed local placement per
component while keeping every prescribed collision count below its threshold. -/
theorem exists_finite_placement_of_exponential_budget [Finite α]
    (Ω : ι → Finset α) (hΩ : ∀ i, (Ω i).Nonempty)
    (bad : τ → ι → Finset α) (hbad : ∀ t i, bad t i ⊆ Ω i)
    (u : τ → ℝ) (hu : ∀ t, 0 < u t)
    (hmean : ∀ t, (∑ i, ((bad t i).card : ℝ) / (Ω i).card) ≤ u t)
    (hbudget : (∑ t, Real.exp (-u t / 4)) < 1) :
    ∃ ω : ι → α, (∀ i, ω i ∈ Ω i) ∧
      ∀ t, (((univ : Finset ι).filter (fun i => ω i ∈ bad t i)).card : ℝ) < 2 * u t := by
  let := Fintype.ofFinite α
  classical
  have hP := placementDistribution_isPMF Ω hΩ
  obtain ⟨ω, hω, hgood⟩ := exists_placement_of_exponential_budget
    (placementDistribution Ω) hP bad u hu (by
      intro t
      simpa only [placementDistribution_bad_mass Ω _ _ (hbad t _)] using hmean t) hbudget
  refine ⟨ω, ?_, ?_⟩
  · intro i
    by_contra hi
    have hz : pw (placementDistribution Ω) ω = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [placementDistribution, hi]
    linarith
  · intro t
    have h := hgood t
    simpa only [placementHits, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using h

/-- A uniform logarithmic threshold makes the exponential union bound automatic. -/
lemma placement_logarithmic_budget (μ : ℝ) (hμ : 0 ≤ μ) :
    (∑ _t : τ, Real.exp (-(μ + 4 * Real.log (Fintype.card τ + 1) + 4) / 4)) < 1 := by
  have hcard : (0 : ℝ) < Fintype.card τ + 1 := by positivity
  have hexp : Real.exp (-(μ + 4 * Real.log (Fintype.card τ + 1) + 4) / 4) <
      1 / (Fintype.card τ + 1) := by
    calc
      _ < Real.exp (-Real.log (Fintype.card τ + 1)) := by
        apply Real.exp_lt_exp.mpr
        linarith
      _ = _ := by rw [Real.exp_neg, Real.exp_log hcard, one_div]
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ (Fintype.card τ : ℝ) * (1 / (Fintype.card τ + 1)) :=
      mul_le_mul_of_nonneg_left hexp.le (Nat.cast_nonneg _)
    _ < 1 := by
      rw [mul_one_div, div_lt_one hcard]
      linarith

omit [DecidableEq ι] [Fintype α] in
theorem exists_finite_placement_with_logarithmic_bound [Finite α]
    (Ω : ι → Finset α) (hΩ : ∀ i, (Ω i).Nonempty)
    (bad : τ → ι → Finset α) (hbad : ∀ t i, bad t i ⊆ Ω i)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hmean : ∀ t, (∑ i, ((bad t i).card : ℝ) / (Ω i).card) ≤ μ) :
    ∃ ω : ι → α, (∀ i, ω i ∈ Ω i) ∧
      ∀ t, (((univ : Finset ι).filter (fun i => ω i ∈ bad t i)).card : ℝ) <
        2 * (μ + 4 * Real.log (Fintype.card τ + 1) + 4) := by
  classical
  let := Fintype.ofFinite α
  have hlog : 0 ≤ Real.log (Fintype.card τ + 1 : ℝ) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (Fintype.card τ); linarith)
  exact exists_finite_placement_of_exponential_budget Ω hΩ bad hbad
    (fun _ => μ + 4 * Real.log (Fintype.card τ + 1) + 4)
    (fun _ => by linarith) (fun t => (hmean t).trans (by linarith))
    (placement_logarithmic_budget μ hμ)

end ExistenceOfDesigns.Uniform
