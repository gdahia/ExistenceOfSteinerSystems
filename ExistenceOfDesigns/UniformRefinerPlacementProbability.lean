/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import PseudorandomLib.Bernstein

/-! # Simultaneous bounds for independent local placement choices -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Pseudorandom
variable {ι α τ : Type*} [Fintype ι] [Fintype α] [Fintype τ]
  [DecidableEq ι] [DecidableEq α]

/-- The number of independent coordinates whose selected values hit their bad sets. -/
def placementHits (bad : ι → Finset α) (ω : ι → α) : ℝ :=
  ∑ i, if ω i ∈ bad i then 1 else 0

omit [Fintype α] in
lemma placementHits_update (bad : ι → Finset α) (ω : ι → α) (i : ι) (a b : α) :
    placementHits bad (Function.update ω i a) -
      placementHits bad (Function.update ω i b) =
        (if a ∈ bad i then (1 : ℝ) else 0) - (if b ∈ bad i then 1 else 0) := by
  unfold placementHits
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Function.update_of_ne hji]
  · simp

omit [Fintype α] in
lemma placementHits_gap (bad : ι → Finset α) :
    CoordGap (placementHits bad) (fun _ => 1) := by
  intro i ω a b
  rw [placementHits_update]
  split_ifs <;> norm_num

omit [Fintype α] in
lemma placementHits_rare (bad : ι → Finset α) :
    CoordRare (placementHits bad) bad := by
  intro i ω a b ha hb
  have h := placementHits_update bad ω i a b
  simp only [ha, hb, ↓reduceIte, sub_self] at h
  exact sub_eq_zero.mp h

lemma placementHits_mean (P : ι → α → ℝ) (hP : IsPMF P) (bad : ι → Finset α) :
    pE P (placementHits bad) = ∑ i, ∑ a ∈ bad i, P i a := by
  unfold placementHits
  rw [pE_sum]
  apply sum_congr rfl
  intro i hi
  rw [pE_coord hP i (fun a => if a ∈ bad i then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  simp

/-- A one-sided Bernstein bound for a sum of independent indicators, with
any positive upper bound on its mean. -/
lemma placementHits_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (bad : ι → Finset α) (u : ℝ) (hu : 0 < u)
    (hmean : (∑ i, ∑ a ∈ bad i, P i a) ≤ u) :
    pProb P (fun ω => 2 * u ≤ placementHits bad ω) ≤ Real.exp (-u / 4) := by
  let q : ι → ℝ := fun i => ∑ a ∈ bad i, P i a
  have hq : 0 ≤ ∑ i, q i := sum_nonneg fun i _ => sum_nonneg fun a _ => hP.1 i a
  have htail := pE_upper_tail P hP (placementHits bad) (fun _ => 1) q bad
    1 (by norm_num) (by intros; norm_num) (placementHits_gap bad)
    (placementHits_rare bad) (fun _ => le_rfl) u hu
  simp only [one_pow, mul_one, one_mul] at htail
  have hsub := pProb_mono hP
    (S := fun ω => 2 * u ≤ placementHits bad ω)
    (T := fun ω => u ≤ placementHits bad ω - pE P (placementHits bad)) (by
      intro ω hω
      rw [placementHits_mean P hP]
      linarith)
  apply hsub.trans (htail.trans ?_)
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * ((∑ i, q i) + u) := by linarith
  have hqle : (∑ i, q i) ≤ u := hmean
  have hratio : u / 4 ≤ u ^ 2 / (2 * ((∑ i, q i) + u)) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  linarith

omit [DecidableEq ι] in
/-- Simultaneous indicator bounds for independent choices drawn from arbitrary
finite coordinate distributions. The resulting choice has positive probability. -/
theorem exists_placement_of_exponential_budget
    (P : ι → α → ℝ) (hP : IsPMF P)
    (bad : τ → ι → Finset α) (u : τ → ℝ) (hu : ∀ t, 0 < u t)
    (hmean : ∀ t, (∑ i, ∑ a ∈ bad t i, P i a) ≤ u t)
    (hbudget : (∑ t, Real.exp (-u t / 4)) < 1) :
    ∃ ω : ι → α, 0 < pw P ω ∧ ∀ t, placementHits (bad t) ω < 2 * u t := by
  classical
  have hbad : pProb P (fun ω => ∃ t, 2 * u t ≤ placementHits (bad t) ω) < 1 := by
    have h := pProb_exists_le hP univ
      (fun t ω => 2 * u t ≤ placementHits (bad t) ω)
    simp only [mem_univ, true_and] at h
    exact (h.trans (sum_le_sum fun t _ => placementHits_tail P hP
      (bad t) (u t) (hu t) (hmean t))).trans_lt hbudget
  obtain ⟨ω, hω, hgood⟩ := exists_of_pProb_lt_one hP hbad
  exact ⟨ω, hω, fun t => lt_of_not_ge (fun h => hgood ⟨t, h⟩)⟩

end ExistenceOfDesigns.Uniform
