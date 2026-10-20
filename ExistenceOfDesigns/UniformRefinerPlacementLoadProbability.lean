/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import PseudorandomLib.FiniteProb

/-! # Concentration of bounded local loads using their actual expectations -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Pseudorandom
variable {ι α τ : Type*} [Fintype ι] [Fintype α] [Fintype τ]
  [DecidableEq ι] [DecidableEq α]

lemma exp_le_one_add_twice {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  apply (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
  nlinarith

omit [DecidableEq α] in
lemma bounded_load_mgf (P : ι → α → ℝ) (hP : IsPMF P)
    (load : ι → α → ℝ) (B : ℝ) (hB : 0 < B)
    (hload : ∀ i a, 0 ≤ load i a ∧ load i a ≤ B) :
    pE P (fun ω => Real.exp ((∑ i, load i (ω i)) / (2 * B))) ≤
      Real.exp ((∑ i, ∑ a, P i a * load i a) / B) := by
  have hcoord (i : ι) : (∑ a, P i a * Real.exp (load i a / (2 * B))) ≤
      Real.exp ((∑ a, P i a * load i a) / B) := by
    calc
      _ ≤ ∑ a, P i a * (1 + load i a / B) := by
        apply sum_le_sum
        intro a ha
        apply mul_le_mul_of_nonneg_left _ (hP.1 i a)
        have h := exp_le_one_add_twice (div_nonneg (hload i a).1 (by positivity))
          ((div_le_iff₀ (by positivity : 0 < 2 * B)).mpr (by linarith [(hload i a).2]))
        convert h using 1; field_simp
      _ = 1 + (∑ a, P i a * load i a) / B := by
        simp_rw [mul_add, mul_one, ← mul_div_assoc]
        rw [sum_add_distrib, hP.2 i, ← sum_div]
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp ((∑ a, P i a * load i a) / B)
  have heq : (fun ω : ι → α => Real.exp ((∑ i, load i (ω i)) / (2 * B))) =
      (fun ω => ∏ i, Real.exp (load i (ω i) / (2 * B))) := by
    funext ω
    rw [sum_div, Real.exp_sum]
  rw [heq, pE_prod (fun i a => Real.exp (load i a / (2 * B)))]
  calc
    _ ≤ ∏ i, Real.exp ((∑ a, P i a * load i a) / B) := by
      apply prod_le_prod₀
      · intro i hi
        exact sum_nonneg (fun a _ => mul_nonneg (hP.1 i a) (Real.exp_nonneg _))
      · intro i hi
        exact hcoord i
    _ = _ := by rw [← Real.exp_sum, ← sum_div]

omit [DecidableEq α] in
lemma bounded_load_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (load : ι → α → ℝ) (B : ℝ) (hB : 0 < B)
    (hload : ∀ i a, 0 ≤ load i a ∧ load i a ≤ B)
    (μ t : ℝ) (hmean : (∑ i, ∑ a, P i a * load i a) ≤ μ) :
    pProb P (fun ω => 2 * μ + 2 * B * t ≤ ∑ i, load i (ω i)) ≤ Real.exp (-t) := by
  have hevent (ω : ι → α) (hω : 2 * μ + 2 * B * t ≤ ∑ i, load i (ω i)) :
      Real.exp (μ / B + t) ≤ Real.exp ((∑ i, load i (ω i)) / (2 * B)) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0 < 2 * B)).mpr
    have heq : (μ / B + t) * (2 * B) = 2 * μ + 2 * B * t := by field_simp
    rwa [heq]
  apply (pProb_mono hP hevent).trans
  apply (pProb_ge_le_markov hP (fun _ => Real.exp_nonneg _) (Real.exp_pos _)).trans
  calc
    _ ≤ Real.exp ((∑ i, ∑ a, P i a * load i a) / B) / Real.exp (μ / B + t) :=
      div_le_div_of_nonneg_right (bounded_load_mgf P hP load B hB hload) (Real.exp_nonneg _)
    _ ≤ Real.exp (μ / B) / Real.exp (μ / B + t) := by
      apply div_le_div_of_nonneg_right _ (Real.exp_nonneg _)
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmean hB.le)
    _ = Real.exp (-t) := by rw [← Real.exp_sub]; congr 1; ring

omit [DecidableEq α] in
omit [DecidableEq ι] in
theorem exists_bounded_load_choice
    (P : ι → α → ℝ) (hP : IsPMF P)
    (load : τ → ι → α → ℝ) (B : ℝ) (hB : 0 < B)
    (hload : ∀ s i a, 0 ≤ load s i a ∧ load s i a ≤ B)
    (μ t : τ → ℝ)
    (hmean : ∀ s, (∑ i, ∑ a, P i a * load s i a) ≤ μ s)
    (hbudget : (∑ s, Real.exp (-t s)) < 1) :
    ∃ ω : ι → α, 0 < pw P ω ∧ ∀ s, (∑ i, load s i (ω i)) < 2 * μ s + 2 * B * t s := by
  classical
  have hbad : pProb P (fun ω => ∃ s, 2 * μ s + 2 * B * t s ≤ ∑ i, load s i (ω i)) < 1 := by
    have h := pProb_exists_le hP univ
      (fun s ω => 2 * μ s + 2 * B * t s ≤ ∑ i, load s i (ω i))
    simp only [mem_univ, true_and] at h
    exact (h.trans (sum_le_sum fun s _ => bounded_load_tail P hP (load s) B hB
      (hload s) (μ s) (t s) (hmean s))).trans_lt hbudget
  obtain ⟨ω, hω, hgood⟩ := exists_of_pProb_lt_one hP hbad
  exact ⟨ω, hω, fun s => lt_of_not_ge (fun h => hgood ⟨s, h⟩)⟩

end ExistenceOfDesigns.Uniform
