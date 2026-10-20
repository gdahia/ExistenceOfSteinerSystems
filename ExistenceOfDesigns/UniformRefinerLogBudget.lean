/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerOmniBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Logarithmic budgets absorb the depth of refinement iteration -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform

lemma refinerLogBudget_mono (C L : ℕ) : Monotone (refinerLogBudget C L) := by
  intro n m hnm
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  unfold refinerLogBudget
  apply Nat.mul_le_mul_left
  apply Nat.ceil_mono
  have hl : Real.log ((n : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  exact pow_le_pow_left₀ (by linarith)
    (show 1 + Real.log ((n : ℝ) + 1) ≤ 1 + Real.log ((m : ℝ) + 1) by linarith) L

lemma refinerLogBudget_ge (C L n : ℕ) : C ≤ refinerLogBudget C L n := by
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hp : 1 ≤ (1 + Real.log ((n : ℝ) + 1)) ^ L :=
    one_le_pow₀ (by linarith)
  have hceil : 1 ≤ ⌈(1 + Real.log ((n : ℝ) + 1)) ^ L⌉₊ :=
    Nat.one_le_ceil_iff.mpr (by linarith)
  simpa only [Nat.mul_one, refinerLogBudget] using (Nat.mul_le_mul_left C hceil)

lemma refinerLogBudget_mono_constant {C D : ℕ} (hCD : C ≤ D) (L n : ℕ) :
    refinerLogBudget C L n ≤ refinerLogBudget D L n :=
  Nat.mul_le_mul_right _ hCD

lemma refinerLogBudget_add (C D L n : ℕ) :
    refinerLogBudget (C + D) L n = refinerLogBudget C L n + refinerLogBudget D L n := by
  unfold refinerLogBudget
  exact Nat.add_mul _ _ _

lemma refinerLogBudget_mono_exponent (C n : ℕ) {L K : ℕ} (hLK : L ≤ K) :
    refinerLogBudget C L n ≤ refinerLogBudget C K n := by
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  apply Nat.mul_le_mul_left
  exact Nat.ceil_mono (pow_le_pow_right₀ (by linarith) hLK)

/-- Multiplying by the number of halving stages costs one logarithmic power. -/
theorem exists_refinerLogBudget_iteration (C L : ℕ) :
    ∃ D : ℕ, ∀ n, refinerLogBudget C L n * (Nat.log 2 n + 1) ≤
      refinerLogBudget D (L + 1) n := by
  let K := ⌈1 + 1 / Real.log 2⌉₊
  refine ⟨2 * C * K, ?_⟩
  intro n
  let x := 1 + Real.log ((n : ℝ) + 1)
  have hln : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := by linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log n ≤ Real.log ((n : ℝ) + 1) := by
    by_cases hn : n = 0
    · subst n; simp
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (by linarith)
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 :=
    (Real.natLog_le_logb n 2).trans (div_le_div_of_nonneg_right hlog_le htwo.le)
  have hK : 1 + 1 / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hlog : (Nat.log 2 n : ℝ) + 1 ≤ (K : ℝ) * x := by
    have hKx := mul_le_mul_of_nonneg_right hK hx0
    dsimp [x] at hKx ⊢
    simp only [div_eq_mul_inv] at hnatlog hKx
    nlinarith [inv_pos.mpr htwo]
  have hpow : 1 ≤ x ^ L := one_le_pow₀ hx
  have hceil : (⌈x ^ L⌉₊ : ℝ) ≤ 2 * x ^ L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ x ^ L by positivity)
    linarith
  have hprod : (⌈x ^ L⌉₊ : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
      (2 * x ^ L) * ((K : ℝ) * x) :=
    mul_le_mul hceil hlog (by positivity) (by positivity)
  have hbound : (C : ℝ) * (⌈x ^ L⌉₊ : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
      (2 * C * K : ℝ) * (⌈x ^ (L + 1)⌉₊ : ℝ) := by
    calc
      _ = (C : ℝ) * ((⌈x ^ L⌉₊ : ℝ) * ((Nat.log 2 n : ℝ) + 1)) := by ring
      _ ≤ (C : ℝ) * ((2 * x ^ L) * ((K : ℝ) * x)) :=
        mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = (2 * C * K : ℝ) * x ^ (L + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  change C * ⌈x ^ L⌉₊ * (Nat.log 2 n + 1) ≤ (2 * C * K) * ⌈x ^ (L + 1)⌉₊
  exact_mod_cast hbound

end ExistenceOfDesigns.Uniform
