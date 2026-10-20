/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerLogBudget

/-! # Scalar logarithmic bounds for simultaneous placement at two ranks -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform

lemma binomial_log_le (a b n : ℕ) :
    Real.log ((n.choose a + n.choose b : ℕ) + 1) + 1 ≤
      (a + b + 3 : ℕ) * (1 + Real.log ((n : ℝ) + 1)) := by
  let d := a + b + 1
  have ha : n.choose a ≤ (n + 1) ^ d :=
    (Nat.choose_le_pow n a).trans
      ((Nat.pow_le_pow_left (Nat.le_succ n) a).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)))
  have hb : n.choose b ≤ (n + 1) ^ d :=
    (Nat.choose_le_pow n b).trans
      ((Nat.pow_le_pow_left (Nat.le_succ n) b).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)))
  have hp : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
  have hc : n.choose a + n.choose b + 1 ≤ 3 * (n + 1) ^ d := by omega
  have hc' : ((n.choose a + n.choose b : ℕ) : ℝ) + 1 ≤
      3 * ((n : ℝ) + 1) ^ d := by exact_mod_cast hc
  have hl := Real.log_le_log (show (0 : ℝ) < (n.choose a + n.choose b : ℕ) + 1 by positivity) hc'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  have h3 : Real.log 3 ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  dsimp [d] at hl
  push_cast at hl ⊢
  nlinarith

lemma refinerLogBudget_mul_log_le (C L n : ℕ) :
    (refinerLogBudget C L n : ℝ) * (1 + Real.log ((n : ℝ) + 1)) ≤
      refinerLogBudget (2 * C) (L + 1) n := by
  let x := 1 + Real.log ((n : ℝ) + 1)
  have hx : 1 ≤ x := by
    have hh := Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith)
    dsimp [x]
    linarith
  have hceil : (⌈x ^ L⌉₊ : ℝ) ≤ 2 * x ^ L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ x ^ L by positivity)
    have hp := one_le_pow₀ hx (n := L)
    linarith
  change (C * ⌈x ^ L⌉₊ : ℕ) * x ≤ ((2 * C) * ⌈x ^ (L + 1)⌉₊ : ℕ)
  push_cast
  calc
    _ ≤ (C : ℝ) * (2 * x ^ L) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg C))
        (by positivity)
    _ = (2 * (C : ℝ)) * x ^ (L + 1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

lemma refinerLogBudget_mul_binomial_log_le (C L a b n : ℕ) :
    (refinerLogBudget C L n : ℝ) *
      (Real.log ((n.choose a + n.choose b : ℕ) + 1) + 1) ≤
      refinerLogBudget (2 * C * (a + b + 3)) (L + 1) n := by
  have h1 := mul_le_mul_of_nonneg_left (binomial_log_le a b n)
    (Nat.cast_nonneg (refinerLogBudget C L n))
  have h2 := mul_le_mul_of_nonneg_left (refinerLogBudget_mul_log_le C L n)
    (Nat.cast_nonneg (a + b + 3))
  have heq : refinerLogBudget (2 * C * (a + b + 3)) (L + 1) n =
      (a + b + 3) * refinerLogBudget (2 * C) (L + 1) n := by
    unfold refinerLogBudget
    ring
  rw [heq, Nat.cast_mul]
  nlinarith

lemma max_scaled_refinerLogBudget_le (B C L n z U : ℕ)
    (hz : z ≤ n) (hU : U ≤ B * refinerLogBudget C L z) :
    max U 1 ≤ refinerLogBudget (B * C + 1) L n := by
  apply max_le
  · calc
      U ≤ B * refinerLogBudget C L z := hU
      _ ≤ B * refinerLogBudget C L n :=
        Nat.mul_le_mul_left B (refinerLogBudget_mono C L hz)
      _ = refinerLogBudget (B * C) L n := by unfold refinerLogBudget; ring
      _ ≤ _ := refinerLogBudget_mono_constant (by omega) L n
  · exact (refinerLogBudget_ge 1 L n).trans
      (refinerLogBudget_mono_constant (by omega) L n)

/-- A fixed constant and the concentration tail cost only one logarithmic power. -/
theorem exists_refinerLogBudget_placement_bound (B C L a b : ℕ) (A : ℝ) :
    ∃ K : ℕ, ∀ n z U : ℕ, z ≤ n → U ≤ B * refinerLogBudget C L z →
      (U : ℝ) + A + 2 * (max U 1 : ℕ) *
        (Real.log ((n.choose a + n.choose b : ℕ) + 1) + 1) ≤
      refinerLogBudget K (L + 1) n := by
  let D := B * C + 1
  let E := 2 * D * (a + b + 3)
  refine ⟨D + ⌈A⌉₊ + 2 * E, ?_⟩
  intro n z U hz hU
  have hmax := max_scaled_refinerLogBudget_le B C L n z U hz hU
  have hU' : U ≤ refinerLogBudget D (L + 1) n :=
    ((le_max_left U 1).trans hmax).trans (refinerLogBudget_mono_exponent D n (by omega))
  have hA : A ≤ (refinerLogBudget ⌈A⌉₊ (L + 1) n : ℝ) :=
    (Nat.le_ceil A).trans (Nat.cast_le.mpr (refinerLogBudget_ge _ _ _))
  have htail0 : 0 ≤ Real.log ((n.choose a + n.choose b : ℕ) + 1) + 1 := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ (n.choose a + n.choose b : ℕ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) (n.choose a + n.choose b)
      linarith)
    linarith
  have htail := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmax) htail0).trans
    (refinerLogBudget_mul_binomial_log_le D L a b n)
  have heq : refinerLogBudget (D + ⌈A⌉₊ + 2 * E) (L + 1) n =
      refinerLogBudget D (L + 1) n + refinerLogBudget ⌈A⌉₊ (L + 1) n +
        2 * refinerLogBudget E (L + 1) n := by
    unfold refinerLogBudget
    ring
  rw [heq]
  push_cast
  have hu : (U : ℝ) ≤ refinerLogBudget D (L + 1) n := Nat.cast_le.mpr hU'
  change _ ≤ _ + _ + 2 * (refinerLogBudget E (L + 1) n : ℝ)
  change _ ≤ (refinerLogBudget E (L + 1) n : ℝ) at htail
  push_cast at htail
  linarith

end ExistenceOfDesigns.Uniform
