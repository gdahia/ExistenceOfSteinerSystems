/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformPartialCliqueAsymptotics

/-! # Numerical budgets for embeddings inside a large fresh pool -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter

lemma pow_le_scaled_pool_fraction_choose (h N n m b : ℕ) (hb : 0 < b) (hn : (2 * b) * (N + h) ≤ n)
    (hpool : n ≤ b * m) :
    (n : ℝ) ^ N ≤ ((2 * b : ℕ) : ℝ) ^ N * (N.factorial : ℝ) * ((m - h).choose N : ℝ) := by
  have hs : n ≤ (2 * b) * (m - h + 1 - N) := by
    have hm : 2 * (N + h) ≤ m := by nlinarith
    have ht : m ≤ 2 * (m - h + 1 - N) := by omega
    nlinarith
  have hsc : (n : ℝ) ≤ ((2 * b : ℕ) : ℝ) * ((m - h + 1 - N : ℕ) : ℝ) := by exact_mod_cast hs
  have hc := Nat.pow_le_choose (α := ℝ) N (m - h)
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hc' := (div_le_iff₀ hfac).mp hc
  calc
    _ ≤ (((2 * b : ℕ) : ℝ) * ((m - h + 1 - N : ℕ) : ℝ)) ^ N := pow_le_pow_left₀ (by positivity)
        hsc N
    _ = ((2 * b : ℕ) : ℝ) ^ N * ((m - h + 1 - N : ℕ) : ℝ) ^ N := mul_pow _ _ _
    _ ≤ ((2 * b : ℕ) : ℝ) ^ N * (((m - h).choose N : ℝ) * (N.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = _ := by ring

/-- Fixed constants make every simultaneous embedding budget hold eventually. -/
theorem exists_partialClique_pool_fraction_budget_constants (r h N : ℕ) (hr : 0 < r) (hN : 0 < N)
    (b : ℕ) (hb : 0 < b) :
    ∃ C : ℕ, 0 < C ∧ ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, n ≤ b * m → ∀ D F : ℕ, 0 < D → (D : ℝ) ≤ γ * n → (F : ℝ) ≤ ε * n →
        D ≤ C * D ∧
        (r * 2 ^ h) * (F + (2 ^ (r - 1) * (C * D)) * (h + N)) * n ^ (N - 1) * (C * D) +
          (r * 2 ^ h * 2 ^ N) * D * n ^ N < (m - h).choose N * (C * D) := by
  let A : ℕ := r * 2 ^ h
  let B : ℕ := 2 ^ (r - 1)
  let H : ℕ := h + N
  let K : ℕ := (2 * b) ^ N * N.factorial
  let Q : ℕ := r * 2 ^ h * 2 ^ N
  let C : ℕ := 4 * K * Q
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hH : 0 < H := by dsimp [H]; omega
  have hK : 0 < K := by dsimp [K]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  let ε : ℝ := 1/(8 * K * A)
  let γ : ℝ := 1/(8 * K * A * B * C * H)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨C, hC, ε, γ, hε, hγ, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 * b) * (N + h))] with n hn
  intro m hpool D F hD hDsmall hFsmall
  refine ⟨by nlinarith, ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (2 * b) * (N
      + h)) hn : 0 < n)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : (n : ℝ) * (n : ℝ) ^ (N - 1) = (n : ℝ) ^ N := by
    rw [← pow_succ']; congr 1; omega
  have hchoose : (n : ℝ) ^ N ≤ (K : ℝ) * ((m - h).choose N : ℝ) := by
    simpa [K, Nat.cast_mul, Nat.cast_pow] using pow_le_scaled_pool_fraction_choose h N n m b hb
        hn hpool
  have hload : (4 : ℝ) * K * Q ≤ C := by
    exact_mod_cast (show 4 * K * Q ≤ C from le_rfl)
  have hF : (8 : ℝ) * K * A * F ≤ n := by
    calc
      _ ≤ (8 : ℝ) * K * A * (ε * n) :=
        mul_le_mul_of_nonneg_left hFsmall (by positivity)
      _ = _ := by dsimp [ε]; field_simp
  have hD' : (8 : ℝ) * K * A * B * C * H * D ≤ n := by
    calc
      _ ≤ (8 : ℝ) * K * A * B * C * H * (γ * n) :=
        mul_le_mul_of_nonneg_left hDsmall (by positivity)
      _ = _ := by dsimp [γ]; field_simp
  have hbad : (4 : ℝ) * K * A * ((F : ℝ) + B * (C * D) * H) ≤ n := by nlinarith
  have hresult := partialClique_budget_real hKr hCr hDr
    (pow_pos hnR N) (pow_nonneg hnR.le (N - 1)) hpow hchoose hload hbad
  dsimp [A, B, H, Q] at hresult
  exact_mod_cast hresult

end ExistenceOfDesigns.Uniform
