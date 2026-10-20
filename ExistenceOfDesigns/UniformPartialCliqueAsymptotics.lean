/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRegularityBoost

/-! # Numerical budgets for simultaneous partial clique embeddings -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter

lemma partialClique_budget_real {A B C D F H K Q n P Pprev q : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hD : 0 < D) (hP : 0 < P)
    (hprev : 0 ≤ Pprev) (hpowers : n * Pprev = P) (hchoose : P ≤ K * q)
    (hload : 4 * K * Q ≤ C) (hbad : 4 * K * A * (F + B * (C * D) * H) ≤ n) :
    A * (F + B * (C * D) * H) * Pprev * (C * D) + Q * D * P < q * (C * D) := by
  have hq : 0 < q := by nlinarith
  have hfirst : 4 * K * (A * (F + B * (C * D) * H) * Pprev * (C * D)) ≤ P * (C * D) := by
    calc
      _ = (4 * K * A * (F + B * (C * D) * H)) * (Pprev * (C * D)) := by ring
      _ ≤ n * (Pprev * (C * D)) := mul_le_mul_of_nonneg_right hbad (by positivity)
      _ = P * (C * D) := by rw [← mul_assoc, hpowers]
  have hsecond : 4 * K * (Q * D * P) ≤ P * (C * D) := by
    calc
      _ = (4 * K * Q) * (D * P) := by ring
      _ ≤ C * (D * P) := mul_le_mul_of_nonneg_right hload (by positivity)
      _ = _ := by ring
  apply (mul_lt_mul_iff_right₀ (show 0 < 4 * K by positivity)).mp
  calc
    _ = 4 * K * (A * (F + B * (C * D) * H) * Pprev * (C * D)) + 4 * K * (Q * D * P) := by ring
    _ ≤ P * (C * D) + P * (C * D) := add_le_add hfirst hsecond
    _ ≤ (K * q) * (C * D) + (K * q) * (C * D) :=
      add_le_add (mul_le_mul_of_nonneg_right hchoose (by positivity))
        (mul_le_mul_of_nonneg_right hchoose (by positivity))
    _ < 4 * K * (q * (C * D)) := by nlinarith [mul_pos (mul_pos hK hq) (mul_pos hC hD)]

/-- Fixed constants make every simultaneous embedding budget hold eventually. -/
theorem exists_partialClique_budget_constants (r h N : ℕ) (hr : 0 < r) (hN : 0 < N) :
    ∃ C : ℕ, 0 < C ∧ ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ D F : ℕ, 0 < D → (D : ℝ) ≤ γ * n → (F : ℝ) ≤ ε * n →
        D ≤ C * D ∧
        (r * 2 ^ h) * (F + (2 ^ (r - 1) * (C * D)) * (h + N)) * n ^ (N - 1) * (C * D) +
          (r * 2 ^ h * 2 ^ N) * D * n ^ N < (n - h).choose N * (C * D) := by
  let A : ℕ := r * 2 ^ h
  let B : ℕ := 2 ^ (r - 1)
  let H : ℕ := h + N
  let K : ℕ := 2 ^ N * N.factorial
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
  filter_upwards [eventually_ge_atTop (2 * (N + h))] with n hn
  intro D F hD hDsmall hFsmall
  refine ⟨by nlinarith, ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : (n : ℝ) * (n : ℝ) ^ (N - 1) = (n : ℝ) ^ N := by
    rw [← pow_succ']; congr 1; omega
  have hchoose : (n : ℝ) ^ N ≤ (K : ℝ) * ((n - h).choose N : ℝ) := by
    simpa [K, Nat.cast_mul, Nat.cast_pow] using pow_le_scaled_shifted_choose h N n hn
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
