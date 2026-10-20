/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformPartialCliquePoolFractionBudget

/-! # Sparse numerical budgets for grouped partial-clique placement -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter

/-- A linear threshold absorbs the bounded jumps from assigning one fresh set
to a group of at most `C` roots. -/
theorem exists_grouped_partialClique_budget_constants (r h N C b : ℕ)
    (hr : 0 < r) (hN : 0 < N) (hC : 0 < C) (hb : 0 < b) :
    ∃ K : ℕ, 0 < K ∧ ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, n ≤ b * m → ∀ D F : ℕ, 0 < D → (D : ℝ) ≤ γ * n →
        (F : ℝ) ≤ ε * n → D ≤ K * D + C ∧
        (r * 2^h) * (F + (2^(r-1) * (K * D + C)) * (h+N)) * n^(N-1) * (K*D) +
          C * (r * 2^h * 2^N) * D * n^N < (m - C*h).choose N * (K*D) := by
  let A : ℕ := r * 2^h
  let B : ℕ := 2^(r-1)
  let H : ℕ := h + N
  let J : ℕ := (2*b)^N * N.factorial
  let Q : ℕ := C * (r * 2^h * 2^N)
  let K : ℕ := 4 * J * Q + C
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hH : 0 < H := by dsimp [H]; omega
  have hJ : 0 < J := by dsimp [J]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  let ε : ℝ := 1 / (8 * J * A)
  let γ : ℝ := 1 / (16 * J * A * B * K * H)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨K, hK, ε, γ, hε, hγ, ?_⟩
  filter_upwards [eventually_ge_atTop ((2*b) * (N+C*h))] with n hn
  intro m hpool D F hD hDsmall hFsmall
  have hCD : C ≤ K * D := by
    have hCK : C ≤ K := by dsimp [K]; omega
    exact hCK.trans (Nat.le_mul_of_pos_right _ hD)
  refine ⟨by nlinarith, ?_⟩
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (2*b)*(N+C*h)) hn : 0 < n)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : (n : ℝ) * (n : ℝ)^(N-1) = (n : ℝ)^N := by
    rw [← pow_succ']; congr 1; omega
  have hchoose : (n : ℝ)^N ≤ (J : ℝ) * ((m-C*h).choose N : ℝ) := by
    simpa [J, Nat.cast_mul, Nat.cast_pow] using
      pow_le_scaled_pool_fraction_choose (C*h) N n m b hb hn hpool
  have hload : (4 : ℝ) * J * Q ≤ K := by
    exact_mod_cast (show 4 * J * Q ≤ K by dsimp [K]; omega)
  have hF : (8 : ℝ) * J * A * F ≤ n := by
    calc
      _ ≤ (8 : ℝ) * J * A * (ε*n) :=
        mul_le_mul_of_nonneg_left hFsmall (by positivity)
      _ = _ := by dsimp [ε]; field_simp
  have hD' : (16 : ℝ) * J * A * B * K * H * D ≤ n := by
    calc
      _ ≤ (16 : ℝ) * J * A * B * K * H * (γ*n) :=
        mul_le_mul_of_nonneg_left hDsmall (by positivity)
      _ = _ := by dsimp [γ]; field_simp
  have hbad : (4 : ℝ) * J * A * (F + (2*B)*(K*D)*H) ≤ n := by nlinarith
  have hresult := partialClique_budget_real hJr hKr hDr (pow_pos hnR N)
    (pow_nonneg hnR.le (N-1)) hpow hchoose hload hbad
  have hresultNat : A * (F + (2*B)*(K*D)*H) * n^(N-1) * (K*D) + Q*D*n^N <
      (m-C*h).choose N * (K*D) := by exact_mod_cast hresult
  change A * (F + (B*(K*D+C))*H) * n^(N-1) * (K*D) + Q*D*n^N < _
  apply lt_of_le_of_lt _ hresultNat
  have hsmall : B * (K*D+C) ≤ (2*B)*(K*D) := by nlinarith
  gcongr

end ExistenceOfDesigns.Uniform
