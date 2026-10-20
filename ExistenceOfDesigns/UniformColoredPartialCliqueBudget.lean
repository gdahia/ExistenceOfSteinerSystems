/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformGroupedPartialCliqueAsymptotics

/-! # Uniform budgets for finitely many colors of grouped placements -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter

lemma colored_partialClique_growth (r h N C K L q t D : ℕ)
    (hL : L = 1 + 2 ^ (r - 1) * (K + C) * (h + q * N + N + 1))
    (ht : t ≤ q) (hD : 0 < L ^ t * D) :
    L ^ t * D + (2 ^ (r - 1) * (K * (L ^ t * D) + C)) * (h + t * N + N + 1) ≤ L ^ (t + 1) * D := by
  have hc : C ≤ C * (L ^ t * D) := Nat.le_mul_of_pos_right C hD
  have hload : K * (L ^ t * D) + C ≤ (K + C) * (L ^ t * D) := by nlinarith
  have hsize : h + t * N + N + 1 ≤ h + q * N + N + 1 := by nlinarith
  calc
    _ ≤ L ^ t * D + (2 ^ (r - 1) * ((K + C) * (L ^ t * D))) * (h + q * N + N + 1) := by gcongr
    _ = (1 + 2 ^ (r - 1) * (K + C) * (h + q * N + N + 1)) * (L ^ t * D) := by ring
    _ = L ^ (t + 1) * D := by rw [← hL, pow_succ]; ring

/-- One sufficiently small initial degree satisfies every grouped budget in a
fixed sequence of colors, including the degree growth after each color. -/
theorem exists_colored_partialClique_budget_constants (r h N C q : ℕ)
    (hr : 0 < r) (hN : 0 < N) (hC : 0 < C) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ D : ℕ, 0 < D → (D : ℝ) ≤ γ * n → ∀ t : ℕ, t ≤ q →
        let H := h + q * N
        let D' := L ^ t * D
        0 < D' ∧
        (r * 2 ^ H) * (2 * D' + (2 ^ (r - 1) * (K * D' + C)) * (H + N)) * n ^ (N - 1) * (K * D') +
          C * (r * 2 ^ H * 2 ^ N) * D' * n ^ N < (n - C * H).choose N * (K * D') ∧
        D' ≤ K * D' + C ∧
        D' + (2 ^ (r - 1) * (K * D' + C)) * (h + t * N + N + 1) ≤ L ^ (t + 1) * D := by
  let H := h + q * N
  obtain ⟨K, hK, ε, η, hε, hη, hbudget⟩ :=
    exists_grouped_partialClique_budget_constants r H N C 1 hr hN hC (by decide)
  let L := 1 + 2 ^ (r - 1) * (K + C) * (H + N + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hL1 : 1 ≤ L := hL
  let γ : ℝ := min η (ε/2) / (L : ℝ) ^ q
  have hpowpos : (0 : ℝ) < (L : ℝ) ^ q := pow_pos (Nat.cast_pos.mpr hL) q
  have hγ : 0 < γ := div_pos (lt_min hη (half_pos hε)) hpowpos
  refine ⟨K, L, hK, hL, γ, hγ, ?_⟩
  filter_upwards [hbudget] with n hn
  intro D hD hDsmall t ht
  let D' := L ^ t * D
  have hD' : 0 < D' := by dsimp [D']; positivity
  have hpow : L ^ t ≤ L ^ q := Nat.pow_le_pow_right hL ht
  have hscaled : ((L ^ q * D : ℕ) : ℝ) ≤ min η (ε/2) * n := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (L : ℝ) ^ q * (γ * n) := mul_le_mul_of_nonneg_left hDsmall hpowpos.le
      _ = _ := by dsimp [γ]; field_simp
  have hD'small : (D' : ℝ) ≤ min η (ε/2) * n :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_right D hpow)).trans hscaled
  have hηD : (D' : ℝ) ≤ η * n := hD'small.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  have hεD : ((2 * D' : ℕ) : ℝ) ≤ ε * n := by
    have hh := hD'small.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
    push_cast
    linarith
  obtain ⟨hcap, hstrict⟩ := hn n (by omega) D' (2 * D') hD' hηD hεD
  exact ⟨hD', hstrict, hcap,
    colored_partialClique_growth r h N C K L q t D rfl ht hD'⟩

end ExistenceOfDesigns.Uniform
