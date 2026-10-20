/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPhaseResult
public import ExistenceOfDesigns.UniformRefinerPhaseAsymptotics

/-! # Fixed numerical constants for a capped lower-uniformity phase -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform

lemma phase_numeric_pointwise_bounds (r k b B μ U n D : ℕ) (A DA : ℝ)
    (hn : 1 ≤ n) (hD : (D : ℝ) ≤ (μ + 1 : ℕ) * n)
    (hDA : 0 ≤ DA) (hDAup : DA ≤ A * n) :
    let g : ℝ := (max 1 (2 * (k : ℝ) * b)) ^ r
    let W : ℝ := B * (μ + 1 : ℕ) * g
    let V : ℝ := B + 2 * W
    let H : ℝ := μ + A + 2
    let DL := B * (D + ⌈DA⌉₊)
    let mean := phasePlacementMean r k b (B * μ) D DL
    let tail := phasePlacementTail r U n
    let d := phasePlacementDegree r k b U (B * μ) D DL n
    mean / n ≤ W * H ∧ 0 ≤ tail ∧ 0 ≤ d ∧
      d ≤ V * (D + ⌈DA⌉₊ : ℕ) + tail := by
  dsimp only
  let g : ℝ := (max 1 (2 * (k : ℝ) * b)) ^ r
  let W : ℝ := B * (μ + 1 : ℕ) * g
  let V : ℝ := B + 2 * W
  let H : ℝ := μ + A + 2
  let c := ⌈DA⌉₊
  let DL := B * (D + c)
  let mean := phasePlacementMean r k b (B * μ) D DL
  let tail := phasePlacementTail r U n
  let d := phasePlacementDegree r k b U (B * μ) D DL n
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hc : (c : ℝ) ≤ A * n + 1 := by
    have hh := Nat.ceil_lt_add_one hDA
    dsimp [c]
    linarith
  have hsize : (D + c : ℕ) ≤ H * n := by
    dsimp [H]
    push_cast at hD ⊢
    nlinarith
  have hmean : mean ≤ W * (D + c : ℕ) := by
    have heq : W * (D + c : ℕ) - mean = (B : ℝ) * μ * c * g := by
      dsimp [mean, phasePlacementMean, DL, W, g]
      push_cast
      ring
    have hh : 0 ≤ (B : ℝ) * μ * c * g := by positivity
    linarith
  have hmean0 : 0 ≤ mean := by dsimp [mean, phasePlacementMean]; positivity
  have hmeanDiv : mean / n ≤ W * H := by
    apply (div_le_iff₀ hnpos).mpr
    have hh := mul_le_mul_of_nonneg_left hsize hW
    nlinarith
  have htail0 : 0 ≤ tail := by
    have hh := Real.log_nonneg
      (show (1 : ℝ) ≤ (n.choose (r - 1) + n.choose r : ℕ) + 1 by
        have := Nat.cast_nonneg (α := ℝ) (n.choose (r - 1) + n.choose r)
        linarith)
    dsimp [tail, phasePlacementTail]
    positivity
  have hd0 : 0 ≤ d := by
    change 0 ≤ (DL : ℝ) + 2 * mean + tail
    positivity
  have hd : d ≤ V * (D + c : ℕ) + tail := by
    change (DL : ℝ) + 2 * mean + tail ≤ _
    have hDL : (DL : ℝ) = B * (D + c : ℕ) := by simp [DL]
    rw [hDL]
    dsimp [V]
    nlinarith
  exact ⟨hmeanDiv, htail0, hd0, hd⟩

theorem exists_capped_phase_numeric_bounds (r k b B L μ K q : ℕ)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ T : ℝ, 0 < T ∧ ∃ C : ℕ, ∀ n z D : ℕ, ∀ DA : ℝ,
      1 ≤ n → z ≤ n → (D : ℝ) ≤ (μ + 1 : ℕ) * n →
      0 ≤ DA → DA ≤ A * n →
      let U := B * refinerLogBudget B L z
      let DL := B * (D + ⌈DA⌉₊)
      let d := phasePlacementDegree r k b U (B * μ) D DL n
      let m := ⌈K * phasePlacementMultiplicity r k b U (B * μ) D DL n⌉₊
      m + q * (μ + m) ≤ refinerLogBudget C (L + 1) n ∧
      max ((q + 1) * ((K : ℝ) * d) + q * D)
        (d + (2 * 2 ^ (2 * q + 1) * (q + 1) : ℕ) * (D + K * d)) ≤
        T * (D + ⌈DA⌉₊ : ℕ) + refinerLogBudget C (L + 1) n := by
  let g : ℝ := (max 1 (2 * (k : ℝ) * b)) ^ r
  let W : ℝ := B * (μ + 1 : ℕ) * g
  let V : ℝ := B + 2 * W
  let F : ℕ := 2 * 2 ^ (2 * q + 1) * (q + 1)
  let J : ℕ := (q + 1) * K + 1 + F * K
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let H : ℝ := μ + A + 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨C₀, hC₀⟩ := exists_refinerLogBudget_placement_bound B B L (r - 1) r (2 * W * H)
  let C₁ := (q + 1) * K * C₀ + q * μ
  let C₂ := J * C₀
  let C := C₁ + C₂
  let T : ℝ := J * V + q + F + 1
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, C, ?_⟩
  intro n z D DA hn hz hD hDA hDAup
  dsimp only
  let U := B * refinerLogBudget B L z
  let c := ⌈DA⌉₊
  let DL := B * (D + c)
  let mean := phasePlacementMean r k b (B * μ) D DL
  let tail := phasePlacementTail r U n
  let d := phasePlacementDegree r k b U (B * μ) D DL n
  let m := ⌈K * phasePlacementMultiplicity r k b U (B * μ) D DL n⌉₊
  obtain ⟨hmeanDiv, htail0, hd0, hd⟩ :=
    phase_numeric_pointwise_bounds r k b B μ U n D A DA hn hD hDA hDAup
  change d ≤ V * (D + c : ℕ) + tail at hd
  change 0 ≤ d at hd0
  have hraw := hC₀ n z U hz le_rfl
  have hmult : phasePlacementMultiplicity r k b U (B * μ) D DL n ≤
      refinerLogBudget C₀ (L + 1) n := by
    change (U : ℝ) + 2 * (mean / n) + tail ≤ _
    change (U : ℝ) + 2 * W * H + tail ≤ _ at hraw
    linarith
  have htail : tail ≤ refinerLogBudget C₀ (L + 1) n := by
    change (U : ℝ) + 2 * W * H + tail ≤ _ at hraw
    have := Nat.cast_nonneg (α := ℝ) U
    have := mul_nonneg hW hH
    nlinarith
  have hm : m ≤ K * refinerLogBudget C₀ (L + 1) n := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg K)
  have hcap : m + q * (μ + m) ≤ refinerLogBudget C₁ (L + 1) n := by
    have hconst := refinerLogBudget_ge (q * μ) (L + 1) n
    have heq : refinerLogBudget C₁ (L + 1) n =
        (q + 1) * K * refinerLogBudget C₀ (L + 1) n +
          refinerLogBudget (q * μ) (L + 1) n := by
      dsimp [C₁, refinerLogBudget]
      ring
    rw [heq]
    nlinarith [Nat.mul_le_mul_left (q + 1) hm]
  refine ⟨hcap.trans (refinerLogBudget_mono_constant (by dsimp [C]; omega) _ _), ?_⟩
  change max ((q + 1) * ((K : ℝ) * d) + q * D)
    (d + (F : ℝ) * (D + K * d)) ≤ T * (D + c : ℕ) + refinerLogBudget C (L + 1) n
  have hcost : max ((q + 1) * ((K : ℝ) * d) + q * D)
      (d + (F : ℝ) * (D + K * d)) ≤ J * d + (q + F : ℕ) * D := by
    apply max_le
    · have hcoeff : ((q + 1) * K : ℕ) ≤ J := by dsimp [J]; omega
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcoeff) hd0
      push_cast at hh ⊢
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F) (Nat.cast_nonneg (α := ℝ) D)]
    · have hcoeff : 1 + F * K ≤ J := by dsimp [J]; omega
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcoeff) hd0
      push_cast at hh ⊢
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) D)]
  have htailJ : (J : ℝ) * tail ≤ refinerLogBudget C₂ (L + 1) n := by
    have hh := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg J)
    have heq : refinerLogBudget C₂ (L + 1) n = J * refinerLogBudget C₀ (L + 1) n := by
      dsimp [C₂, refinerLogBudget]
      ring
    simpa only [heq, Nat.cast_mul] using hh
  have hbudget : (refinerLogBudget C₂ (L + 1) n : ℝ) ≤ refinerLogBudget C (L + 1) n :=
    Nat.cast_le.mpr (refinerLogBudget_mono_constant (by dsimp [C]; omega) _ _)
  have hdJ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg J)
  have hDc : (D : ℝ) ≤ (D + c : ℕ) := by exact_mod_cast Nat.le_add_right D c
  have hDcoef := mul_le_mul_of_nonneg_left hDc (Nat.cast_nonneg (q + F))
  push_cast only [Nat.cast_add] at hcost hDcoef hdJ ⊢
  dsimp [T]
  nlinarith only [hcost, hdJ, hDcoef, htailJ, hbudget, Nat.cast_nonneg (α := ℝ) D,
    Nat.cast_nonneg (α := ℝ) c]

end ExistenceOfDesigns.Uniform
