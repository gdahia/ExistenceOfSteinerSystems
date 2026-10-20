/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformFractionalSelector
public import ExistenceOfDesigns.FractionalCliqueCorrection

/-! # Exact positive fractional weights from nearly regular templates -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Pseudorandom
variable {V : Type*} [DecidableEq V]

/-- Uniform baseline plus exact local corrections for the missing template degree. -/
noncomputable def correctedTemplateWeight (𝒯 : Finset (Finset V)) (r k : ℕ)
    (D : ℝ) (T f : Finset V) : ℝ :=
  1 / (D * (k.choose r : ℝ)) +
    ∑ e ∈ T.powersetCard r,
      ((1 - templateDegree 𝒯 e / D) / templateDegree 𝒯 e) *
        selectorWeight r k e f

/-- Exact fractional incidence at every `r`-edge with a positive number of templates.
No divisibility assumption enters this regularization step. -/
theorem correctedTemplateWeight_incidence {r k : ℕ} (hk : r ≤ k)
    (𝒯 : Finset (Finset V)) (h𝒯 : ∀ T ∈ 𝒯, T.card = k + r)
    {D : ℝ} (hD : 0 < D) {g : Finset V} (hg : g.card = r)
    (hdegree : 0 < templateDegree 𝒯 g) :
    (∑ T ∈ 𝒯.filter (g ⊆ ·), ∑ f ∈ (T \ g).powersetCard r,
      correctedTemplateWeight 𝒯 r k D T f) = 1 := by
  have hC : (k.choose r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk))
  have hN : (templateDegree 𝒯 g : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdegree)
  calc
    _ = ∑ _T ∈ 𝒯.filter (g ⊆ ·),
        ((k.choose r : ℝ) * (1 / (D * (k.choose r : ℝ))) +
          (1 - templateDegree 𝒯 g / D) / templateDegree 𝒯 g) := by
      apply sum_congr rfl
      intro T hT
      exact sum_local_corrections hk (h𝒯 T (mem_filter.mp hT).1)
        (mem_powersetCard.mpr ⟨(mem_filter.mp hT).2, hg⟩) _ _
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul]
      change (templateDegree 𝒯 g : ℝ) * _ = 1
      field_simp
      ring

lemma abs_correctedTemplateWeight_sub_le {r k : ℕ} (hk : r ≤ k)
    (𝒯 : Finset (Finset V)) (D : ℝ) {T f : Finset V} (hT : T.card = k + r) (hf : f.card = r)
    {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ e ∈ T.powersetCard r,
      |(1 - templateDegree 𝒯 e / D) / templateDegree 𝒯 e| ≤ a) :
    |correctedTemplateWeight 𝒯 r k D T f - 1 / (D * (k.choose r : ℝ))| ≤ (2 : ℝ) ^ r * a * ((k
        + r).choose r : ℝ) := by
  unfold correctedTemplateWeight
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ e ∈ T.powersetCard r,
        |((1 - templateDegree 𝒯 e / D) / templateDegree 𝒯 e) *
          selectorWeight r k e f| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ T.powersetCard r, a * (2 : ℝ) ^ r := by
      apply sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul (hc e he) (abs_selectorWeight_le hk e hf)
        (abs_nonneg _) ha
    _ = _ := by simp [hT]; ring

/-- Template degrees within a sufficiently small fixed relative error give
positive weights bounded by twice their uniform baseline. -/
theorem correctedTemplateWeight_bounds {r k : ℕ} (hk : r ≤ k)
    (𝒯 : Finset (Finset V)) {D ξ : ℝ} (hD : 0 < D)
    (hξ0 : 0 ≤ ξ) (hξhalf : ξ ≤ 1 / 2)
    (hsmall : (4 * (2 : ℝ) ^ r) * ξ * ((k + r).choose r : ℝ) * (k.choose r : ℝ) ≤ 1)
    {T f : Finset V} (hT : T.card = k + r) (hf : f.card = r)
    (hdegree : ∀ e ∈ T.powersetCard r,
      (1 - ξ) * D ≤ (templateDegree 𝒯 e : ℝ) ∧ (templateDegree 𝒯 e : ℝ) ≤ D) :
    0 ≤ correctedTemplateWeight 𝒯 r k D T f ∧
      correctedTemplateWeight 𝒯 r k D T f ≤ 2 / (D * (k.choose r : ℝ)) := by
  have hC : (0 : ℝ) < k.choose r := by exact_mod_cast Nat.choose_pos hk
  have hbound := abs_correctedTemplateWeight_sub_le hk 𝒯 D (f := f) hT hf
    (show 0 ≤ 2 * ξ / D by positivity)
    (fun e he => normalized_template_deficit_bound hD hξ0 hξhalf
      (hdegree e he).1 (hdegree e he).2)
  have hbase : 0 < 1 / (D * (k.choose r : ℝ)) := by positivity
  have hsmall' : (2 : ℝ) ^ r * (2 * ξ / D) * ((k + r).choose r : ℝ) ≤ (1 / (D * (k.choose r :
      ℝ))) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (le_div_iff₀ (mul_pos hD hC)).mpr
    calc
      _ = (4 * (2 : ℝ) ^ r) * ξ * ((k + r).choose r : ℝ) * (k.choose r : ℝ) := by
        field_simp
        ; ring
      _ ≤ _ := hsmall
  have hdist := (abs_le.mp hbound)
  constructor
  · linarith
  · rw [show 2 / (D * (k.choose r : ℝ)) = 2 * (1 / (D * (k.choose r : ℝ))) by ring]
    linarith

end ExistenceOfDesigns.Uniform
