/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.ApproximatePacking.FractionalTemplates
import ExistenceOfSteinerSystems.Hypergraph.CliqueOverlap
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma

/-!
# Positive fractional clique degrees after sparse deletion

Larger clique templates have nearuniform pair degrees after deleting a graph
of sufficiently small fixed maximum degree. Exact local corrections turn
these counts into positive fractional unit degrees.

## Main definitions

* `robustPackingTolerance`: the deletion tolerance `1 / (256 * (k + 2).choose 2 * k.choose 2 *
  (k + 2) ^ 2)`.

## Main statements

* `exists_fractional_clique_boost`: the deletion tolerance `robustPackingTolerance k` admits
  bounded fractional clique weights.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

private lemma deleted_clique_degree_error_le {n l d : ℕ} (hl : 3 ≤ l) (hn : l ≤ n)
    (hn6 : 6 ≤ n) {ε ξ : ℝ} (hε : 0 ≤ ε)
    (hd : (d : ℝ) ≤ ε * n) (hscale : ε * (8 * (l : ℝ) ^ 2) ≤ ξ) :
    (((2 * d) * (n - 3).choose (l - 3) +
      (n * d) * (if 4 ≤ l then (n - 4).choose (l - 4) else 0) : ℕ) : ℝ) ≤
        ξ * ((n - 2).choose (l - 2) : ℝ) := by
  have hcoeff := reserve_overlap_coefficient_le hl hn hn6
  push_cast
  calc
    _ = (d : ℝ) * (2 * ((n - 3).choose (l - 3) : ℝ) +
        n * ((if 4 ≤ l then (n - 4).choose (l - 4) else 0 : ℕ) : ℝ)) := by push_cast; ring
    _ ≤ (ε * n) * (2 * ((n - 3).choose (l - 3) : ℝ) +
        n * ((if 4 ≤ l then (n - 4).choose (l - 4) else 0 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = ε * (n * (2 * ((n - 3).choose (l - 3) : ℝ) +
        n * ((if 4 ≤ l then (n - 4).choose (l - 4) else 0 : ℕ) : ℝ))) := by ring
    _ ≤ ε * (8 * (l : ℝ) ^ 2 * ((n - 2).choose (l - 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoeff hε
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)

private lemma cliqueTemplates_nearregular {n k : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n)
    (hn6 : 6 ≤ n) {ε ξ : ℝ} (hε : 0 ≤ ε)
    (hscale : ε * (8 * ((k + 2 : ℕ) : ℝ) ^ 2) ≤ ξ)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard 2)
    (hdeg : ∀ v, (degree F v : ℝ) ≤ ε * n)
    {e : Finset (Fin n)} (he : e ∈ univ.powersetCard 2 \ F) :
    (1 - ξ) * ((n - 2).choose k : ℝ) ≤
        (templateDegree (cliqueTemplates univ k F) e : ℝ) ∧
      (templateDegree (cliqueTemplates univ k F) e : ℝ) ≤
        ((n - 2).choose k : ℝ) := by
  let d := ⌊ε * n⌋₊
  have hd : (d : ℝ) ≤ ε * n := Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg n))
  have hdeg' : ∀ v ∈ (univ : Finset (Fin n)), degree F v ≤ d := by
    intro v _
    exact Nat.le_floor (hdeg v)
  have hecard := (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  rw [cliqueTemplates_degree _ _ _ hecard]
  have hupper := survivingCliques_degree_le (V := (univ : Finset (Fin n)))
    (k := k + 2) (by omega) F e
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hupper
  refine ⟨?_, Nat.cast_le.mpr hupper⟩
  have hdef := survivingCliques_degree_deficit (k := k + 2) (by omega) hF hdeg' he
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdef
  have herror := deleted_clique_degree_error_le (l := k + 2) (by omega) hn hn6 hε hd hscale
  simp only [Nat.add_sub_cancel] at herror
  have hdef' :
      ((n - 2).choose k : ℝ) ≤ (degree (survivingCliques univ (k + 2) F) e : ℝ) +
      (((2 * d) * (n - 3).choose (k + 2 - 3) +
        (n * d) * (if 4 ≤ k + 2 then (n - 4).choose (k + 2 - 4) else 0) : ℕ) : ℝ) := by
    exact_mod_cast hdef
  nlinarith

/-- The deletion tolerance of robust clique packings,
`1 / (256 * (k + 2).choose 2 * k.choose 2 * (k + 2) ^ 2)`. -/
noncomputable def robustPackingTolerance (k : ℕ) : ℝ :=
  1 / (256 * (k + 2).choose 2 * k.choose 2 * (k + 2) ^ 2)

private lemma one_le_choose_two {k : ℕ} (hk : 2 ≤ k) : 1 ≤ (k.choose 2 : ℝ) := by
  exact_mod_cast Nat.choose_pos hk

lemma robustPackingTolerance_pos {k : ℕ} (hk : 2 ≤ k) : 0 < robustPackingTolerance k := by
  have hr := one_le_choose_two hk
  have hs := one_le_choose_two (by omega : 2 ≤ k + 2)
  rw [robustPackingTolerance]
  positivity

lemma robustPackingTolerance_le {k : ℕ} (hk : 2 ≤ k) : robustPackingTolerance k ≤ 1 / 4 := by
  have hr := one_le_choose_two hk
  have hs := one_le_choose_two (by omega : 2 ≤ k + 2)
  have hk2 : (1 : ℝ) ≤ (k + 2) ^ 2 := one_le_pow₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  rw [robustPackingTolerance]
  gcongr
  calc (4 : ℝ) ≤ 256 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

/-- The inverse of the deletion tolerance is at most `2 ^ (6 * k + 20)`. -/
lemma inv_robustPackingTolerance_le (k : ℕ) : (robustPackingTolerance k)⁻¹ ≤ 2 ^ (6 * k + 20) := by
  rw [robustPackingTolerance, one_div, inv_inv]
  have h : 256 * (k + 2).choose 2 * k.choose 2 * (k + 2) ^ 2 ≤ 2 ^ (6 * k + 20) := by
    grw [Nat.choose_le_pow (k + 2) 2, Nat.choose_le_pow k 2,
      Nat.pow_le_pow_left (by omega : k ≤ k + 2) 2, (Nat.lt_two_pow_self (n := k + 2)).le]
    exact le_of_eq (by ring)
  exact_mod_cast h

/-- A positive deletion tolerance depending only on `k` admits bounded fractional clique weights.
The tolerance is independent of the desired eventual matching accuracy. -/
theorem exists_fractional_clique_boost {k : ℕ} (hk : 3 ≤ k) {n : ℕ} (hn : k + 2 ≤ n)
    (hn6 : 6 ≤ n) {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard 2)
    (hdeg : ∀ v, degree F v ≤ robustPackingTolerance k * n) :
    ∃ w : TemplateIndices (cliqueTemplates univ k F) → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 2 / ((n - 2).choose k * k.choose 2)) ∧
      (∀ e, (∑ i, if e ∈ templateLabel (cliqueTemplates univ k F) i then w i else 0) ≤ 1) ∧
      ∀ e ∈ univ.powersetCard 2 \ F,
        (∑ i, if e ∈ templateLabel (cliqueTemplates univ k F) i then w i else 0) = 1 := by
  let r : ℝ := k.choose 2
  let s : ℝ := (k + 2).choose 2
  have hr : 1 ≤ r := one_le_choose_two (by omega)
  have hs : 1 ≤ s := one_le_choose_two (by omega)
  let ξ : ℝ := 1 / (32 * s * r)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξhalf : ξ ≤ 1 / 2 := by
    dsimp [ξ]
    apply (div_le_div_iff₀ (by positivity : 0 < 32 * s * r) (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith
  have hsmall : 16 * ξ * s * r ≤ 1 := by
    dsimp [ξ]
    have heq : 16 * (1 / (32 * s * r)) * s * r = 1 / 2 := by field_simp; ring
    rw [heq]
    norm_num
  have hscale : robustPackingTolerance k * (8 * ((k + 2 : ℕ) : ℝ) ^ 2) ≤ ξ := by
    simp only [robustPackingTolerance, ξ, s, r]
    push_cast
    field_simp
    norm_num
  let 𝒯 := cliqueTemplates (univ : Finset (Fin n)) k F
  let D : ℝ := (n - 2).choose k
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - 2)
  let w : TemplateIndices 𝒯 → ℝ :=
    fun i => correctedTemplateWeight 𝒯 k D i.1.val i.2.val
  have hnear : ∀ e ∈ univ.powersetCard 2 \ F,
      (1 - ξ) * D ≤ (templateDegree 𝒯 e : ℝ) ∧ (templateDegree 𝒯 e : ℝ) ≤ D :=
    fun e he => cliqueTemplates_nearregular (by omega) hn hn6
      (robustPackingTolerance_pos (by omega)).le hscale hF hdeg he
  have hpositive : ∀ e ∈ univ.powersetCard 2 \ F, 0 < templateDegree 𝒯 e := by
    intro e he
    have h := (hnear e he).1
    have hp : (0 : ℝ) < templateDegree 𝒯 e := by nlinarith
    exact_mod_cast hp
  have hexact : ∀ e ∈ univ.powersetCard 2 \ F,
      (∑ i : TemplateIndices 𝒯, if e ∈ templateLabel 𝒯 i then w i else 0) = 1 := by
    intro e he
    exact templateLabel_fractional_degree (by omega)
      (cliqueTemplates_uniform (V := univ) (k := k) (F := F)) hD
      (mem_powersetCard.mp (mem_sdiff.mp he).1).2 (hpositive e he)
  refine ⟨w, ?_, ?_, hexact⟩
  · intro i
    apply correctedTemplateWeight_bounds (by omega) hD hξ.le hξhalf hsmall
      (cliqueTemplates_uniform _ i.1.property)
    intro e he
    apply hnear
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
    · exact fun heF => disjoint_left.mp (mem_filter.mp i.1.property).2 he heF
  · intro e
    by_cases he : e ∈ univ.powersetCard 2 \ F
    · exact (hexact e he).le
    · have hzero : (∑ i : TemplateIndices 𝒯, if e ∈ templateLabel 𝒯 i then w i else 0) = 0 := by
        apply sum_eq_zero
        intro i _
        exact ite_eq_right (fun hi => he (templateLabel_vertex hi))
      rw [hzero]
      norm_num

end ExistenceOfSteinerSystems
