/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformFractionalAlgebra
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic

/-! # A bounded inverse for uniform clique incidence -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- Coefficient of the clique obtained by omitting `f`, for unit incidence at `e`. -/
noncomputable def selectorWeight (r k : ℕ) (e f : Finset α) : ℝ :=
  ∑ s ∈ f.powerset, if s ⊆ e then
    (-1 : ℝ) ^ s.card / ((k - s.card).choose (r - s.card) : ℝ) else 0

lemma fractionalDegree_single (V : Finset α) (r : ℕ)
    {e : Finset α} (he : e ∈ V.powersetCard r) (s : Finset α) :
    fractionalDegree V r (fun t => if e = t then 1 else 0) s =
      if s ⊆ e then 1 else 0 := by
  rw [fractionalDegree, sum_eq_single e]
  · simp
  · intro t ht hte
    simp [Ne.symm hte]
  · exact fun h => (h he).elim

/-- Summing the local inverse over omitted sets disjoint from `g` isolates `e`. -/
theorem selectorWeight_incidence {r k : ℕ} (hrk : r ≤ k)
    {T e g : Finset α} (hT : T.card = k + r)
    (he : e ∈ T.powersetCard r) (hg : g ∈ T.powersetCard r) :
    (∑ f ∈ (T \ g).powersetCard r, selectorWeight r k e f) =
      if e = g then 1 else 0 := by
  unfold selectorWeight
  rw [real_sum_powersetCard_sum_powerset]
  have hTg : (T \ g).card = k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hg).1, hT,
      (mem_powersetCard.mp hg).2]
    omega
  rw [hTg]
  calc
    _ = ∑ s ∈ (T \ g).powerset,
        (-1 : ℝ) ^ s.card * fractionalDegree T r (fun t => if e = t then 1 else 0) s := by
      apply sum_congr rfl
      intro s hs
      rw [fractionalDegree_single T r he]
      by_cases hse : s ⊆ e
      · have hsr : s.card ≤ r := (card_le_card hse).trans_eq (mem_powersetCard.mp he).2
        have hd : ((k - s.card).choose (r - s.card) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : r - s.card ≤ k - s.card)))
        simp [hsr, hse, mul_div_cancel₀ _ hd]
      · simp [hse]
    _ = _ := fractionalDegree_inclusion_exclusion T r _ hg

lemma abs_selectorWeight_le {r k : ℕ} (hrk : r ≤ k)
    (e : Finset α) {f : Finset α} (hf : f.card = r) :
    |selectorWeight r k e f| ≤ (2 : ℝ) ^ r := by
  unfold selectorWeight
  calc
    _ ≤ ∑ s ∈ f.powerset,
        |if s ⊆ e then (-1 : ℝ) ^ s.card /
          ((k - s.card).choose (r - s.card) : ℝ) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ f.powerset, (1 : ℝ) := by
      apply sum_le_sum
      intro s hs
      by_cases hse : s ⊆ e
      · have hsr : s.card ≤ r := (card_le_card (mem_powerset.mp hs)).trans_eq hf
        have hd : (1 : ℝ) ≤ (k - s.card).choose (r - s.card) := by
          exact_mod_cast (Nat.choose_pos (by omega : r - s.card ≤ k - s.card))
        rw [ite_eq_left hse, abs_div, abs_pow]
        norm_num only [abs_neg, abs_one, one_pow]
        rw [abs_of_nonneg (by positivity)]
        exact (div_le_one (by linarith)).mpr hd
      · simp [hse]
    _ = _ := by simp [hf]

lemma sum_local_corrections {r k : ℕ} (hrk : r ≤ k) {T g : Finset α}
    (hT : T.card = k + r) (hg : g ∈ T.powersetCard r)
    (b : ℝ) (c : Finset α → ℝ) :
    (∑ f ∈ (T \ g).powersetCard r,
      (b + ∑ e ∈ T.powersetCard r, c e * selectorWeight r k e f)) =
        (k.choose r : ℝ) * b + c g := by
  have hR : (T \ g).card = k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hg).1,
      hT, (mem_powersetCard.mp hg).2]
    omega
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_powersetCard, hR, sum_comm]
  congr 1
  calc
    _ = ∑ e ∈ T.powersetCard r, c e * (if e = g then 1 else 0) := by
      apply sum_congr rfl
      intro e he
      rw [← mul_sum, selectorWeight_incidence hrk hT he hg]
    _ = c g := by simp [mul_ite, hg]

end ExistenceOfDesigns.Uniform
