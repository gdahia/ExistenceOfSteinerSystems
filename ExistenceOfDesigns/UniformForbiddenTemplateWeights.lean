/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformFractionalTemplates
public import ExistenceOfDesigns.RobustCliquePacking
public import ExistenceOfDesigns.UniformDivisibility

/-! # Removing forbidden blocks from fractional template weights -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type} [DecidableEq α]

/-- The underlying block of an indexed clique occurrence. -/
def templateBlock (r : ℕ) (T : Finset (Finset α)) (i : TemplateIndices r T) : Finset α :=
  i.1.val \ i.2.val

/-- Set the weight of every forbidden block occurrence to zero. -/
noncomputable def forbiddenTemplateWeight {r : ℕ} {T : Finset (Finset α)}
    (Z : Finset (Finset α)) (w : TemplateIndices r T → ℝ)
    (i : TemplateIndices r T) : ℝ :=
  if templateBlock r T i ∈ Z then 0 else w i

lemma forbiddenTemplateWeight_bounds {r : ℕ} {T : Finset (Finset α)}
    (Z : Finset (Finset α)) (w : TemplateIndices r T → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i : TemplateIndices r T) :
    0 ≤ forbiddenTemplateWeight Z w i ∧ forbiddenTemplateWeight Z w i ≤ w i := by
  unfold forbiddenTemplateWeight
  split_ifs
  · exact ⟨le_rfl, hw i⟩
  · exact ⟨hw i, le_rfl⟩

lemma forbiddenTemplateWeight_pos {r : ℕ} {T : Finset (Finset α)}
    {Z : Finset (Finset α)} {w : TemplateIndices r T → ℝ} {i : TemplateIndices r T}
    (hi : 0 < forbiddenTemplateWeight Z w i) : templateBlock r T i ∉ Z := by
  intro h
  simp [forbiddenTemplateWeight, h] at hi

/-- A fixed block has at most one template occurrence for each omitted `r`-set. -/
lemma templateBlock_fiber_card_le {r : ℕ} {T : Finset (Finset α)} {V : Finset α}
    (hT : ∀ t ∈ T, t ⊆ V) (Q : Finset α) :
    (univ.filter (fun i : TemplateIndices r T => templateBlock r T i = Q)).card ≤
      V.card.choose r := by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun i : TemplateIndices r T => i.2.val)
  · intro i _
    exact mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp i.2.property).1.trans (hT _ i.1.property),
        (mem_powersetCard.mp i.2.property).2⟩
  · intro i hi j hj hij
    change i.2.val = j.2.val at hij
    have hiQ := (mem_filter.mp hi).2
    have hjQ := (mem_filter.mp hj).2
    have hfirst : i.1 = j.1 := by
      apply Subtype.ext
      have hiU : templateBlock r T i ∪ i.2.val = i.1.val :=
        sdiff_union_of_subset (mem_powersetCard.mp i.2.property).1
      have hjU : templateBlock r T j ∪ j.2.val = j.1.val :=
        sdiff_union_of_subset (mem_powersetCard.mp j.2.property).1
      rw [hiQ, hij] at hiU
      rw [hjQ] at hjU
      exact hiU.symm.trans hjU
    obtain ⟨i, f⟩ := i
    obtain ⟨j, g⟩ := j
    dsimp at hfirst hij
    subst j
    have : f = g := Subtype.ext hij
    subst g
    rfl

/-- Bounded block incidence bounds the number of forbidden indexed occurrences. -/
lemma forbiddenTemplate_incidence_card_le {r : ℕ} {T : Finset (Finset α)}
    {V : Finset α} (hT : ∀ t ∈ T, t ⊆ V) (Z : Finset (Finset α))
    (e : Finset α) (C : ℕ) (hC : subsetDegree Z e ≤ C) :
    (univ.filter (fun i : TemplateIndices r T =>
      e ∈ templateLabel r T i ∧ templateBlock r T i ∈ Z)).card ≤ C * V.card.choose r := by
  let S := univ.filter (fun i : TemplateIndices r T =>
    e ∈ templateLabel r T i ∧ templateBlock r T i ∈ Z)
  have hmap : (S : Set (TemplateIndices r T)).MapsTo (templateBlock r T)
      (Z.filter (e ⊆ ·)) := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨hi'.2, (mem_powersetCard.mp hi'.1).1⟩
  calc
    S.card = ∑ Q ∈ Z.filter (e ⊆ ·), (S.filter (templateBlock r T · = Q)).card :=
      card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _Q ∈ Z.filter (e ⊆ ·), V.card.choose r := by
      apply sum_le_sum
      intro Q _
      apply le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))
      exact templateBlock_fiber_card_le hT Q
    _ = subsetDegree Z e * V.card.choose r := by simp [subsetDegree]
    _ ≤ C * V.card.choose r := Nat.mul_le_mul_right _ hC

/-- The lost fractional incidence is small even though the forbidden family itself
may contain many blocks. Only its incidence at each `r`-set is relevant. -/
lemma forbiddenTemplate_incidence_lower {n r : ℕ}
    {T : Finset (Finset (Fin n))} (Z : Finset (Finset (Fin n)))
    (w : TemplateIndices r T → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i, w i ≤ W) (e : Finset (Fin n)) (C : ℕ)
    (hC : subsetDegree Z e ≤ C)
    (hexact : (∑ i, if e ∈ templateLabel r T i then w i else 0) = 1) :
    1 - (C : ℝ) * (n : ℝ)^r * W ≤
      ∑ i, if e ∈ templateLabel r T i then forbiddenTemplateWeight Z w i else 0 := by
  have hc := forbiddenTemplate_incidence_card_le (r := r) (T := T)
    (V := (univ : Finset (Fin n))) (fun _ _ => subset_univ _) Z e C hC
  simp only [card_univ, Fintype.card_fin] at hc
  have hc' : ((univ.filter (fun i : TemplateIndices r T =>
      e ∈ templateLabel r T i ∧ templateBlock r T i ∈ Z)).card : ℝ) ≤
      (C : ℝ) * (n : ℝ)^r := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left C (Nat.choose_le_pow n r))
  have hsum := sum_ite_le_card_mul w hw
    (fun i => e ∈ templateLabel r T i ∧ templateBlock r T i ∈ Z)
  have hbound := hsum.trans (mul_le_mul_of_nonneg_right hc' hW)
  have hsplit : (∑ i, if e ∈ templateLabel r T i then w i else 0) =
      (∑ i, if e ∈ templateLabel r T i then forbiddenTemplateWeight Z w i else 0) +
      ∑ i, if e ∈ templateLabel r T i ∧ templateBlock r T i ∈ Z then w i else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases he : e ∈ templateLabel r T i <;>
      by_cases hZ : templateBlock r T i ∈ Z <;>
      simp [he, hZ, forbiddenTemplateWeight]
  rw [hexact] at hsplit
  linarith

end ExistenceOfDesigns.Uniform
