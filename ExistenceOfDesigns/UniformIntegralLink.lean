/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformIntegralAlgebra
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Std.Tactic.BVDecide.Normalize.Prop

/-! # Vertex links and extension of integer clique weights -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma sum_powersetCard_insert (V : Finset α) {v : α} (hv : v ∉ V)
    (r : ℕ) (f : Finset α → ℤ) :
    (∑ e ∈ (insert v V).powersetCard (r + 1), f e) =
      (∑ e ∈ V.powersetCard (r + 1), f e) +
        ∑ e ∈ V.powersetCard r, f (insert v e) := by
  rw [powersetCard_succ_insert hv, sum_union, sum_image]
  · intro a ha b hb hab
    have hva : v ∉ a := fun h => hv ((mem_powersetCard.mp ha).1 h)
    have hvb : v ∉ b := fun h => hv ((mem_powersetCard.mp hb).1 h)
    have := congrArg (erase · v) hab
    simpa [hva, hvb] using this
  · apply disjoint_left.mpr
    intro e he hei
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hei
    exact hv ((mem_powersetCard.mp he).1 (mem_insert_self _ _))

lemma integralDegree_insert_link (V : Finset α) {v : α} (hv : v ∉ V)
    (r : ℕ) (f : Finset α → ℤ) (s : Finset α) (hvs : v ∉ s) :
    integralDegree (insert v V) (r + 1) f (insert v s) =
      integralDegree V r (fun e => f (insert v e)) s := by
  rw [integralDegree, sum_powersetCard_insert V hv]
  have hz : (∑ e ∈ V.powersetCard (r + 1),
      if insert v s ⊆ e then f e else 0) = 0 := by
    apply sum_eq_zero
    intro e he
    have hn : ¬ insert v s ⊆ e := by
      intro h
      exact hv ((mem_powersetCard.mp he).1 (h (mem_insert_self _ _)))
    simp [hn]
  rw [hz, zero_add]
  apply sum_congr rfl
  intro e he
  have heq : insert v s ⊆ insert v e ↔ s ⊆ e := by
    simp [insert_subset_iff, subset_insert_iff_of_notMem hvs]
  simp only [heq]

lemma integralDegree_eq_zero_of_not_subset (V : Finset α) (r : ℕ)
    (f : Finset α → ℤ) {s : Finset α} (hs : ¬ s ⊆ V) :
    integralDegree V r f s = 0 := by
  apply sum_eq_zero
  intro e he
  have hn : ¬ s ⊆ e := fun h => hs (h.trans (mem_powersetCard.mp he).1)
  simp [hn]

lemma IsIntegrallyDivisible.link (V : Finset α) {v : α} (hv : v ∉ V)
    (r k : ℕ) (f : Finset α → ℤ)
    (hdiv : IsIntegrallyDivisible (insert v V) (r + 1) (k + 1) f) :
    IsIntegrallyDivisible V r k (fun e => f (insert v e)) := by
  intro s hs
  by_cases hvs : v ∈ s
  · rw [integralDegree_eq_zero_of_not_subset V r _ (fun h => hv (h hvs))]
    exact dvd_zero _
  · have hs' : (insert v s).card ≤ r + 1 := by simp [hvs]; omega
    have hd := hdiv (insert v s) hs'
    rw [integralDegree_insert_link V hv r f s hvs, card_insert_of_notMem hvs] at hd
    simpa only [Nat.add_sub_add_right] using hd

lemma integralDegree_lift (V : Finset α) {v : α} (hv : v ∉ V)
    (k : ℕ) (w : Finset α → ℤ) (s : Finset α) :
    integralDegree (insert v V) (k + 1)
      (fun b => if v ∈ b then w (b.erase v) else 0) s =
      integralDegree V k w (s.erase v) := by
  rw [integralDegree, sum_powersetCard_insert V hv]
  have hz : (∑ b ∈ V.powersetCard (k + 1),
      if s ⊆ b then (if v ∈ b then w (b.erase v) else 0) else 0) = 0 := by
    apply sum_eq_zero
    intro b hb
    have hvb : v ∉ b := fun h => hv ((mem_powersetCard.mp hb).1 h)
    simp [hvb]
  rw [hz, zero_add]
  apply sum_congr rfl
  intro b hb
  have hvb : v ∉ b := fun h => hv ((mem_powersetCard.mp hb).1 h)
  simp only [mem_insert_self, ↓reduceIte, erase_insert hvb, subset_insert_iff]

lemma integralDegree_insert_of_link_zero (V : Finset α) {v : α} (hv : v ∉ V)
    (r : ℕ) (f : Finset α → ℤ)
    (hz : ∀ e ∈ V.powersetCard r, f (insert v e) = 0) (s : Finset α) :
    integralDegree (insert v V) (r + 1) f s = integralDegree V (r + 1) f s := by
  rw [integralDegree, sum_powersetCard_insert V hv]
  have hz' : (∑ e ∈ V.powersetCard r,
      if s ⊆ insert v e then f (insert v e) else 0) = 0 := by
    apply sum_eq_zero
    intro e he
    simp [hz e he]
  rw [hz', add_zero]
  rfl

lemma integralDegree_extend_zero (V : Finset α) {v : α} (hv : v ∉ V)
    (k : ℕ) (w : Finset α → ℤ) (s : Finset α) :
    integralDegree (insert v V) (k + 1)
      (fun b => if v ∈ b then 0 else w b) s = integralDegree V (k + 1) w s := by
  rw [integralDegree, sum_powersetCard_insert V hv]
  have hz : (∑ b ∈ V.powersetCard k,
      if s ⊆ insert v b then (if v ∈ insert v b then 0 else w (insert v b)) else 0) = 0 := by
    simp
  rw [hz, add_zero]
  apply sum_congr rfl
  intro b hb
  have hvb : v ∉ b := fun h => hv ((mem_powersetCard.mp hb).1 h)
  simp [hvb]

lemma integral_decomposition_extend_zero (V : Finset α) {v : α} (hv : v ∉ V)
    (r k : ℕ) (f w : Finset α → ℤ)
    (hz : ∀ e ∈ V.powersetCard r, f (insert v e) = 0)
    (hw : ∀ e ∈ V.powersetCard (r + 1), integralDegree V (k + 1) w e = f e) :
    ∀ e ∈ (insert v V).powersetCard (r + 1),
      integralDegree (insert v V) (k + 1) (fun b => if v ∈ b then 0 else w b) e = f e := by
  intro e he
  rw [integralDegree_extend_zero V hv]
  by_cases hve : v ∈ e
  · have he' : e.erase v ∈ V.powersetCard r := by
      apply mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hxv, hxe⟩ := mem_erase.mp hx
        exact (mem_insert.mp ((mem_powersetCard.mp he).1 hxe)).resolve_left hxv
      · rw [card_erase_of_mem hve, (mem_powersetCard.mp he).2]
        omega
    have hf := hz (e.erase v) he'
    rw [insert_erase hve] at hf
    rw [hf]
    exact integralDegree_eq_zero_of_not_subset V (k + 1) w (fun h => hv (h hve))
  · apply hw e
    apply mem_powersetCard.mpr
    refine ⟨?_, (mem_powersetCard.mp he).2⟩
    exact (subset_insert_iff_of_notMem hve).mp (mem_powersetCard.mp he).1

end ExistenceOfDesigns.Uniform
