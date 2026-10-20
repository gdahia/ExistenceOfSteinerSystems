/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementPartition
public import ExistenceOfDesigns.UniformRefinerPlacementCounting
public import ExistenceOfDesigns.UniformRefinerPlacementMean

/-! # Expected placement load at the maximum old-vertex overlap -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ η : Type*} [DecidableEq α] [DecidableEq κ] [DecidableEq η]

lemma placement_compatible_old_subset (s Y Z S : Finset α) (hYZ : Y ⊆ Z)
    (hSZ : Disjoint S Z) (b : Finset α)
    (h : s \ (Z \ Y) ⊆ S ∪ b) : s ∩ Y ⊆ b := by
  intro x hx
  obtain ⟨hxs, hxY⟩ := mem_inter.mp hx
  have hxroot := h (mem_sdiff.mpr ⟨hxs, fun hxW => (mem_sdiff.mp hxW).2 hxY⟩)
  exact (mem_union.mp hxroot).resolve_left (fun hxS => disjoint_left.mp hSZ hxS (hYZ hxY))

lemma placement_maximal_old_eq (s Y Z S b : Finset α) (hYZ : Y ⊆ Z)
    (hSZ : Disjoint S Z) (h : s \ (Z \ Y) ⊆ S ∪ b)
    (hc : (b ∩ Y).card ≤ (s ∩ Y).card) : b ∩ Y = s ∩ Y := by
  exact (eq_of_subset_of_card_le
    (subset_inter (placement_compatible_old_subset s Y Z S hYZ hSZ b h) inter_subset_right)
    hc).symm

omit [DecidableEq κ] in
omit [DecidableEq η] in
lemma placement_critical_mean_le (V Y Z s : Finset α)
    (I : Finset (Finset α)) (E : Finset α → Finset κ)
    (t : Finset α → κ → Finset α) (X : Finset η) (p : η → Finset α)
    (r i k C D : ℕ) (c : ℝ)
    (hi : i < r) (hYZ : Y ⊆ Z) (hsV : s ⊆ V)
    (hs : s.card = r - 1) (ha : (s ∩ Y).card = r - i)
    (hIZ : ∀ S ∈ I, Disjoint S Z)
    (htZ : ∀ S ∈ I, ∀ q ∈ E S, t S q ⊆ Z)
        (hC : ∀ S ∈ I, ∀ U ⊆ Y, U.card = r - i →
      ((E S).filter (fun q => U ⊆ t S q)).card ≤ C)
    (hflat : ∀ S ∈ I, ∀ q ∈ E S, (t S q ∩ Y).card ≤ r - i)
    (hinput : ∀ S ∈ I, ∀ q ∈ E S, (t S q ∩ Y).card = r - i →
      ∃ e ∈ X, p e = S ∪ (t S q ∩ Y))
    (hpV : ∀ e ∈ X, p e ⊆ V) (hpsize : ∀ e ∈ X, r - 1 ≤ (p e).card)
    (hD : ∀ U ⊆ V, U.card = r - 1 → (X.filter (fun e => U ⊆ p e)).card ≤ D)
    (hn : 0 < V.card) (hc : 0 < c) (hW : c * V.card ≤ ((Z \ Y).card : ℝ)) :
    (∑ S ∈ I, (((E S).filter (fun q => s \ (Z \ Y) ⊆ S ∪ t S q)).card : ℝ) *
      (2 * (k : ℝ) / (Z \ Y).card) ^ (s.subtype (· ∈ Z \ Y)).card) ≤
      D * C * (2 * (k : ℝ) / c) ^ (s.subtype (· ∈ Z \ Y)).card := by
  classical
  let A := s ∩ Y
  let J := s \ Z
  let P := fun S => ((E S).filter (fun q => s \ (Z \ Y) ⊆ S ∪ t S q)).card
  let eligible := I.filter (fun S => J ⊆ S ∧ ∃ e ∈ X, p e = S ∪ A)
  have hAJ : (A ∪ J).card = A.card + J.card := by
    apply card_union_of_disjoint
    apply disjoint_left.mpr
    intro x hxA hxJ
    exact (mem_sdiff.mp hxJ).2 (hYZ (mem_inter.mp hxA).2)
  have hAJV : A ∪ J ⊆ V := union_subset (inter_subset_left.trans hsV) (sdiff_subset.trans hsV)
  have hparts := placement_parts_card s Y Z hYZ
  have hexp : r - 1 - (A ∪ J).card = (s.subtype (· ∈ Z \ Y)).card := by
    dsimp [A, J] at hAJ ⊢
    omega
  have hcount : (eligible.card : ℝ) ≤ (D : ℝ) * (V.card : ℝ) ^ (r - 1 - (A ∪ J).card) := by
    have h := placement_input_center_count_le V I X p (r - 1) D hpV hpsize hD A J hAJV
      (by rw [hAJ]; dsimp [A, J]; omega)
      (fun S hS => (hIZ S hS).mono_right (inter_subset_right.trans hYZ))
    exact_mod_cast (h.trans_eq (Nat.mul_comm _ _))
  have hpiece (S : Finset α) (hS : S ∈ eligible) : (P S : ℝ) ≤ (C : ℝ) * (V.card : ℝ) ^ 0 := by
    have hSI := (mem_filter.mp hS).1
    have hsub : (E S).filter (fun q => s \ (Z \ Y) ⊆ S ∪ t S q) ⊆
        (E S).filter (fun q => A ⊆ t S q) := by
      intro q hq
      exact mem_filter.mpr ⟨(mem_filter.mp hq).1,
        placement_compatible_old_subset s Y Z S hYZ (hIZ S hSI) (t S q) (mem_filter.mp hq).2⟩
    have hp := (card_le_card hsub).trans (hC S hSI A inter_subset_right ha)
    simpa only [pow_zero, mul_one] using (Nat.cast_le (α := ℝ)).mpr hp
  have hz (S : Finset α) (hSI : S ∈ I) (hS : S ∉ eligible) : P S = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqE, hqroot⟩ := mem_filter.mp hq
    have hEq := placement_maximal_old_eq s Y Z S (t S q) hYZ (hIZ S hSI) hqroot
      (by rw [ha]; exact hflat S hSI q hqE)
    have hEqcard : (t S q ∩ Y).card = r - i := by rw [hEq, ha]
    obtain ⟨e, heX, he⟩ := hinput S hSI q hqE hEqcard
    apply hS
    exact mem_filter.mpr ⟨hSI, placement_center_compatible s Y Z S (E S) (t S)
      (htZ S hSI) ⟨q, mem_filter.mpr ⟨hqE, hqroot⟩⟩,
      e, heX, by simpa only [hEq] using he⟩
  have h := placement_mean_finset_le_scaled_counts I eligible (filter_subset _ _) P
    (V.card : ℝ) (Z \ Y).card c (2 * k) D C 0 (r - 1 - (A ∪ J).card)
    (by exact_mod_cast hn) hc (by positivity) (by positivity) (by positivity) hW hcount hpiece hz
  simpa only [zero_add, hexp, P] using h

end ExistenceOfDesigns.Uniform
