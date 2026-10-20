/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementData

/-! # Full-rank placement means have one additional inverse-order factor -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ η : Type*} [DecidableEq α] [DecidableEq κ] [DecidableEq η]

omit [DecidableEq κ] in
lemma placement_full_rank_subcritical_mean_le (V Y Z s : Finset α)
    (I : Finset (Finset α)) (E : Finset α → Finset κ)
    (t : Finset α → κ → Finset α) (r i k D : ℕ) (c : ℝ)
    (hi : i < r) (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hsV : s ⊆ V)
    (hs : s.card = r) (hj : (s \ Z).card ≤ i)
    (ha : (s ∩ Y).card < r - i)
    (hI : I ⊆ V.powersetCard i) (hIZ : ∀ S ∈ I, Disjoint S Z)
    (htZ : ∀ S ∈ I, ∀ q ∈ E S, t S q ⊆ Z)
    (htsize : ∀ S ∈ I, ∀ q ∈ E S, r - i - 1 ≤ (t S q).card)
    (hD : ∀ S ∈ I, ∀ U ⊆ V, U.card = r - i - 1 →
      ((E S).filter (fun q => U ⊆ t S q)).card ≤ D)
    (hn : 0 < V.card) (hc : 0 < c) (hW : c * V.card ≤ ((Z \ Y).card : ℝ)) :
    (∑ S ∈ I, (((E S).filter (fun q => s \ (Z \ Y) ⊆ S ∪ t S q)).card : ℝ) *
      (2 * (k : ℝ) / (Z \ Y).card) ^ (s.subtype (· ∈ Z \ Y)).card) ≤
      D * (2 * (k : ℝ) / c) ^ (s.subtype (· ∈ Z \ Y)).card / V.card := by
  classical
  let A := s ∩ Y
  let J := s \ Z
  let P := fun S => ((E S).filter (fun q => s \ (Z \ Y) ⊆ S ∪ t S q)).card
  have hexp : r - i - 1 - A.card + (i - J.card) + 1 =
      (s.subtype (· ∈ Z \ Y)).card := by
    have := placement_parts_card s Y Z hYZ
    dsimp [A, J]
    omega
  have hcount : ((I.filter (J ⊆ ·)).card : ℝ) ≤ 1 * (V.card : ℝ) ^ (i - J.card) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr
      (placement_center_count_le V I i hI J (sdiff_subset.trans hsV) hj)
  have hpiece (S : Finset α) (hS : S ∈ I.filter (J ⊆ ·)) :
      (P S : ℝ) ≤ (D : ℝ) * (V.card : ℝ) ^ (r - i - 1 - A.card) := by
    have hSI := (mem_filter.mp hS).1
    have hAS : Disjoint A S := (hIZ S hSI).symm.mono_left (inter_subset_right.trans hYZ)
    have hp := placement_compatible_piece_count_le V S A J (E S) (t S)
      (r - i - 1) D (fun q hq => (htZ S hSI q hq).trans hZV)
      (htsize S hSI) (hD S hSI) hAS
      (inter_subset_left.trans hsV) (by dsimp [A]; omega)
    rw [← placement_fixed_part s Y Z] at hp
    exact_mod_cast (hp.trans_eq (Nat.mul_comm _ _))
  have hz (S : Finset α) (hSI : S ∈ I) (hS : S ∉ I.filter (J ⊆ ·)) : P S = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    apply hS
    exact mem_filter.mpr ⟨hSI, placement_center_compatible s Y Z S (E S) (t S)
      (htZ S hSI) ⟨q, hq⟩⟩
  have h := placement_mean_finset_le_scaled_counts_extra I (I.filter (J ⊆ ·))
    (filter_subset _ _) P (V.card : ℝ) (Z \ Y).card c (2 * k) 1 D
    (r - i - 1 - A.card) (i - J.card) (by exact_mod_cast hn) hc (by positivity)
    (by positivity) (by positivity) hW hcount hpiece hz
  simpa only [hexp, one_mul, P] using h


omit [DecidableEq κ] in
omit [DecidableEq η] in
lemma placement_full_rank_critical_mean_le (V Y Z s : Finset α)
    (I : Finset (Finset α)) (E : Finset α → Finset κ)
    (t : Finset α → κ → Finset α) (X : Finset η) (p : η → Finset α)
    (r i k C D : ℕ) (c : ℝ)
    (hi : i < r) (hj : (s \ Z).card < i) (hYZ : Y ⊆ Z) (hsV : s ⊆ V)
    (hs : s.card = r) (ha : (s ∩ Y).card = r - i)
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
      D * C * (2 * (k : ℝ) / c) ^ (s.subtype (· ∈ Z \ Y)).card / V.card := by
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
  have hexp : r - 1 - (A ∪ J).card + 1 = (s.subtype (· ∈ Z \ Y)).card := by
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
  have h := placement_mean_finset_le_scaled_counts_extra I eligible (filter_subset _ _) P
    (V.card : ℝ) (Z \ Y).card c (2 * k) D C 0 (r - 1 - (A ∪ J).card)
    (by exact_mod_cast hn) hc (by positivity) (by positivity) (by positivity) hW hcount hpiece hz
  simpa only [zero_add, hexp, P] using h


namespace PoolPlacementSystem
variable {r i k C D DL : ℕ} (P : PoolPlacementSystem α κ η r i k C D DL)

lemma full_rank_mean_le_with_old_bound (C₀ : ℕ)
    (hOld : ∀ S ∈ P.centers, ∀ U ⊆ P.Y, U.card = r - i →
      ((P.pieces S).filter (fun q => U ⊆ P.root S q)).card ≤ C₀)
    (s : Finset α) (hsV : s ⊆ P.V) (hs : s.card = r)
    (hj : (s \ P.Z).card < i) (c : ℝ) (hc : 0 < c)
    (hn : 0 < P.V.card) (hW : c * P.V.card ≤ ((P.Z \ P.Y).card : ℝ)) :
    (∑ S ∈ P.centers,
      (((P.pieces S).filter (fun q => s \ (P.Z \ P.Y) ⊆ S ∪ P.root S q)).card : ℝ) *
      (2 * (k : ℝ) / (P.Z \ P.Y).card) ^ (s.subtype (· ∈ P.Z \ P.Y)).card) ≤
      ((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) / c)) ^ r / P.V.card := by
  have hrootlow (S) (hS : S ∈ P.centers) (q) (hq : q ∈ P.pieces S) :
      r - i - 1 ≤ (P.root S q).card := by
    rw [P.root_card S hS q hq]
    have := P.rank_le
    omega
  have hrootup (S) (hS : S ∈ P.centers) (q) (hq : q ∈ P.pieces S) :
      r - i ≤ (P.root S q).card := by
    rw [P.root_card S hS q hq]
    exact Nat.sub_le_sub_right P.rank_le i
  have hexp : (s.subtype (· ∈ P.Z \ P.Y)).card ≤ r := by
    rw [card_subtype]
    exact (card_filter_le _ _).trans (hs ▸ le_refl r)
  have hpow : (2 * (k : ℝ) / c) ^ (s.subtype (· ∈ P.Z \ P.Y)).card ≤
      (max 1 (2 * (k : ℝ) / c)) ^ r := by
    apply (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    exact pow_le_pow_right₀ (le_max_left _ _) hexp
  rcases lt_trichotomy (s ∩ P.Y).card (r - i) with ha | ha | ha
  · have h := placement_full_rank_subcritical_mean_le P.V P.Y P.Z s P.centers P.pieces P.root
      r i k DL c P.rank_lt P.old_subset P.pool_subset hsV hs hj.le ha P.centers_uniform
      P.centers_outside P.root_subset hrootlow
      (fun S hS U _ hU => P.lower_degree S hS U hU) hn hc hW
    exact h.trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
      (Nat.cast_nonneg _))
  · have h := placement_full_rank_critical_mean_le P.V P.Y P.Z s P.centers P.pieces P.root
      P.input P.support r i k C₀ D c P.rank_lt hj P.old_subset hsV hs ha
      P.centers_outside P.root_subset
      hOld P.flat P.old_input P.input_subset
      (fun e he => by rw [P.input_card e he]; omega)
      (fun U _ hU => P.input_degree U hU) hn hc hW
    exact h.trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)))
      (Nat.cast_nonneg _))
  · have hzero (S : Finset α) (hS : S ∈ P.centers) :
        (P.pieces S).filter (fun q => s \ (P.Z \ P.Y) ⊆ S ∪ P.root S q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqE, hq⟩ := mem_filter.mp hq
      have hsub := placement_compatible_old_subset s P.Y P.Z S P.old_subset
        (P.centers_outside S hS) (P.root S q) hq
      have hcard := card_le_card (subset_inter hsub inter_subset_right)
      have hflat := P.flat S hS q hqE
      omega
    rw [sum_eq_zero (fun S hS => by rw [hzero S hS, card_empty, Nat.cast_zero, zero_mul])]
    positivity

end PoolPlacementSystem
end ExistenceOfDesigns.Uniform
