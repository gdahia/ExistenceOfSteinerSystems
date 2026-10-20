/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementCritical
public import ExistenceOfDesigns.UniformRefinerPlacementSubcritical
public import ExistenceOfDesigns.UniformRefinerPlacementLocalLoad

/-! # Geometric data for placing whole lower-uniformity refiners -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ η : Type*} [DecidableEq α] [DecidableEq κ] [DecidableEq η]

/-- The local clique families used in a flatness stage. The two incidence
bounds are at consecutive ranks of the lower-uniformity problem. -/
structure PoolPlacementSystem (α κ η : Type*) [DecidableEq α] [DecidableEq κ]
    [DecidableEq η] (r i k C D DL : ℕ) where
  /-- The ambient vertex set for the pool placement system. -/
  V : Finset α
  /-- The old vertex pool fixed during placement. -/
  Y : Finset α
  /-- The current vertex pool containing the old pool. -/
  Z : Finset α
  /-- The centers indexing the local placement components. -/
  centers : Finset (Finset α)
  /-- The pieces belonging to each center. -/
  pieces : Finset α → Finset κ
  /-- The vertex root assigned to each refinement piece. -/
  root : Finset α → κ → Finset α
  /-- The input labels of the placement system. -/
  input : Finset η
  /-- The vertex set represented by each label. -/
  support : η → Finset α
  rank_lt : i < r
  rank_le : r ≤ k
  old_subset : Y ⊆ Z
  pool_subset : Z ⊆ V
  centers_uniform : centers ⊆ V.powersetCard i
  centers_outside : ∀ S ∈ centers, Disjoint S Z
  root_subset : ∀ S ∈ centers, ∀ q ∈ pieces S, root S q ⊆ Z
  root_card : ∀ S ∈ centers, ∀ q ∈ pieces S, (root S q).card = k - i
  flat : ∀ S ∈ centers, ∀ q ∈ pieces S, (root S q ∩ Y).card ≤ r - i
  old_input : ∀ S ∈ centers, ∀ q ∈ pieces S, (root S q ∩ Y).card = r - i →
    ∃ e ∈ input, support e = S ∪ (root S q ∩ Y)
  input_subset : ∀ e ∈ input, support e ⊆ V
  input_card : ∀ e ∈ input, (support e).card = r
  input_degree : ∀ U, U.card = r - 1 → (input.filter (fun e => U ⊆ support e)).card ≤ D
  lower_degree : ∀ S ∈ centers, ∀ U, U.card = r - i - 1 →
    ((pieces S).filter (fun q => U ⊆ root S q)).card ≤ DL
  upper_degree : ∀ S ∈ centers, ∀ U, U.card = r - i →
    ((pieces S).filter (fun q => U ⊆ root S q)).card ≤ C

namespace PoolPlacementSystem
variable {r i k C D DL : ℕ} (P : PoolPlacementSystem α κ η r i k C D DL)

lemma full_root_card (S : Finset α) (hS : S ∈ P.centers) (q : κ) (hq : q ∈ P.pieces S) :
    (S ∪ P.root S q).card = k := by
  rw [card_union_of_disjoint ((P.centers_outside S hS).mono_right (P.root_subset S hS q hq)),
    (mem_powersetCard.mp (P.centers_uniform hS)).2, P.root_card S hS q hq]
  have := P.rank_lt
  have := P.rank_le
  omega

lemma mean_le (s : Finset α) (hsV : s ⊆ P.V) (hs : s.card = r - 1)
    (hj : (s \ P.Z).card ≤ i) (c : ℝ) (hc : 0 < c)
    (hn : 0 < P.V.card) (hW : c * P.V.card ≤ ((P.Z \ P.Y).card : ℝ)) :
    (∑ S ∈ P.centers,
      (((P.pieces S).filter (fun q => s \ (P.Z \ P.Y) ⊆ S ∪ P.root S q)).card : ℝ) *
      (2 * (k : ℝ) / (P.Z \ P.Y).card) ^ (s.subtype (· ∈ P.Z \ P.Y)).card) ≤
      ((DL : ℝ) + D * C) * (max 1 (2 * (k : ℝ) / c)) ^ r := by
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
    exact (card_filter_le _ _).trans (hs ▸ Nat.sub_le r 1)
  have hpow : (2 * (k : ℝ) / c) ^ (s.subtype (· ∈ P.Z \ P.Y)).card ≤
      (max 1 (2 * (k : ℝ) / c)) ^ r := by
    apply (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    exact pow_le_pow_right₀ (le_max_left _ _) hexp
  rcases lt_trichotomy (s ∩ P.Y).card (r - i) with ha | ha | ha
  · have h := placement_subcritical_mean_le P.V P.Y P.Z s P.centers P.pieces P.root
      r i k DL c P.rank_lt P.old_subset P.pool_subset hsV hs hj ha P.centers_uniform
      P.centers_outside P.root_subset hrootlow
      (fun S hS U _ hU => P.lower_degree S hS U hU) hn hc hW
    exact h.trans ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · have h := placement_critical_mean_le P.V P.Y P.Z s P.centers P.pieces P.root
      P.input P.support r i k C D c P.rank_lt P.old_subset hsV hs ha
      P.centers_outside P.root_subset
      (fun S hS U _ hU => P.upper_degree S hS U hU) P.flat P.old_input P.input_subset
      (fun e he => by rw [P.input_card e he]; omega)
      (fun U _ hU => P.input_degree U hU) hn hc hW
    exact h.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)))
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

lemma mean_le_with_old_bound (C₀ : ℕ)
    (hOld : ∀ S ∈ P.centers, ∀ U ⊆ P.Y, U.card = r - i →
      ((P.pieces S).filter (fun q => U ⊆ P.root S q)).card ≤ C₀)
    (s : Finset α) (hsV : s ⊆ P.V) (hs : s.card = r - 1)
    (hj : (s \ P.Z).card ≤ i) (c : ℝ) (hc : 0 < c)
    (hn : 0 < P.V.card) (hW : c * P.V.card ≤ ((P.Z \ P.Y).card : ℝ)) :
    (∑ S ∈ P.centers,
      (((P.pieces S).filter (fun q => s \ (P.Z \ P.Y) ⊆ S ∪ P.root S q)).card : ℝ) *
      (2 * (k : ℝ) / (P.Z \ P.Y).card) ^ (s.subtype (· ∈ P.Z \ P.Y)).card) ≤
      ((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) / c)) ^ r := by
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
    exact (card_filter_le _ _).trans (hs ▸ Nat.sub_le r 1)
  have hpow : (2 * (k : ℝ) / c) ^ (s.subtype (· ∈ P.Z \ P.Y)).card ≤
      (max 1 (2 * (k : ℝ) / c)) ^ r := by
    apply (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    exact pow_le_pow_right₀ (le_max_left _ _) hexp
  rcases lt_trichotomy (s ∩ P.Y).card (r - i) with ha | ha | ha
  · have h := placement_subcritical_mean_le P.V P.Y P.Z s P.centers P.pieces P.root
      r i k DL c P.rank_lt P.old_subset P.pool_subset hsV hs hj ha P.centers_uniform
      P.centers_outside P.root_subset hrootlow
      (fun S hS U _ hU => P.lower_degree S hS U hU) hn hc hW
    exact h.trans ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · have h := placement_critical_mean_le P.V P.Y P.Z s P.centers P.pieces P.root
      P.input P.support r i k C₀ D c P.rank_lt P.old_subset hsV hs ha
      P.centers_outside P.root_subset
      hOld P.flat P.old_input P.input_subset
      (fun e he => by rw [P.input_card e he]; omega)
      (fun U _ hU => P.input_degree U hU) hn hc hW
    exact h.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)))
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
