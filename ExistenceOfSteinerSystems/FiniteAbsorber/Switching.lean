/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hinge.Basic
public import ExistenceOfSteinerSystems.IntegralDecomposition.Nonnegative
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Signed clique switching

Incidence vectors verify the two decompositions of the finite absorber.
Distinct ports make the subtracted block occurrences nonnegative.

## Main statements

* `signed_clique_switching`: the two global switching states.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α I J : Type*} [DecidableEq α] [Fintype α] [Fintype I] [Fintype J]

private lemma integerIndicator_erase {ι : Type*} [DecidableEq ι] {E : Finset ι} {e : ι}
    (he : e ∈ E) : integerIndicator (E.erase e) = integerIndicator E - Pi.single e 1 := by
  rw [← sdiff_singleton_eq_erase, integerIndicator_sdiff (singleton_subset_iff.mpr he),
    integerIndicator_singleton]

private lemma IsCliqueHinge.left_integral_incidence {k : ℕ} (hk : 2 ≤ k)
    {s t e : Finset α} {H B : Finset (Finset α)} (h : IsCliqueHinge k s t e H)
    (hB : IsPairDecomposition k (H ∪ (s.powersetCard 2).erase e) B) :
    integralCliqueIncidence k (integerIndicator B) =
      integerIndicator H + integerIndicator (s.powersetCard 2) - Pi.single e 1 := by
  have he : e ∈ s.powersetCard 2 := by
    have hmem : e ∈ s.powersetCard 2 ∩ t.powersetCard 2 := by
      rw [h.intersection]; simp
    exact (mem_inter.mp hmem).1
  have hd : Disjoint H ((s.powersetCard 2).erase e) :=
    h.disjoint.mono_right ((erase_subset _ _).trans subset_union_left)
  rw [hB.integral_incidence hk, integerIndicator_union hd, integerIndicator_erase he]
  abel

omit [Fintype α] in
private lemma nonnegative_selected_remainder
    (B : I → Finset (Finset α))
    (f : J ↪ (Σ i : I, {b : Finset α // b ∈ B i})) (b : Finset α) :
    0 ≤ (((∑ i, integerIndicator (B i)) - ∑ j, Pi.single (f j).2.val 1) :
      Finset α → ℤ) b := by
  simp only [Pi.sub_apply, Finset.sum_apply]
  exact sub_nonneg.mpr (selected_block_coefficients_le B f b)

omit [Fintype α] in
/-- The two global switching states. Every negative root incidence gets a
hinge, while distinct positive ports account for the matched positive incidences. -/
theorem signed_clique_switching [Finite α] {P N : Type*} [Fintype P] [Fintype N]
    (k : ℕ) (hk : 2 ≤ k)
    (sp : P → Finset α) (sn : N → Finset α)
    (AP : P → Finset (Finset α)) (AN : N → Finset (Finset α))
    (hAP : ∀ i, IsOrthogonalBooster k (sp i) (AP i))
    (hAN : ∀ i, IsOrthogonalBooster k (sn i) (AN i))
    (BP : P → Finset (Finset α)) (BN : N → Finset (Finset α))
    (hBP : ∀ i, IsPairDecomposition k (AP i ∪ (sp i).powersetCard 2) (BP i))
    (hBN : ∀ i, IsPairDecomposition k (AN i ∪ (sn i).powersetCard 2) (BN i))
    (fP : J ↪ (Σ i : P, {b : Finset α // b ∈ BP i}))
    (fN : J ↪ (Σ i : N, {b : Finset α // b ∈ BN i}))
    (edge : J → Finset α) (H : J → Finset (Finset α))
    (hH : ∀ j, IsCliqueHinge k (fN j).2.val (fP j).2.val (edge j) (H j))
    (A L : Finset (Finset α)) (hA : Pseudorandom.IsUniform A 2)
    (hL : Pseudorandom.IsUniform L 2) (hAL : Disjoint A L)
    (hAtotal : integerIndicator A =
      (∑ i, integerIndicator (AP i)) + (∑ i, integerIndicator (AN i)) +
        ∑ j, integerIndicator (H j))
    (hnegative : (∑ i, integerIndicator ((sn i).powersetCard 2)) =
      ∑ j, Pi.single (edge j) 1)
    (hbalance : (∑ i, integerIndicator ((sp i).powersetCard 2)) -
      (∑ i, integerIndicator ((sn i).powersetCard 2)) = integerIndicator L) :
    (∃ B, IsPairDecomposition k A B) ∧
      ∃ B, IsPairDecomposition k (A ∪ L) B := by
  let := Fintype.ofFinite α
  classical
  choose OP hOP using fun i => (hAP i).off
  choose ON hON using fun i => (hAN i).off
  choose HL hHL using fun j => (hH j).left
  choose HR hHR using fun j => (hH j).right
  let C := integralCliqueIncidence (α := α) k
  have hOffP : C (∑ i, integerIndicator (OP i)) = ∑ i, integerIndicator (AP i) := by
    rw [map_sum]
    exact sum_congr rfl (fun i _ => (hOP i).integral_incidence hk)
  have hOffN : C (∑ i, integerIndicator (ON i)) = ∑ i, integerIndicator (AN i) := by
    rw [map_sum]
    exact sum_congr rfl (fun i _ => (hON i).integral_incidence hk)
  have hOnP : C (∑ i, integerIndicator (BP i)) =
      (∑ i, integerIndicator (AP i)) + ∑ i, integerIndicator ((sp i).powersetCard 2) := by
    rw [map_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(hBP i).integral_incidence hk, integerIndicator_union (hAP i).disjoint]
  have hOnN : C (∑ i, integerIndicator (BN i)) =
      (∑ i, integerIndicator (AN i)) + ∑ i, integerIndicator ((sn i).powersetCard 2) := by
    rw [map_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(hBN i).integral_incidence hk, integerIndicator_union (hAN i).disjoint]
  have hPortN : C (∑ j, Pi.single (fN j).2.val 1) =
      ∑ j, integerIndicator ((fN j).2.val.powersetCard 2) := by
    rw [map_sum]
    apply sum_congr rfl
    intro j hj
    rw [integralCliqueIncidence_single k ((hH j).left_card), ← integerIndicator_eq_sum_single]
  have hPortP : C (∑ j, Pi.single (fP j).2.val 1) =
      ∑ j, integerIndicator ((fP j).2.val.powersetCard 2) := by
    rw [map_sum]
    apply sum_congr rfl
    intro j hj
    rw [integralCliqueIncidence_single k ((hH j).right_card), ← integerIndicator_eq_sum_single]
  have hLeft : C (∑ j, integerIndicator (HL j)) = (∑ j, integerIndicator (H j)) +
      (∑ j, integerIndicator ((fN j).2.val.powersetCard 2)) - ∑ j, Pi.single (edge j) 1 := by
    rw [map_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => (hH j).left_integral_incidence hk (hHL j))
  have hRight : C (∑ j, integerIndicator (HR j)) = (∑ j, integerIndicator (H j)) +
      (∑ j, integerIndicator ((fP j).2.val.powersetCard 2)) - ∑ j, Pi.single (edge j) 1 := by
    rw [map_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => (hH j).symm.left_integral_incidence hk (hHR j))
  let wOff := (∑ i, integerIndicator (OP i)) +
    ((∑ i, integerIndicator (BN i)) - ∑ j, Pi.single (fN j).2.val 1) +
      ∑ j, integerIndicator (HL j)
  let wOn := (∑ i, integerIndicator (ON i)) +
    ((∑ i, integerIndicator (BP i)) - ∑ j, Pi.single (fP j).2.val 1) +
      ∑ j, integerIndicator (HR j)
  have hnOff (b : Finset α) : 0 ≤ wOff b := by
    exact add_nonneg (add_nonneg (integerIndicator_sum_nonneg OP b)
      (nonnegative_selected_remainder BN fN b)) (integerIndicator_sum_nonneg HL b)
  have hnOn (b : Finset α) : 0 ≤ wOn b := by
    exact add_nonneg (add_nonneg (integerIndicator_sum_nonneg ON b)
      (nonnegative_selected_remainder BP fP b)) (integerIndicator_sum_nonneg HR b)
  have hOff : C wOff = integerIndicator A := by
    dsimp only [wOff]
    rw [map_add, map_add, map_sub, hOffP, hOnN, hPortN, hLeft, ← hnegative, hAtotal]
    abel
  have hOn : C wOn = integerIndicator (A ∪ L) := by
    dsimp only [wOn]
    rw [map_add, map_add, map_sub, hOffN, hOnP, hPortP, hRight, ← hnegative,
      integerIndicator_union hAL, hAtotal, ← hbalance]
    abel
  exact ⟨exists_pairDecomposition_of_nonnegative_incidence hA wOff (fun b _ => hnOff b) hOff,
    exists_pairDecomposition_of_nonnegative_incidence
      (fun e he => (mem_union.mp he).elim (hA e) (hL e)) wOn (fun b _ => hnOn b) hOn⟩

end ExistenceOfSteinerSystems
