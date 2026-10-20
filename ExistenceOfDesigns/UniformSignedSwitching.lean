/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformHinge
public import ExistenceOfDesigns.UniformBoosterBase
public import ExistenceOfDesigns.SignedCliqueSwitching
public import ExistenceOfDesigns.UniformSignedAlgebra

/-! # Signed clique switching

Incidence vectors verify the two decompositions of the finite absorber.
Distinct ports make the subtracted block occurrences nonnegative.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α I J : Type*} [DecidableEq α] [Fintype α] [Fintype I] [Fintype J]

lemma IsCliqueHinge.left_integral_incidence {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    {s t e : Finset α} {H B : Finset (Finset α)} (h : IsCliqueHinge r k s t e H)
    (hB : IsDecomposition r k (H ∪ (s.powersetCard r).erase e) B) :
    integralCliqueIncidence r k (integerIndicator B) =
      integerIndicator H + integerIndicator (s.powersetCard r) - Pi.single e 1 := by
  have he : e ∈ s.powersetCard r := by
    have hmem : e ∈ s.powersetCard r ∩ t.powersetCard r := by
      rw [h.intersection]; simp
    exact (mem_inter.mp hmem).1
  have hd : Disjoint H ((s.powersetCard r).erase e) :=
    h.disjoint.mono_right ((erase_subset _ _).trans subset_union_left)
  rw [hB.integral_incidence hr hrk, integerIndicator_union hd, integerIndicator_erase he]
  abel

omit [Fintype α] in
/-- The two global switching states. Every negative root incidence gets a
hinge, while distinct positive ports account for the matched positive incidences. -/
theorem signed_clique_switching [Finite α] {P N : Type*} [Fintype P] [Fintype N]
    (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (sp : P → Finset α) (sn : N → Finset α)
    (AP : P → Finset (Finset α)) (AN : N → Finset (Finset α))
    (hAP : ∀ i, IsOrthogonalBooster r k (sp i) (AP i))
    (hAN : ∀ i, IsOrthogonalBooster r k (sn i) (AN i))
    (BP : P → Finset (Finset α)) (BN : N → Finset (Finset α))
    (hBP : ∀ i, IsDecomposition r k (AP i ∪ (sp i).powersetCard r) (BP i))
    (hBN : ∀ i, IsDecomposition r k (AN i ∪ (sn i).powersetCard r) (BN i))
    (fP : J ↪ (Σ i : P, {b : Finset α // b ∈ BP i}))
    (fN : J ↪ (Σ i : N, {b : Finset α // b ∈ BN i}))
    (edge : J → Finset α) (H : J → Finset (Finset α))
    (hH : ∀ j, IsCliqueHinge r k (fN j).2.val (fP j).2.val (edge j) (H j))
    (A L : Finset (Finset α)) (hA : Pseudorandom.IsUniform A r)
    (hL : Pseudorandom.IsUniform L r) (hAL : Disjoint A L)
    (hAtotal : integerIndicator A =
      (∑ i, integerIndicator (AP i)) + (∑ i, integerIndicator (AN i)) +
        ∑ j, integerIndicator (H j))
    (hnegative : (∑ i, integerIndicator ((sn i).powersetCard r)) =
      ∑ j, Pi.single (edge j) 1)
    (hbalance : (∑ i, integerIndicator ((sp i).powersetCard r)) -
      (∑ i, integerIndicator ((sn i).powersetCard r)) = integerIndicator L) :
    (∃ B, IsDecomposition r k A B) ∧
      ∃ B, IsDecomposition r k (A ∪ L) B := by
  let := Fintype.ofFinite α
  classical
  choose OP hOP using fun i => (hAP i).off
  choose ON hON using fun i => (hAN i).off
  choose HL hHL using fun j => (hH j).left
  choose HR hHR using fun j => (hH j).right
  let C := integralCliqueIncidence (α := α) r k
  have hOffP : C (∑ i, integerIndicator (OP i)) = ∑ i, integerIndicator (AP i) := by
    rw [map_sum]
    exact sum_congr rfl (fun i _ => (hOP i).integral_incidence hr hrk)
  have hOffN : C (∑ i, integerIndicator (ON i)) = ∑ i, integerIndicator (AN i) := by
    rw [map_sum]
    exact sum_congr rfl (fun i _ => (hON i).integral_incidence hr hrk)
  have hOnP : C (∑ i, integerIndicator (BP i)) =
      (∑ i, integerIndicator (AP i)) + ∑ i, integerIndicator ((sp i).powersetCard r) := by
    rw [map_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(hBP i).integral_incidence hr hrk, integerIndicator_union (hAP i).disjoint]
  have hOnN : C (∑ i, integerIndicator (BN i)) =
      (∑ i, integerIndicator (AN i)) + ∑ i, integerIndicator ((sn i).powersetCard r) := by
    rw [map_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(hBN i).integral_incidence hr hrk, integerIndicator_union (hAN i).disjoint]
  have hPortN : C (∑ j, Pi.single (fN j).2.val 1) =
      ∑ j, integerIndicator ((fN j).2.val.powersetCard r) := by
    rw [map_sum]
    apply sum_congr rfl
    intro j hj
    rw [integralCliqueIncidence_single r k ((hH j).left_card), ← integerIndicator_eq_sum_single]
  have hPortP : C (∑ j, Pi.single (fP j).2.val 1) =
      ∑ j, integerIndicator ((fP j).2.val.powersetCard r) := by
    rw [map_sum]
    apply sum_congr rfl
    intro j hj
    rw [integralCliqueIncidence_single r k ((hH j).right_card), ← integerIndicator_eq_sum_single]
  have hLeft : C (∑ j, integerIndicator (HL j)) = (∑ j, integerIndicator (H j)) +
      (∑ j, integerIndicator ((fN j).2.val.powersetCard r)) - ∑ j, Pi.single (edge j) 1 := by
    rw [map_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => (hH j).left_integral_incidence hr hrk (hHL j))
  have hRight : C (∑ j, integerIndicator (HR j)) = (∑ j, integerIndicator (H j)) +
      (∑ j, integerIndicator ((fP j).2.val.powersetCard r)) - ∑ j, Pi.single (edge j) 1 := by
    rw [map_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => (hH j).symm.left_integral_incidence hr hrk (hHR j))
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
  exact ⟨exists_decomposition_of_nonnegative_incidence hA wOff (fun b _ => hnOff b) hOff,
    exists_decomposition_of_nonnegative_incidence
      (fun e he => (mem_union.mp he).elim (hA e) (hL e)) wOn (fun b _ => hnOn b) hOn⟩

end ExistenceOfDesigns.Uniform
