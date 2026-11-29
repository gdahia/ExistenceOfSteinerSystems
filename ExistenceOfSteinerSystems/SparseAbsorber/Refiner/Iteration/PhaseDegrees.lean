/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ExtensionComposition
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabeledCounts
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.PoolPartition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

/-!
# Degree bookkeeping for the three finite refinement phases

## Main statements

* `star_phase_degree_budget`: the star-phase degree is linear in the current maximum degree.
* `three_phase_degree_budget`: the degrees of the three phases add up to a linear bound.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma labeled_pair_degree_le_of_subset (p : ι → Finset α) {E F : Finset ι}
    (h : E ⊆ F) (v : α) : labeledPairDegree p E v ≤ labeledPairDegree p F v :=
  card_le_card (filter_subset_filter _ h)

lemma refiner_remainder_degree_le {k : ℕ} {p : ι → Finset α}
    {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledPairRefinerWithRemainder k p R X Y H)
    {d r : ℕ} (hd : ∀ v, labeledPairDegree p X v ≤ d)
    (hr : ∀ v, labeledPairDegree p R v ≤ r) :
    ∀ v, labeledPairDegree p Y v ≤ d + r := by
  intro v
  exact (labeled_pair_degree_le_of_subset p h.remainder_subset v).trans
    ((labeledPairDegree_union_le _ _ _ _).trans (Nat.add_le_add (hd v) (hr v)))

omit [DecidableEq ι] in
lemma edge_push_degree_budget {p : ι → Finset α} {X : Finset ι}
    {S U : Finset α} {k M d : ℕ}
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2)
    (hd : ∀ v, labeledPairDegree p X v ≤ d)
    (hpool : S.card ≤ 8 * U.card) (hU : 0 < U.card) (v : α) :
    M * (k - 1) * (labeledPairDegree p X v + X.card * (k - 2) / U.card + 1) ≤
      (M * (k - 1) * (8 * (k - 2) + 2)) * (d + 1) := by
  have hcard := labeled_pair_card_le_degree p X S d hs (fun v _ => hd v)
  have havg := refiner_pool_average_le (c := k - 2) hcard hpool hU
  have hv := hd v
  calc
    _ ≤ M * (k - 1) * ((8 * (k - 2) + 2) * (d + 1)) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ = _ := by ring

omit [DecidableEq ι] in
lemma star_phase_degree_budget {p : ι → Finset α} {X : Finset ι}
    {S W : Finset α} {C d : ℕ}
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2)
    (hd : ∀ v, labeledPairDegree p X v ≤ d)
    (hpool : S.card ≤ 8 * W.card) (hW : 0 < W.card) (v : α) :
    C * (labeledPairDegree p X v + X.card / W.card + 1) ≤ 10 * C * (d + 1) := by
  have hcard := labeled_pair_card_le_degree p X S d hs (fun v _ => hd v)
  have havg : X.card / W.card ≤ 8 * d := by
    simpa using refiner_pool_average_le (c := 1) hcard hpool hW
  have hv := hd v
  calc
    _ ≤ C * (10 * (d + 1)) := by
      apply Nat.mul_le_mul_left
      omega
    _ = _ := by ring

lemma three_phase_degree_budget (E T q d : ℕ) :
    E * (d + 1) + 10 * T * ((E + 1) * (d + 1) + 1) +
      q * ((E + 1) * (d + 1) + 10 * T * ((E + 1) * (d + 1) + 1)) ≤
      (E + 10 * T * (E + 2) + q * (E + 1 + 10 * T * (E + 2))) * (d + 1) := by
  have hbase : (E + 1) * (d + 1) + 1 ≤ (E + 2) * (d + 1) := by nlinarith
  have hstar := Nat.mul_le_mul_left (10 * T) hbase
  have hlast := Nat.mul_le_mul_left q (Nat.add_le_add_left hstar ((E + 1) * (d + 1)))
  calc
    _ ≤ E * (d + 1) + 10 * T * ((E + 2) * (d + 1)) +
      q * ((E + 1) * (d + 1) + 10 * T * ((E + 2) * (d + 1))) := by omega
    _ = _ := by ring

end ExistenceOfSteinerSystems
