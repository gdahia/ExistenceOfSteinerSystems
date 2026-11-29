/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Degrees of integer edge vectors

The degree of an integer edge vector is the sum of the coefficients incident with a
vertex. Clique differences transfer degree between two specified vertices. The total absolute
weight measures the size of the vectors produced along the way.

## Main definitions

* `edgeDegree`: the degree of an integer edge vector at a vertex.
* `totalEdgeWeight`: the total weight of an integer edge vector.
* `totalAbsEdgeWeight`: the total absolute weight of an integer edge vector.

## Main statements

* `sum_natAbs_edgeDegree_le`: the absolute degrees sum to at most twice the total absolute weight.
* `edgeDegree_cliqueVector_sub_cliqueVector`: replacing one vertex of a clique transfers degree
  between the two vertices.
* `exists_hasBoundedCliqueCombination_edgeDegree_eq`: a difference of two cliques transfers one
  unit of divisible degree.
-/

public section

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α]

/-- The degree of an integer edge vector at a vertex. Diagonal coefficients are included. -/
@[expose] def edgeDegree (w : Sym2 α → ℤ) (v : α) : ℤ := ∑ x, w s(v, x)

/-- The total weight of an integer edge vector. -/
@[expose] def totalEdgeWeight (w : Sym2 α → ℤ) : ℤ := ∑ e, w e

@[simp] lemma edgeDegree_zero (v : α) : edgeDegree (0 : Sym2 α → ℤ) v = 0 := by
  simp [edgeDegree]

@[simp] lemma edgeDegree_add (w z : Sym2 α → ℤ) (v : α) :
    edgeDegree (w + z) v = edgeDegree w v + edgeDegree z v := by
  simp [edgeDegree, sum_add_distrib]

@[simp] lemma edgeDegree_sub (w z : Sym2 α → ℤ) (v : α) :
    edgeDegree (w - z) v = edgeDegree w v - edgeDegree z v := by
  simp [edgeDegree, sum_sub_distrib]

lemma edgeDegree_smul (m : ℤ) (w : Sym2 α → ℤ) (v : α) :
    edgeDegree (m • w) v = m * edgeDegree w v := by
  simp [edgeDegree, mul_sum]

lemma edgeDegree_sum {ι : Type*} (s : Finset ι) (w : ι → Sym2 α → ℤ) (v : α) :
    edgeDegree (∑ i ∈ s, w i) v = ∑ i ∈ s, edgeDegree (w i) v := by
  simp only [edgeDegree, Finset.sum_apply]
  rw [sum_comm]

@[simp] lemma totalEdgeWeight_zero : totalEdgeWeight (0 : Sym2 α → ℤ) = 0 := by
  simp [totalEdgeWeight]

@[simp] lemma totalEdgeWeight_add (w z : Sym2 α → ℤ) :
    totalEdgeWeight (w + z) = totalEdgeWeight w + totalEdgeWeight z := by
  simp [totalEdgeWeight, sum_add_distrib]

@[simp] lemma totalEdgeWeight_sub (w z : Sym2 α → ℤ) :
    totalEdgeWeight (w - z) = totalEdgeWeight w - totalEdgeWeight z := by
  simp [totalEdgeWeight, sum_sub_distrib]

lemma totalEdgeWeight_smul (m : ℤ) (w : Sym2 α → ℤ) :
    totalEdgeWeight (m • w) = m * totalEdgeWeight w := by
  simp [totalEdgeWeight, mul_sum]

lemma totalEdgeWeight_sum {ι : Type*} (s : Finset ι) (w : ι → Sym2 α → ℤ) :
    totalEdgeWeight (∑ i ∈ s, w i) = ∑ i ∈ s, totalEdgeWeight (w i) := by
  simp only [totalEdgeWeight, Finset.sum_apply]
  rw [sum_comm]

/-- The total absolute weight of an integer edge vector. -/
def totalAbsEdgeWeight (w : Sym2 α → ℤ) : ℕ := ∑ e, (w e).natAbs

lemma totalAbsEdgeWeight_add_le (w z : Sym2 α → ℤ) :
    totalAbsEdgeWeight (w + z) ≤ totalAbsEdgeWeight w + totalAbsEdgeWeight z := by
  rw [totalAbsEdgeWeight, totalAbsEdgeWeight, totalAbsEdgeWeight, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  exact Int.natAbs_add_le _ _

@[simp] lemma totalAbsEdgeWeight_neg (w : Sym2 α → ℤ) :
    totalAbsEdgeWeight (-w) = totalAbsEdgeWeight w := by
  simp [totalAbsEdgeWeight]

lemma totalAbsEdgeWeight_sub_le (w z : Sym2 α → ℤ) :
    totalAbsEdgeWeight (w - z) ≤ totalAbsEdgeWeight w + totalAbsEdgeWeight z := by
  simpa [sub_eq_add_neg] using totalAbsEdgeWeight_add_le w (-z)

lemma totalAbsEdgeWeight_smul (m : ℤ) (w : Sym2 α → ℤ) :
    totalAbsEdgeWeight (m • w) = m.natAbs * totalAbsEdgeWeight w := by
  simp [totalAbsEdgeWeight, Int.natAbs_mul, mul_sum]

lemma totalAbsEdgeWeight_sum_le {ι : Type*} (s : Finset ι) (w : ι → Sym2 α → ℤ) :
    totalAbsEdgeWeight (∑ i ∈ s, w i) ≤ ∑ i ∈ s, totalAbsEdgeWeight (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totalAbsEdgeWeight]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (totalAbsEdgeWeight_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma sum_natAbs_le_totalAbsEdgeWeight (w : Sym2 α → ℤ) (s : Finset (Sym2 α)) :
    ∑ e ∈ s, (w e).natAbs ≤ totalAbsEdgeWeight w :=
  sum_le_sum_of_subset (subset_univ s)

lemma natAbs_totalEdgeWeight_le (w : Sym2 α → ℤ) :
    (totalEdgeWeight w).natAbs ≤ totalAbsEdgeWeight w :=
  Int.natAbs_sum_le _ _

/-- For a nonnegative vector the total absolute weight is the total weight. -/
lemma natCast_totalAbsEdgeWeight_of_nonneg {w : Sym2 α → ℤ} (hw : ∀ e, 0 ≤ w e) :
    (totalAbsEdgeWeight w : ℤ) = totalEdgeWeight w := by
  simp only [totalAbsEdgeWeight, totalEdgeWeight, Nat.cast_sum]
  congr with e
  exact Int.natAbs_of_nonneg (hw e)

variable [DecidableEq α]

lemma edgeDegree_cliqueVector (s : Finset α) (v : α) :
    edgeDegree (cliqueVector s) v = if v ∈ s then (s.card - 1 : ℕ) else 0 := by
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv, ← card_erase_of_mem hv]
    simp only [edgeDegree, cliqueVector, mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
      hv, true_and, sum_boole]
    congr 2
    ext x
    simp [ne_comm, and_comm]
  · simp [edgeDegree, cliqueVector, Sym2.mk_isDiag_iff, hv]

@[simp] private lemma totalEdgeWeight_edgeVector (a b : α) :
    totalEdgeWeight (edgeVector a b) = if a = b then 0 else 1 := by
  by_cases hab : a = b <;> simp [totalEdgeWeight, edgeVector, hab]

/-- A clique has one unit of weight on each of its unordered pairs. -/
lemma totalEdgeWeight_cliqueVector (s : Finset α) :
    totalEdgeWeight (cliqueVector s) = s.card.choose 2 := by
  induction s using Finset.induction_on with
  | empty => simp [totalEdgeWeight, cliqueVector]
  | @insert a s ha ih =>
    rw [cliqueVector_insert ha, totalEdgeWeight_add, totalEdgeWeight_sum, ih,
      card_insert_of_notMem ha, Nat.choose_succ_succ]
    simp [sum_ite, filter_ne, ha, add_comm]

/-- An unordered pair has its two orientations as ordered representatives. -/
private lemma filter_mk_eq_pair (a b : α) :
    (univ.filter (fun (x, y) ↦ s(x, y) = s(a, b))) = {(a, b), (b, a)} := by
  ext ⟨x, y⟩
  simp

omit [DecidableEq α] in
/-- For loop-free vectors the sum of degrees counts each edge weight twice. -/
lemma sum_edgeDegree_eq_twice_totalEdgeWeight (w : Sym2 α → ℤ)
    (hdiag : ∀ v, w s(v, v) = 0) :
    ∑ v, edgeDegree w v = 2 * totalEdgeWeight w := by
  classical
  simp only [edgeDegree, totalEdgeWeight, mul_sum]
  rw [← sum_product', univ_product_univ,
    ← sum_fiberwise' (univ : Finset (α × α)) (fun (x, y) ↦ s(x, y)) w]
  congr 1 with e
  induction e using Sym2.ind with
  | _ a b =>
    rw [filter_mk_eq_pair]
    by_cases hab : a = b
    · subst b
      simp [hdiag]
    · simp [hab, two_mul]

omit [DecidableEq α] in
/-- Summing a nonnegative function over the ordered pairs counts each edge at most twice. -/
private lemma sum_sum_apply_mk_le (f : Sym2 α → ℕ) : ∑ v, ∑ x, f s(v, x) ≤ 2 * ∑ e, f e := by
  classical
  rw [← sum_product', univ_product_univ,
    ← sum_fiberwise' (univ : Finset (α × α)) (fun (x, y) ↦ s(x, y)) f, mul_sum]
  apply sum_le_sum
  intro e _
  induction e using Sym2.ind with
  | _ a b =>
    rw [filter_mk_eq_pair, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ card_le_two

omit [DecidableEq α] in
/-- The absolute degrees sum to at most twice the total absolute weight. -/
lemma sum_natAbs_edgeDegree_le (w : Sym2 α → ℤ) :
    ∑ v, (edgeDegree w v).natAbs ≤ 2 * totalAbsEdgeWeight w := by
  calc ∑ v, (edgeDegree w v).natAbs ≤ ∑ v, ∑ x, (w s(v, x)).natAbs := by
        apply sum_le_sum
        intro v _
        exact Int.natAbs_sum_le _ _
    _ ≤ 2 * totalAbsEdgeWeight w := sum_sum_apply_mk_le (fun e ↦ (w e).natAbs)

omit [DecidableEq α] in
/-- The absolute weights of the edges at one vertex sum to at most the total absolute weight. -/
lemma sum_natAbs_apply_mk_le (w : Sym2 α → ℤ) (a : α) :
    ∑ x, (w s(a, x)).natAbs ≤ totalAbsEdgeWeight w := by
  classical
  rw [← sum_image (f := fun e ↦ (w e).natAbs) (fun x _ y _ h ↦ Sym2.congr_right.mp h)]
  exact sum_natAbs_le_totalAbsEdgeWeight w _

lemma totalAbsEdgeWeight_edgeVector_le (a b : α) : totalAbsEdgeWeight (edgeVector a b) ≤ 1 := by
  have h := natCast_totalAbsEdgeWeight_of_nonneg (w := edgeVector a b)
    (fun e ↦ by grind [edgeVector])
  rw [totalEdgeWeight_edgeVector] at h
  grind

lemma totalAbsEdgeWeight_cliqueVector (s : Finset α) :
    totalAbsEdgeWeight (cliqueVector s) = s.card.choose 2 := by
  exact_mod_cast (natCast_totalAbsEdgeWeight_of_nonneg (fun e ↦ by grind [cliqueVector])).trans
    (totalEdgeWeight_cliqueVector s)

/-- Replacing one vertex of a clique transfers degree between the two vertices. -/
lemma edgeDegree_cliqueVector_sub_cliqueVector {S : Finset α} {a c : α}
    (ha : a ∉ S) (hc : c ∉ S) (v : α) :
    edgeDegree (cliqueVector (insert a S) - cliqueVector (insert c S)) v =
      (if v = a then (S.card : ℤ) else 0) - if v = c then (S.card : ℤ) else 0 := by
  rw [edgeDegree_sub, edgeDegree_cliqueVector, edgeDegree_cliqueVector,
    card_insert_of_notMem ha, card_insert_of_notMem hc]
  simp only [Nat.add_sub_cancel, mem_insert]
  grind

/-- Replacing one vertex of a clique preserves its total edge weight. -/
private lemma totalEdgeWeight_cliqueVector_sub_cliqueVector {S : Finset α} {a c : α}
    (ha : a ∉ S) (hc : c ∉ S) :
    totalEdgeWeight (cliqueVector (insert a S) - cliqueVector (insert c S)) = 0 := by
  simp [totalEdgeWeight_cliqueVector, card_insert_of_notMem ha, card_insert_of_notMem hc]

/-- Replacing one vertex of a clique changes the weight of at most `2 * S.card` edges. -/
private lemma totalAbsEdgeWeight_cliqueVector_sub_cliqueVector_le {S : Finset α} {a c : α}
    (ha : a ∉ S) (hc : c ∉ S) :
    totalAbsEdgeWeight (cliqueVector (insert a S) - cliqueVector (insert c S)) ≤ 2 * S.card := by
  rw [cliqueVector_insert ha, cliqueVector_insert hc, add_sub_add_left_eq_sub]
  grw [totalAbsEdgeWeight_sub_le, totalAbsEdgeWeight_sum_le S (edgeVector a),
    totalAbsEdgeWeight_sum_le S (edgeVector c),
    sum_le_card_nsmul S _ 1 (fun b _ ↦ totalAbsEdgeWeight_edgeVector_le a b),
    sum_le_card_nsmul S _ 1 (fun b _ ↦ totalAbsEdgeWeight_edgeVector_le c b)]
  simp [two_mul]

/-- A difference of two cliques transfers one unit of divisible degree. -/
lemma exists_hasBoundedCliqueCombination_edgeDegree_eq {q : ℕ} (hq : 1 ≤ q)
    (hcard : q + 1 ≤ Fintype.card α) (a c : α) :
    ∃ w, HasBoundedCliqueCombination q 2 w ∧ totalAbsEdgeWeight w ≤ 2 * (q - 1) ∧
      totalEdgeWeight w = 0 ∧ ∀ v, edgeDegree w v = (if v = a then ((q - 1 : ℕ) : ℤ) else 0) -
        if v = c then ((q - 1 : ℕ) : ℤ) else 0 := by
  by_cases hac : a = c
  · subst a
    exact ⟨0, HasBoundedCliqueCombination.zero q 2, by simp [totalAbsEdgeWeight], by simp,
      by simp⟩
  have havailable : q - 1 ≤ ({a, c} : Finset α)ᶜ.card := by
    rw [card_compl, card_pair hac]
    grind
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq havailable
  have ha : a ∉ S := notMem_subset hS (by simp)
  have hc : c ∉ S := notMem_subset hS (by simp)
  refine ⟨cliqueVector (insert a S) - cliqueVector (insert c S), ?_,
    hScard ▸ totalAbsEdgeWeight_cliqueVector_sub_cliqueVector_le ha hc,
    totalEdgeWeight_cliqueVector_sub_cliqueVector ha hc, ?_⟩
  · apply HasBoundedCliqueCombination.sub (M := 1) (M' := 1) <;>
      apply hasBoundedCliqueCombination_cliqueVector
    · rw [card_insert_of_notMem ha, hScard]
      grind
    · rw [card_insert_of_notMem hc, hScard]
      grind
  · intro v
    rw [edgeDegree_cliqueVector_sub_cliqueVector ha hc, hScard]

end SimpleGraph
