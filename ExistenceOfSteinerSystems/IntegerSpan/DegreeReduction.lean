/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.Divisibility
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Removing the degrees of a divisible integer vector

After the total weight is made zero, the degree multipliers sum to zero.
Clique differences then remove the degrees by transferring them to one fixed vertex.
The degree multipliers are bounded by the absolute degrees, which sum to at most twice the total
absolute weight, so the number of cliques used is linear in the total absolute weight.

## Main statements

* `exists_hasBoundedCliqueCombination_edgeDegree_sub_eq_zero`: clique differences remove every
  degree while keeping total weight zero.
* `exists_hasBoundedCliqueCombination_sub_diag_eq_zero_edgeDegree_eq_zero`: every divisible vector
  differs from a combination of at most `9 * totalAbsEdgeWeight w` cliques by a loop-free
  zero-degree vector.
-/

public section

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α]

/-- The degree multipliers of a loop-free vector of total weight zero sum to zero. -/
private lemma sum_eq_zero_of_edgeDegree_eq_mul {q : ℕ} (hq : 2 ≤ q)
    (w : Sym2 α → ℤ) (hdiag : ∀ v, w s(v, v) = 0) (hzero : totalEdgeWeight w = 0)
    (t : α → ℤ) (ht : ∀ v, edgeDegree w v = ((q - 1 : ℕ) : ℤ) * t v) :
    ∑ v, t v = 0 := by
  have hq' : 0 < ((q - 1 : ℕ) : ℤ) := by exact_mod_cast (by grind : 0 < q - 1)
  apply (mul_eq_zero.mp ?_).resolve_left hq'.ne'
  rw [mul_sum]
  simp_rw [← ht]
  rw [sum_edgeDegree_eq_twice_totalEdgeWeight w hdiag, hzero, mul_zero]

/-- The scaled degree multipliers sum to at most twice the total absolute weight. -/
private lemma sum_natAbs_mul_le_of_edgeDegree_eq_mul {q : ℕ} (w : Sym2 α → ℤ) (t : α → ℤ)
    (ht : ∀ v, edgeDegree w v = ((q - 1 : ℕ) : ℤ) * t v) :
    ∑ v, (t v).natAbs * (q - 1) ≤ 2 * totalAbsEdgeWeight w := by
  have hta (v : α) : (t v).natAbs * (q - 1) = (edgeDegree w v).natAbs := by
    rw [ht, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  simp_rw [hta]
  exact sum_natAbs_edgeDegree_le w

variable [DecidableEq α]

/-- A zero-sum combination of transfers has the prescribed degree at every vertex. -/
private lemma edgeDegree_sum_smul_of_transfer (d : ℤ) (c : α)
    (z : α → Sym2 α → ℤ)
    (hz : ∀ a v, edgeDegree (z a) v = (if v = a then d else 0) - if v = c then d else 0)
    (t : α → ℤ) (ht : ∑ a, t a = 0) (v : α) :
    edgeDegree (∑ a, t a • z a) v = d * t v := by
  classical
  simp only [edgeDegree_sum, edgeDegree_smul, hz, mul_sub, sum_sub_distrib]
  rw [← sum_mul, ht, zero_mul, sub_zero]
  simp [mul_ite, mul_comm]

/-- Clique differences remove every degree while preserving total weight zero. Both the number of
cliques and the total absolute weight of the subtracted vector are at most four times the total
absolute weight. -/
lemma exists_hasBoundedCliqueCombination_edgeDegree_sub_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 1 ≤ Fintype.card α) (c : α) (w : Sym2 α → ℤ)
    (hw : IsCliqueDivisibleVector q w) (hzero : totalEdgeWeight w = 0) :
    ∃ z, HasBoundedCliqueCombination q (4 * totalAbsEdgeWeight w) z ∧
      totalAbsEdgeWeight z ≤ 4 * totalAbsEdgeWeight w ∧ totalEdgeWeight z = 0 ∧
      ∀ v, edgeDegree (w - z) v = 0 := by
  obtain ⟨hdiag, hdegree, _⟩ := hw
  choose t ht using hdegree
  have hsum : ∑ v, t v = 0 := sum_eq_zero_of_edgeDegree_eq_mul hq w hdiag hzero t ht
  have hdeg := sum_natAbs_mul_le_of_edgeDegree_eq_mul w t ht
  choose z hz hznorm hzt hzd using
    exists_hasBoundedCliqueCombination_edgeDegree_eq (by grind : 1 ≤ q) hcard
  refine ⟨∑ a, t a • z a c, ?_, ?_, ?_, ?_⟩
  · apply (HasBoundedCliqueCombination.sum univ (fun a _ ↦ (hz a c).smul (t a))).mono
    rw [← sum_mul]
    grw [sum_le_sum (fun a _ ↦ Nat.le_mul_of_pos_right (t a).natAbs (by grind : 0 < q - 1)),
      hdeg]
    grind
  · calc totalAbsEdgeWeight (∑ a, t a • z a c) ≤ ∑ a, (t a).natAbs * (2 * (q - 1)) := by
          grw [totalAbsEdgeWeight_sum_le univ (fun a ↦ t a • z a c)]
          apply sum_le_sum
          intro a _
          rw [totalAbsEdgeWeight_smul]
          exact Nat.mul_le_mul_left _ (hznorm a c)
      _ = 2 * ∑ a, (t a).natAbs * (q - 1) := by
          rw [mul_sum]
          congr with a
          exact mul_left_comm _ _ _
      _ ≤ 4 * totalAbsEdgeWeight w := by grind
  · simp [totalEdgeWeight_sum, totalEdgeWeight_smul, hzt]
  · intro v
    rw [edgeDegree_sub, edgeDegree_sum_smul_of_transfer _ c (fun a ↦ z a c)
      (fun a ↦ hzd a c) t hsum, ht, sub_self]

/-- Every divisible vector differs from a combination of at most `9 * totalAbsEdgeWeight w`
cliques by a loop-free zero-degree vector of total absolute weight at most
`10 * totalAbsEdgeWeight w`. -/
lemma exists_hasBoundedCliqueCombination_sub_diag_eq_zero_edgeDegree_eq_zero {q : ℕ}
    (hq : 2 ≤ q) (hcard : q + 1 ≤ Fintype.card α) (c : α) (w : Sym2 α → ℤ)
    (hw : IsCliqueDivisibleVector q w) :
    ∃ z, HasBoundedCliqueCombination q (9 * totalAbsEdgeWeight w) z ∧
      totalAbsEdgeWeight (w - z) ≤ 10 * totalAbsEdgeWeight w ∧
      (∀ v, (w - z) s(v, v) = 0) ∧ ∀ v, edgeDegree (w - z) v = 0 := by
  obtain ⟨hdiag, hdegree, hweight⟩ := hw
  obtain ⟨z, hz, hznorm, hzt⟩ := exists_hasBoundedCliqueCombination_totalEdgeWeight_sub_eq_zero
    hq (by grind : q ≤ Fintype.card α) hweight
  have hsub : IsCliqueDivisibleVector q (w - z) :=
    IsCliqueDivisibleVector.sub ⟨hdiag, hdegree, hweight⟩
      (isCliqueDivisibleVector_of_mem_cliqueSpan hz.mem_cliqueSpan)
  have hwz : totalAbsEdgeWeight (w - z) ≤ 2 * totalAbsEdgeWeight w := by
    grw [totalAbsEdgeWeight_sub_le, hznorm]
    grind
  obtain ⟨u, hu, hunorm, _, hud⟩ :=
    exists_hasBoundedCliqueCombination_edgeDegree_sub_eq_zero hq hcard c (w - z) hsub hzt
  obtain ⟨hdiag', _, _⟩ := hsub.sub (isCliqueDivisibleVector_of_mem_cliqueSpan hu.mem_cliqueSpan)
  refine ⟨z + u, (hz.add hu).mono ?_, ?_, ?_⟩
  · grw [hwz]
    grind
  · rw [← sub_sub]
    grw [totalAbsEdgeWeight_sub_le, hunorm, hwz]
    grind
  · rw [← sub_sub]
    exact ⟨hdiag', hud⟩

end SimpleGraph
