/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Alternating four-cycles and weighted stars

After eliminating edges away from two fixed vertices, the zero-degree equations
express the remaining vector as a difference of weighted stars.

## Main definitions

* `fourCycleVector`: the alternating edge vector on four specified vertices.
* `starVector`: the integer vector of a star with prescribed weights on its edges.

## Main statements

* `eq_starVector_sub_of_edgeDegree_eq_zero_of_supported_on_pair`: a zero-degree vector supported
  at two vertices is a difference of weighted stars.
* `hasBoundedCliqueCombination_of_edgeDegree_eq_zero_of_supported_on_pair`: such a vector is a
  combination of at most four times as many cliques as its total absolute weight at one of the two
  vertices.
-/

public section

namespace SimpleGraph

open Finset

variable {α : Type*} [DecidableEq α]

lemma edgeVector_comm (a b : α) : edgeVector a b = edgeVector b a := by
  funext e
  simp only [edgeVector, Sym2.eq_swap (a := b) (b := a), ne_comm]

@[simp] private lemma edgeVector_diag (a b v : α) : edgeVector a b s(v, v) = 0 := by
  simp only [edgeVector, Sym2.eq_iff]
  grind

/-- The alternating edge vector on four specified vertices. -/
@[expose] def fourCycleVector (a c i j : α) : Sym2 α → ℤ :=
  edgeVector i j + edgeVector a c - edgeVector i a - edgeVector j c

@[simp] lemma fourCycleVector_diag (a c i j v : α) : fourCycleVector a c i j s(v, v) = 0 := by
  simp [fourCycleVector]

variable [Fintype α]

private lemma edgeDegree_edgeVector {a b : α} (hab : a ≠ b) (v : α) :
    edgeDegree (edgeVector a b) v =
      (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  by_cases hva : v = a
  · subst v
    simp [edgeDegree, edgeVector, hab]
  · by_cases hvb : v = b
    · subst v
      simp [edgeDegree, edgeVector, hab, Ne.symm hab]
    · simp [edgeDegree, edgeVector, hva, hvb]

/-- Alternating four-cycles have zero degree at every vertex. -/
lemma edgeDegree_fourCycleVector {a c i j : α} (h : [a, c, i, j].Nodup) (v : α) :
    edgeDegree (fourCycleVector a c i j) v = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_false_eq_true, and_true, not_or] at h
  rw [fourCycleVector, edgeDegree_sub, edgeDegree_sub, edgeDegree_add,
    edgeDegree_edgeVector (by grind), edgeDegree_edgeVector (by grind),
    edgeDegree_edgeVector (by grind), edgeDegree_edgeVector (by grind)]
  grind

lemma hasBoundedCliqueCombination_fourCycleVector {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) {a c i j : α} (h : [a, c, i, j].Nodup) :
    HasBoundedCliqueCombination q 4 (fourCycleVector a c i j) :=
  hasBoundedCliqueCombination_four_cycle hq hcard h

/-- An alternating four-cycle has total absolute weight at most four. -/
lemma totalAbsEdgeWeight_fourCycleVector_le (a c i j : α) :
    totalAbsEdgeWeight (fourCycleVector a c i j) ≤ 4 := by
  have h₁ := totalAbsEdgeWeight_sub_le (edgeVector i j + edgeVector a c - edgeVector i a)
    (edgeVector j c)
  have h₂ := totalAbsEdgeWeight_sub_le (edgeVector i j + edgeVector a c) (edgeVector i a)
  have h₃ := totalAbsEdgeWeight_add_le (edgeVector i j) (edgeVector a c)
  grind [fourCycleVector, totalAbsEdgeWeight_edgeVector_le]

/-- The integer vector of a star with prescribed weights on its edges. -/
def starVector (a : α) (f : α → ℤ) : Sym2 α → ℤ := ∑ x, f x • edgeVector a x

private lemma starVector_eq_sum_smul_edgeVector (a : α) (f : α → ℤ) :
    starVector a f = ∑ x, f x • edgeVector x a := by
  unfold starVector
  congr 1 with x
  rw [edgeVector_comm]

private lemma starVector_apply (a : α) (f : α → ℤ) (x y : α) :
    starVector a f s(x, y) =
      (if x = a ∧ y ≠ a then f y else 0) + if y = a ∧ x ≠ a then f x else 0 := by
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      simp [starVector, edgeVector]
    · simp [starVector, edgeVector, hy, Ne.symm hy, ite_and, mul_ite]
  · by_cases hy : y = a
    · subst y
      simp [starVector, edgeVector, hx, Ne.symm hx, ite_and, mul_ite]
    · simp [starVector, edgeVector, hx, hy]

omit [DecidableEq α] in
private lemma sum_apply_mk_eq_edgeDegree (w : Sym2 α → ℤ) (v : α) :
    ∑ x, w s(x, v) = edgeDegree w v := by
  unfold edgeDegree
  congr 1 with x
  rw [Sym2.eq_swap]

omit [DecidableEq α] in
/-- Away from two supporting vertices, the degree has exactly two possible contributions. -/
private lemma edgeDegree_eq_add_of_supported_on_pair (w : Sym2 α → ℤ) {a c : α} (hac : a ≠ c)
    (haway : ∀ x y, x ≠ a → x ≠ c → y ≠ a → y ≠ c → w s(x, y) = 0)
    {x : α} (hxa : x ≠ a) (hxc : x ≠ c) :
    edgeDegree w x = w s(x, a) + w s(x, c) := by
  classical
  unfold edgeDegree
  trans ∑ y ∈ {a, c}, w s(x, y)
  · symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    apply haway x y hxa hxc <;> grind
  · simp [hac]

omit [DecidableEq α] in
/-- The edge between the two supporting vertices has zero weight. -/
private lemma apply_mk_eq_zero_of_edgeDegree_eq_zero_of_supported_on_pair
    (w : Sym2 α → ℤ) {a c : α} (hac : a ≠ c)
    (hdiag : ∀ v, w s(v, v) = 0) (hdegree : ∀ v, edgeDegree w v = 0)
    (haway : ∀ x y, x ≠ a → x ≠ c → y ≠ a → y ≠ c → w s(x, y) = 0) :
    w s(a, c) = 0 := by
  classical
  have hsum : ∑ x, (w s(x, a) + w s(x, c)) = 0 := by
    rw [sum_add_distrib, sum_apply_mk_eq_edgeDegree, sum_apply_mk_eq_edgeDegree,
      hdegree, hdegree, add_zero]
  have hpair : ∑ x, (w s(x, a) + w s(x, c)) = 2 * w s(a, c) := by
    trans ∑ x ∈ {a, c}, (w s(x, a) + w s(x, c))
    · symm
      apply sum_subset (subset_univ _)
      intro x _ hx
      rw [← edgeDegree_eq_add_of_supported_on_pair w hac haway (by grind) (by grind), hdegree]
    · simp [hac, hdiag, Sym2.eq_swap (a := c) (b := a), two_mul]
  grind

omit [DecidableEq α] in
/-- The weights from the two supporting vertices to any other vertex are opposites. -/
private lemma apply_mk_eq_neg_of_edgeDegree_eq_zero_of_supported_on_pair
    (w : Sym2 α → ℤ) {a c : α} (hac : a ≠ c)
    (hdiag : ∀ v, w s(v, v) = 0) (hdegree : ∀ v, edgeDegree w v = 0)
    (haway : ∀ x y, x ≠ a → x ≠ c → y ≠ a → y ≠ c → w s(x, y) = 0) (x : α) :
    w s(c, x) = -w s(a, x) := by
  have haczero := apply_mk_eq_zero_of_edgeDegree_eq_zero_of_supported_on_pair
    w hac hdiag hdegree haway
  by_cases hxa : x = a
  · subst x
    simp [hdiag, Sym2.eq_swap (a := c) (b := a), haczero]
  · by_cases hxc : x = c
    · subst x
      simp [hdiag, haczero]
    · have hx := edgeDegree_eq_add_of_supported_on_pair w hac haway hxa hxc
      rw [hdegree, Sym2.eq_swap (a := x) (b := a), Sym2.eq_swap (a := x) (b := c)] at hx
      grind

/-- A zero-degree vector supported at two vertices is a difference of weighted stars. -/
lemma eq_starVector_sub_of_edgeDegree_eq_zero_of_supported_on_pair
    (w : Sym2 α → ℤ) {a c : α} (hac : a ≠ c)
    (hdiag : ∀ v, w s(v, v) = 0) (hdegree : ∀ v, edgeDegree w v = 0)
    (haway : ∀ x y, x ≠ a → x ≠ c → y ≠ a → y ≠ c → w s(x, y) = 0) :
    w = starVector a (fun x ↦ w s(a, x)) - starVector c (fun x ↦ w s(a, x)) := by
  have haczero := apply_mk_eq_zero_of_edgeDegree_eq_zero_of_supported_on_pair
    w hac hdiag hdegree haway
  have hneg := apply_mk_eq_neg_of_edgeDegree_eq_zero_of_supported_on_pair
    w hac hdiag hdegree haway
  funext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Pi.sub_apply, starVector_apply]
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · subst y
        simp [hdiag, hac]
      · by_cases hyc : y = c
        · subst y
          simp [haczero, hdiag, hac, Ne.symm hac]
        · simp [hya, hyc, hac]
    · by_cases hxc : x = c
      · subst x
        grind
      · by_cases hya : y = a
        · subst y
          simp [hxa, hxc, hac, Sym2.eq_swap (a := x) (b := a)]
        · by_cases hyc : y = c
          · subst y
            simp [hxa, hxc, Ne.symm hac, Sym2.eq_swap (a := x) (b := c), hneg]
          · simp [hxa, hxc, hya, hyc, haway x y hxa hxc hya hyc]

/-- Subtracting a fixed star difference does not change a zero-sum combination. -/
private lemma starVector_sub_eq_sum_smul_fourCycleVector (a c j : α) (f : α → ℤ)
    (hf : ∑ x, f x = 0) :
    starVector a f - starVector c f = ∑ i, f i • fourCycleVector c j i a := by
  rw [starVector_eq_sum_smul_edgeVector, starVector_eq_sum_smul_edgeVector]
  simp only [fourCycleVector, smul_sub, smul_add, sum_sub_distrib, sum_add_distrib]
  rw [← sum_smul, ← sum_smul, hf]
  simp

/-- A zero-degree vector supported at two vertices `a` and `c` is a combination of at most four
times as many cliques as the total absolute weight at `a`. -/
lemma hasBoundedCliqueCombination_of_edgeDegree_eq_zero_of_supported_on_pair {q : ℕ}
    (hq : 2 ≤ q) (hcard : q + 2 ≤ Fintype.card α) (w : Sym2 α → ℤ) {a c j : α}
    (hac : a ≠ c) (hja : j ≠ a) (hjc : j ≠ c)
    (hdiag : ∀ v, w s(v, v) = 0) (hdegree : ∀ v, edgeDegree w v = 0)
    (haway : ∀ x y, x ≠ a → x ≠ c → y ≠ a → y ≠ c → w s(x, y) = 0) :
    HasBoundedCliqueCombination q (4 * ∑ x, (w s(a, x)).natAbs) w := by
  have haczero := apply_mk_eq_zero_of_edgeDegree_eq_zero_of_supported_on_pair
    w hac hdiag hdegree haway
  have hw := eq_starVector_sub_of_edgeDegree_eq_zero_of_supported_on_pair w hac hdiag hdegree haway
  rw [starVector_sub_eq_sum_smul_fourCycleVector a c j _ (hdegree a)] at hw
  suffices h : HasBoundedCliqueCombination q (4 * ∑ x, (w s(a, x)).natAbs)
      (∑ i, w s(a, i) • fourCycleVector c j i a) by rwa [← hw] at h
  rw [mul_sum]
  apply HasBoundedCliqueCombination.sum
  intro i _
  by_cases hia : i = a
  · subst i
    simpa [hdiag] using HasBoundedCliqueCombination.zero (α := α) q 0
  · by_cases hic : i = c
    · subst i
      simpa [haczero] using HasBoundedCliqueCombination.zero (α := α) q 0
    · by_cases hij : i = j
      · subst i
        have hzero : fourCycleVector c j j a = 0 := by
          simp [fourCycleVector, edgeVector_comm j a, edgeVector_comm j c]
        rw [hzero, smul_zero]
        exact HasBoundedCliqueCombination.zero q _
      · rw [mul_comm]
        apply HasBoundedCliqueCombination.smul
        apply hasBoundedCliqueCombination_fourCycleVector hq hcard
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
          List.nodup_nil, not_false_eq_true, and_true, not_or]
        grind

end SimpleGraph
