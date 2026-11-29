/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.Divisibility
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Removing the degrees of a divisible integer vector

After the total weight is made zero, the degree multipliers sum to zero.
Clique differences then remove the degrees by transferring them to one fixed vertex.

## Main statements

* `exists_mem_cliqueSpan_edgeDegree_sub_eq_zero`: clique differences remove every degree while
  keeping total weight zero.
* `exists_mem_cliqueSpan_sub_diag_eq_zero_edgeDegree_eq_zero`: every divisible vector differs
  from a clique combination by a loop-free zero-degree vector.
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

/-- Clique differences remove every degree while preserving total weight zero. -/
lemma exists_mem_cliqueSpan_edgeDegree_sub_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 1 ≤ Fintype.card α) (c : α) (w : Sym2 α → ℤ)
    (hw : IsCliqueDivisibleVector q w) (hzero : totalEdgeWeight w = 0) :
    ∃ z ∈ cliqueSpan α q, totalEdgeWeight z = 0 ∧ ∀ v, edgeDegree (w - z) v = 0 := by
  obtain ⟨hdiag, hdegree, _⟩ := hw
  choose t ht using hdegree
  have hsum : ∑ v, t v = 0 := sum_eq_zero_of_edgeDegree_eq_mul hq w hdiag hzero t ht
  choose z hz hzt hzd using exists_mem_cliqueSpan_edgeDegree_eq (by grind : 1 ≤ q) hcard
  refine ⟨∑ a, t a • z a c, ?_, ?_, ?_⟩
  · apply (cliqueSpan α q).sum_mem
    intro a _
    exact (cliqueSpan α q).smul_mem (t a) (hz a c)
  · simp [totalEdgeWeight_sum, totalEdgeWeight_smul, hzt]
  · intro v
    rw [edgeDegree_sub, edgeDegree_sum_smul_of_transfer _ c (fun a ↦ z a c)
      (fun a ↦ hzd a c) t hsum, ht, sub_self]

/-- Every divisible vector differs from a clique combination by a loop-free zero-degree vector. -/
lemma exists_mem_cliqueSpan_sub_diag_eq_zero_edgeDegree_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 1 ≤ Fintype.card α) (c : α) (w : Sym2 α → ℤ)
    (hw : IsCliqueDivisibleVector q w) :
    ∃ z ∈ cliqueSpan α q, (∀ v, (w - z) s(v, v) = 0) ∧
      ∀ v, edgeDegree (w - z) v = 0 := by
  obtain ⟨hdiag, hdegree, hweight⟩ := hw
  obtain ⟨z, hz, hzt⟩ := exists_mem_cliqueSpan_totalEdgeWeight_sub_eq_zero
    (by grind : q ≤ Fintype.card α) hweight
  have hsub : IsCliqueDivisibleVector q (w - z) :=
    IsCliqueDivisibleVector.sub ⟨hdiag, hdegree, hweight⟩
      (isCliqueDivisibleVector_of_mem_cliqueSpan hz)
  obtain ⟨u, hu, _, hud⟩ :=
    exists_mem_cliqueSpan_edgeDegree_sub_eq_zero hq hcard c (w - z) hsub hzt
  obtain ⟨hdiag', _, _⟩ := hsub.sub (isCliqueDivisibleVector_of_mem_cliqueSpan hu)
  refine ⟨z + u, (cliqueSpan α q).add_mem hz hu, ?_⟩
  rw [← sub_sub]
  exact ⟨hdiag', hud⟩

end SimpleGraph
