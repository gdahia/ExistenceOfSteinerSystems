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
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Degrees of integer edge vectors

The degree of an integer edge vector is the sum of the coefficients incident with a
vertex. Clique differences transfer degree between two specified vertices.

## Main definitions

* `edgeDegree`: the degree of an integer edge vector at a vertex.
* `totalEdgeWeight`: the total weight of an integer edge vector.

## Main statements

* `edgeDegree_cliqueVector_sub_cliqueVector`: replacing one vertex of a clique transfers degree
  between the two vertices.
* `exists_mem_cliqueSpan_edgeDegree_eq`: a difference of two cliques transfers one unit of
  divisible degree.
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

/-- A difference of two cliques transfers one unit of divisible degree. -/
lemma exists_mem_cliqueSpan_edgeDegree_eq {q : ℕ} (hq : 1 ≤ q)
    (hcard : q + 1 ≤ Fintype.card α) (a c : α) :
    ∃ w ∈ cliqueSpan α q, totalEdgeWeight w = 0 ∧
      ∀ v, edgeDegree w v = (if v = a then ((q - 1 : ℕ) : ℤ) else 0) -
        if v = c then ((q - 1 : ℕ) : ℤ) else 0 := by
  by_cases hac : a = c
  · subst a
    exact ⟨0, (cliqueSpan α q).zero_mem, by simp, by simp⟩
  have havailable : q - 1 ≤ ({a, c} : Finset α)ᶜ.card := by
    rw [card_compl, card_pair hac]
    grind
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq havailable
  have ha : a ∉ S := notMem_subset hS (by simp)
  have hc : c ∉ S := notMem_subset hS (by simp)
  refine ⟨cliqueVector (insert a S) - cliqueVector (insert c S), ?_,
    totalEdgeWeight_cliqueVector_sub_cliqueVector ha hc, ?_⟩
  · apply (cliqueSpan α q).sub_mem <;> apply cliqueVector_mem_cliqueSpan
    · rw [card_insert_of_notMem ha, hScard]
      grind
    · rw [card_insert_of_notMem hc, hScard]
      grind
  · intro v
    rw [edgeDegree_cliqueVector_sub_cliqueVector ha hc, hScard]

end SimpleGraph
