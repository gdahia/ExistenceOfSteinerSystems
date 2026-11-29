/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import ExistenceOfSteinerSystems.IntegerSpan.Basic
import ExistenceOfSteinerSystems.CliqueDecomposition.IncidenceVector
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith -- shake: keep (linarith)
import Mathlib.Tactic.TypeStar

/-!
# Incidence sums of clique multisets

The incidence sum of a multiset of cliques counts, for each pair, the cliques containing it.
A decomposition has incidence sum at most one everywhere, and a pair containing a vertex
outside all cliques has incidence sum zero.

## Main definitions

* `cliqueSum`: the sum of the incidence vectors of a multiset of cliques.

## Main statements

* `cliqueSum_eq_zero_of_mem`: a pair through a vertex outside all cliques has incidence sum zero.
* `IsCliqueDecomposition.cliqueSum_le_one`: part of a clique decomposition covers each pair at most
  once.
-/

public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The sum of the incidence vectors of a multiset of cliques. -/
def cliqueSum (N : Multiset (Finset V)) : Sym2 V → ℤ := (N.map cliqueVector).sum

@[simp] private lemma cliqueSum_zero : cliqueSum (0 : Multiset (Finset V)) = 0 := by
  simp [cliqueSum]

@[simp] private lemma cliqueSum_add (P N : Multiset (Finset V)) :
    cliqueSum (P + N) = cliqueSum P + cliqueSum N := by
  simp [cliqueSum]

private lemma cliqueSum_val (D : Finset (Finset V)) :
    cliqueSum D.val = ∑ s ∈ D, cliqueVector s := rfl

private lemma cliqueSum_erase {N : Multiset (Finset V)} {s : Finset V} (hs : s ∈ N) :
    cliqueSum (N.erase s) = cliqueSum N - cliqueVector s := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact Multiset.sum_map_erase hs

private lemma cliqueVector_nonneg (s : Finset V) (e : Sym2 V) : 0 ≤ cliqueVector s e := by
  unfold cliqueVector
  split_ifs <;> simp

private lemma cliqueSum_nonneg (N : Multiset (Finset V)) (e : Sym2 V) : 0 ≤ cliqueSum N e := by
  rw [cliqueSum, Pi.multiset_sum_apply, Multiset.map_map]
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨s, -, rfl⟩ := Multiset.mem_map.mp hx
  exact cliqueVector_nonneg s e

private lemma cliqueVector_le_cliqueSum {N : Multiset (Finset V)} {s : Finset V} (hs : s ∈ N)
    (e : Sym2 V) : cliqueVector s e ≤ cliqueSum N e := by
  have := cliqueSum_nonneg (N.erase s) e
  rw [cliqueSum_erase hs] at this
  simpa using this

/-- A pair with positive incidence sum lies in one of the cliques. -/
private lemma exists_mem_of_cliqueSum_ne_zero {N : Multiset (Finset V)} {e : Sym2 V}
    (h : cliqueSum N e ≠ 0) : ∃ s ∈ N, e ∈ s.sym2 ∧ ¬e.IsDiag := by
  by_contra hne
  push Not at hne
  apply h
  rw [cliqueSum, Pi.multiset_sum_apply, Multiset.map_map]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
  simp only [Function.comp_apply, cliqueVector, ite_eq_right_iff, one_ne_zero, imp_false,
    not_and, not_not]
  exact hne s hs

/-- A pair through a vertex outside all cliques has incidence sum zero. -/
lemma cliqueSum_eq_zero_of_mem {N : Multiset (Finset V)} {e : Sym2 V} {v : V} (hv : v ∈ e)
    (h : ∀ s ∈ N, v ∉ s) : cliqueSum N e = 0 := by
  by_contra hne
  obtain ⟨s, hs, he, -⟩ := exists_mem_of_cliqueSum_ne_zero hne
  exact h s hs (Finset.mem_sym2_iff.mp he v hv)

/-- Part of a clique decomposition covers each pair at most once. -/
lemma IsCliqueDecomposition.cliqueSum_le_one {G : SimpleGraph V} {q : ℕ}
    {D F : Finset (Finset V)} (hD : G.IsCliqueDecomposition q D) (hF : F ⊆ D) (e : Sym2 V) :
    cliqueSum F.val e ≤ 1 := by
  classical
  have hsum := congrFun hD.sum_cliqueVector e
  rw [Finset.sum_apply, ← Finset.sum_sdiff hF] at hsum
  have hrest : 0 ≤ ∑ s ∈ D \ F, cliqueVector s e :=
    Finset.sum_nonneg fun s _ ↦ cliqueVector_nonneg s e
  have hG : graphVector G e ≤ 1 := by
    unfold graphVector
    split_ifs <;> simp
  rw [cliqueSum_val, Finset.sum_apply]
  linarith

end SimpleGraph
