/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import ExistenceOfSteinerSystems.IntegerSpan.GraphVector
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Incidence-vector identities for clique decompositions

A decomposition writes the graph incidence vector as the sum of its clique vectors.
Two decompositions therefore give the signed identities used by finite switches.

## Main statements

* `IsCliqueDecomposition.sum_cliqueVector_eq`: two decompositions of the same graph have equal
  incidence-vector sums.
* `IsCliqueDecomposition.cliqueVector_eq_sub_sum_erase`: one block is the difference of two finite
  clique sums.
* `IsCliqueDecomposition.sub_cliqueVector_eq_sub_sum_erase`: the difference of two root blocks is
  the difference of the remaining blocks.
-/

public section

namespace SimpleGraph

variable {α : Type*} [DecidableEq α]

/-- Summing the clique vectors of a decomposition counts every graph edge once. -/
lemma IsCliqueDecomposition.sum_cliqueVector {G : SimpleGraph α} [DecidableRel G.Adj]
    {q : ℕ} {𝒞 : Finset (Finset α)} (h : G.IsCliqueDecomposition q 𝒞) :
    ∑ s ∈ 𝒞, cliqueVector s = graphVector G := by
  obtain ⟨hclique, hcover⟩ := h
  ext e
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
  change (∑ s ∈ 𝒞, cliqueVector s) s(x, y) = graphVector G s(x, y)
  simp only [Finset.sum_apply, graphVector_mk]
  by_cases hxy : G.Adj x y
  · obtain ⟨s, ⟨hs, hxs, hys⟩, hu⟩ := hcover hxy
    rw [ite_eq_left hxy, Finset.sum_eq_single s]
    · simp [cliqueVector, hxs, hys, hxy.ne]
    · intro t ht hts
      have hnot : ¬(x ∈ t ∧ y ∈ t) := by
        rintro ⟨hxt, hyt⟩
        exact hts (hu t ⟨ht, hxt, hyt⟩)
      simp [cliqueVector, hnot]
    · exact fun hnot ↦ False.elim (hnot hs)
  · rw [ite_eq_right hxy]
    apply Finset.sum_eq_zero
    intro s hs
    have hnot : ¬(x ∈ s ∧ y ∈ s ∧ x ≠ y) := by
      rintro ⟨hx, hy, hne⟩
      exact hxy ((hclique s hs).isClique hx hy hne)
    simp only [cliqueVector, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
    grind

/-- Two clique decompositions of the same graph have equal incidence-vector sums. -/
lemma IsCliqueDecomposition.sum_cliqueVector_eq {G : SimpleGraph α}
    {q : ℕ} {𝒞 𝒟 : Finset (Finset α)} (hC : G.IsCliqueDecomposition q 𝒞)
    (hD : G.IsCliqueDecomposition q 𝒟) :
    ∑ s ∈ 𝒞, cliqueVector s = ∑ s ∈ 𝒟, cliqueVector s := by
  classical
  rw [hC.sum_cliqueVector, hD.sum_cliqueVector]

/-- The splitting identity replaces one block by the difference of two finite clique sums. -/
lemma IsCliqueDecomposition.cliqueVector_eq_sub_sum_erase {G : SimpleGraph α}
    {q : ℕ} {𝒞 𝒟 : Finset (Finset α)} (hC : G.IsCliqueDecomposition q 𝒞)
    (hD : G.IsCliqueDecomposition q 𝒟) {c : Finset α} (hc : c ∈ 𝒞) :
    cliqueVector c = (∑ s ∈ 𝒟, cliqueVector s) - ∑ s ∈ 𝒞.erase c, cliqueVector s := by
  rw [eq_sub_iff_add_eq, Finset.add_sum_erase _ _ hc]
  exact hC.sum_cliqueVector_eq hD

/-- The cancellation identity replaces two root blocks by the difference of the remaining blocks. -/
lemma IsCliqueDecomposition.sub_cliqueVector_eq_sub_sum_erase {G : SimpleGraph α}
    {q : ℕ} {𝒞 𝒟 : Finset (Finset α)} (hC : G.IsCliqueDecomposition q 𝒞)
    (hD : G.IsCliqueDecomposition q 𝒟) {c d : Finset α} (hc : c ∈ 𝒞) (hd : d ∈ 𝒟) :
    cliqueVector c - cliqueVector d =
      (∑ s ∈ 𝒟.erase d, cliqueVector s) - ∑ s ∈ 𝒞.erase c, cliqueVector s := by
  rw [sub_eq_sub_iff_add_eq_add, Finset.add_sum_erase _ _ hc, Finset.sum_erase_add _ _ hd]
  exact hC.sum_cliqueVector_eq hD

end SimpleGraph
