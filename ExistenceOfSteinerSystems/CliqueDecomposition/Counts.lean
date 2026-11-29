/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueDivisible
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Counting the blocks of a clique decomposition

The cliques through a vertex partition its neighbours. Summing these counts gives
the edge-count identity and both necessary divisibility conditions.

## Main statements

* `IsCliqueDecomposition.isCliqueDivisible`: a decomposition on a finite vertex set satisfies both
  divisibility conditions.
* `IsCliqueDecomposition.dvd_of_top`: the arithmetic conditions for a decomposition of a nonempty
  complete graph.
-/

public section

namespace SimpleGraph

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G : SimpleGraph α} [DecidableRel G.Adj] {q : ℕ} {C : Finset (Finset α)}

omit [Fintype α] [DecidableRel G.Adj] in
/-- Distinct blocks through a vertex have disjoint sets of other vertices. -/
private lemma IsCliqueDecomposition.disjoint_erase (h : G.IsCliqueDecomposition q (C : Set _))
    (v : α) :
    Set.PairwiseDisjoint (↑(C.filter (v ∈ ·)) : Set (Finset α)) (fun s ↦ s.erase v) := by
  intro s hs t ht hst
  obtain ⟨hsC, hvs⟩ := mem_filter.mp hs
  obtain ⟨htC, hvt⟩ := mem_filter.mp ht
  apply Finset.disjoint_left.mpr
  intro w hws hwt
  obtain ⟨hwv, hws⟩ := mem_erase.mp hws
  obtain ⟨_, hwt⟩ := mem_erase.mp hwt
  exact hst (h.eq_of_mem_of_mem hsC htC hwv hws hvs hwt hvt)

/-- The neighbours of a vertex are partitioned by the blocks containing it. -/
private lemma IsCliqueDecomposition.neighborFinset_eq_biUnion
    (h : G.IsCliqueDecomposition q (C : Set _)) (v : α) :
    G.neighborFinset v = (C.filter (v ∈ ·)).biUnion (fun s ↦ s.erase v) := by
  obtain ⟨hc, hu⟩ := h
  ext w
  constructor
  · intro hw
    have hvw : G.Adj v w := by simpa using hw
    obtain ⟨s, ⟨hs, hvs, hws⟩, _⟩ := hu hvw
    exact mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨hs, hvs⟩,
      mem_erase.mpr ⟨hvw.ne.symm, hws⟩⟩
  · intro hw
    obtain ⟨s, hs, hws⟩ := mem_biUnion.mp hw
    obtain ⟨hs, hvs⟩ := mem_filter.mp hs
    obtain ⟨hwv, hws⟩ := mem_erase.mp hws
    simpa using (hc s hs).isClique hvs hws hwv.symm

/-- Each block through a vertex contributes exactly `q - 1` neighbours. -/
private lemma IsCliqueDecomposition.degree_eq_sum
    (h : G.IsCliqueDecomposition q (C : Set _)) (v : α) :
    G.degree v = ∑ s ∈ C, if v ∈ s then q - 1 else 0 := by
  rw [degree, h.neighborFinset_eq_biUnion, card_biUnion (h.disjoint_erase v), ← sum_filter]
  congr! 1 with s hs
  obtain ⟨hs, hvs⟩ := mem_filter.mp hs
  obtain ⟨hc, _⟩ := h
  rw [card_erase_of_mem hvs, (hc s hs).card_eq]

omit [DecidableEq α] in
/-- Summing the block contributions counts every incident vertex-edge pair. -/
private lemma IsCliqueDecomposition.sum_degrees_eq
    (h : G.IsCliqueDecomposition q (C : Set _)) :
    ∑ v, G.degree v = C.card * (q * (q - 1)) := by
  classical
  simp_rw [h.degree_eq_sum]
  obtain ⟨hc, _⟩ := h
  rw [sum_comm]
  trans ∑ s ∈ C, q * (q - 1)
  · congr! 1 with s hs
    simp [(hc s hs).card_eq]
  · simp

omit [DecidableEq α] in
/-- Each block contributes `q.choose 2` edges. -/
private lemma IsCliqueDecomposition.card_edgeFinset_eq
    (h : G.IsCliqueDecomposition q (C : Set _)) :
    G.edgeFinset.card = C.card * q.choose 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by grind : 0 < 2)
  rw [← G.sum_degrees_eq_twice_card_edges, h.sum_degrees_eq,
    mul_left_comm 2, Nat.choose_two_right,
    Nat.mul_div_cancel' q.even_mul_pred_self.two_dvd]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- Every clique decomposition satisfies the two divisibility conditions. -/
private lemma IsCliqueDecomposition.isCliqueDivisible_finset [Finite α]
    (h : G.IsCliqueDecomposition q (C : Set _)) : G.IsCliqueDivisible q := by
  classical
  let := Fintype.ofFinite α
  rw [isCliqueDivisible_iff]
  constructor
  · intro v
    rw [h.degree_eq_sum]
    apply Finset.dvd_sum
    intro s _
    grind [dvd_refl, dvd_zero]
  · rw [h.card_edgeFinset_eq]
    exact dvd_mul_left _ _

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- A decomposition on a finite vertex set satisfies both divisibility conditions. -/
lemma IsCliqueDecomposition.isCliqueDivisible [Finite α] {𝒞 : Set (Finset α)}
    (h : G.IsCliqueDecomposition q 𝒞) : G.IsCliqueDivisible q := by
  classical
  let := Fintype.ofFinite α
  exact IsCliqueDecomposition.isCliqueDivisible_finset (C := 𝒞.toFinset) (by simpa using h)

/-- The necessary arithmetic conditions for a decomposition of a nonempty complete graph. -/
lemma IsCliqueDecomposition.dvd_of_top {n q : ℕ} {𝒞 : Set (Finset (Fin n))}
    (h : (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) (hn : 0 < n) :
    q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 :=
  (isCliqueDivisible_top_iff q n hn).mp h.isCliqueDivisible

end SimpleGraph
