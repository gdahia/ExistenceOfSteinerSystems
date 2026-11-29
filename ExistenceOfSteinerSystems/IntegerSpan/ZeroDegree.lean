/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.FourCycles
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Zero-degree vectors in the integer clique span

Subtracting an alternating four-cycle removes an edge away from two fixed vertices.
Induction on the number of such edges reduces to a difference of weighted stars. Each
subtraction removes the absolute weight of one edge avoiding the fixed vertices and adds at most
four times that weight elsewhere, so the number of cliques used is linear in the total absolute
weight.

## Main definitions

* `subtractFourCycle`: subtract an edge's coefficient times an alternating four-cycle through it.
* `awaySupport`: the nonzero edges avoiding the two fixed vertices.

## Main statements

* `hasBoundedCliqueCombination_of_edgeDegree_eq_zero`: every loop-free integer vector `w` of zero
  degrees is a combination of at most `24 * totalAbsEdgeWeight w` cliques.
-/

public section

namespace SimpleGraph

open Finset

variable {α : Type*} [DecidableEq α]

private lemma edgeVector_eq_zero_of_notMem {a b : α} {e : Sym2 α} (ha : a ∉ e) :
    edgeVector a b e = 0 := by
  by_cases he : e = s(a, b)
  · subst e
    simp at ha
  · simp [edgeVector, he]

private lemma fourCycleVector_apply_of_notMem {a c i j : α} {e : Sym2 α}
    (ha : a ∉ e) (hc : c ∉ e) : fourCycleVector a c i j e = edgeVector i j e := by
  simp [fourCycleVector, edgeVector_eq_zero_of_notMem ha,
    edgeVector_comm i a, edgeVector_comm j c, edgeVector_eq_zero_of_notMem hc]

/-- Subtract the coefficient of an edge times an alternating four-cycle through it. -/
def subtractFourCycle (w : Sym2 α → ℤ) (a c i j : α) : Sym2 α → ℤ :=
  w - w s(i, j) • fourCycleVector a c i j

private lemma subtractFourCycle_diag (w : Sym2 α → ℤ) (a c i j v : α) :
    subtractFourCycle w a c i j s(v, v) = w s(v, v) := by
  simp [subtractFourCycle]

variable [Fintype α]

/-- Nonzero edges whose endpoints avoid the two fixed vertices. -/
def awaySupport (a c : α) (w : Sym2 α → ℤ) : Finset (Sym2 α) :=
  univ.filter (fun e ↦ w e ≠ 0 ∧ a ∉ e ∧ c ∉ e)

@[simp] private lemma mem_awaySupport {a c : α} {w : Sym2 α → ℤ} {e : Sym2 α} :
    e ∈ awaySupport a c w ↔ w e ≠ 0 ∧ a ∉ e ∧ c ∉ e := by
  simp [awaySupport]

private lemma edgeDegree_subtractFourCycle (w : Sym2 α → ℤ) {a c i j : α}
    (h : [a, c, i, j].Nodup) (v : α) :
    edgeDegree (subtractFourCycle w a c i j) v = edgeDegree w v := by
  rw [subtractFourCycle, edgeDegree_sub, edgeDegree_smul, edgeDegree_fourCycleVector h,
    mul_zero, sub_zero]

/-- The subtraction removes exactly the selected edge from the support away from the roots. -/
private lemma awaySupport_subtractFourCycle (w : Sym2 α → ℤ) (a c : α) {i j : α} (hij : i ≠ j) :
    awaySupport a c (subtractFourCycle w a c i j) = (awaySupport a c w).erase s(i, j) := by
  ext e
  by_cases ha : a ∈ e
  · simp [ha]
  · by_cases hc : c ∈ e
    · simp [hc]
    · simp only [mem_awaySupport, mem_erase, subtractFourCycle, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, fourCycleVector_apply_of_notMem ha hc]
      by_cases he : e = s(i, j)
      · subst e
        simp [edgeVector, hij]
      · simp [edgeVector, he, ha, hc]

private lemma card_awaySupport_subtractFourCycle_lt (w : Sym2 α → ℤ) (a c : α) {i j : α}
    (hij : i ≠ j) (he : s(i, j) ∈ awaySupport a c w) :
    (awaySupport a c (subtractFourCycle w a c i j)).card < (awaySupport a c w).card := by
  rw [awaySupport_subtractFourCycle w a c hij, card_erase_of_mem he]
  exact Nat.sub_lt (card_pos.mpr ⟨_, he⟩) (by grind)

private lemma apply_mk_eq_zero_of_awaySupport_eq_empty {w : Sym2 α → ℤ} {a c : α}
    (h : awaySupport a c w = ∅) {x y : α}
    (hxa : x ≠ a) (hxc : x ≠ c) (hya : y ≠ a) (hyc : y ≠ c) : w s(x, y) = 0 := by
  by_contra hxy
  have he : s(x, y) ∈ awaySupport a c w := by
    simp [hxy, Sym2.mem_iff, Ne.symm hxa, Ne.symm hxc, Ne.symm hya, Ne.symm hyc]
  simp [h] at he

/-- The subtraction removes the absolute weight of the selected edge from the edges avoiding the
two fixed vertices, and leaves the other such edges unchanged. -/
private lemma sum_natAbs_awaySupport_subtractFourCycle (w : Sym2 α → ℤ) (a c : α) {i j : α}
    (hij : i ≠ j) (he : s(i, j) ∈ awaySupport a c w) :
    ∑ e ∈ awaySupport a c (subtractFourCycle w a c i j), (subtractFourCycle w a c i j e).natAbs +
      (w s(i, j)).natAbs = ∑ e ∈ awaySupport a c w, (w e).natAbs := by
  rw [awaySupport_subtractFourCycle w a c hij, ← sum_erase_add _ _ he]
  congr 1
  apply sum_congr rfl
  intro e he'
  obtain ⟨hne, hmem⟩ := mem_erase.mp he'
  obtain ⟨_, ha, hc⟩ := mem_awaySupport.mp hmem
  simp [subtractFourCycle, fourCycleVector_apply_of_notMem ha hc, edgeVector, hne]

/-- Subtracting a multiple of a four-cycle adds at most four times its coefficient to the total
absolute weight. -/
private lemma totalAbsEdgeWeight_subtractFourCycle_le (w : Sym2 α → ℤ) (a c i j : α) :
    totalAbsEdgeWeight (subtractFourCycle w a c i j) ≤
      totalAbsEdgeWeight w + (w s(i, j)).natAbs * 4 := by
  rw [subtractFourCycle]
  grw [totalAbsEdgeWeight_sub_le, totalAbsEdgeWeight_smul]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (totalAbsEdgeWeight_fourCycleVector_le a c i j)) _

/-- Repeated four-cycle subtraction reduces a zero-degree vector to two weighted stars. Each
subtraction is paid for by the absolute weight of the edge it removes. -/
private lemma hasBoundedCliqueCombination_of_edgeDegree_eq_zero_of_distinct {q : ℕ}
    (hq : 2 ≤ q) (hcard : q + 2 ≤ Fintype.card α) {a c j : α} (hac : a ≠ c) (hja : j ≠ a)
    (hjc : j ≠ c) (w : Sym2 α → ℤ) (hdiag : ∀ v, w s(v, v) = 0)
    (hdegree : ∀ v, edgeDegree w v = 0) :
    HasBoundedCliqueCombination q
      (4 * (totalAbsEdgeWeight w + 5 * ∑ e ∈ awaySupport a c w, (w e).natAbs)) w := by
  induction hn : (awaySupport a c w).card using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hs : (awaySupport a c w).Nonempty
    · obtain ⟨e, he⟩ := hs
      obtain ⟨⟨i, k⟩, rfl⟩ := Sym2.mk_surjective e
      have hdistinct : [a, c, i, k].Nodup := by
        obtain ⟨hw, ha, hc⟩ := mem_awaySupport.mp he
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
          List.nodup_nil, not_false_eq_true, and_true, not_or]
        grind
      have hik : i ≠ k := by grind [List.nodup_cons]
      have hrem := ih (awaySupport a c (subtractFourCycle w a c i k)).card
        (hn ▸ card_awaySupport_subtractFourCycle_lt w a c hik he) (subtractFourCycle w a c i k)
        (fun v ↦ by rw [subtractFourCycle_diag, hdiag])
        (fun v ↦ by rw [edgeDegree_subtractFourCycle w hdistinct, hdegree]) rfl
      have hcycle := (hasBoundedCliqueCombination_fourCycleVector hq hcard hdistinct).smul
        (w s(i, k))
      have h := (hrem.add hcycle).mono (M' := 4 * (totalAbsEdgeWeight w +
          5 * ∑ e ∈ awaySupport a c w, (w e).natAbs))
        (by grind [sum_natAbs_awaySupport_subtractFourCycle w a c hik he,
          totalAbsEdgeWeight_subtractFourCycle_le w a c i k])
      rwa [subtractFourCycle, sub_add_cancel] at h
    · apply (hasBoundedCliqueCombination_of_edgeDegree_eq_zero_of_supported_on_pair hq hcard w
        hac hja hjc hdiag hdegree ?_).mono
      · grind [sum_natAbs_apply_mk_le w a]
      intro x y hxa hxc hya hyc
      exact apply_mk_eq_zero_of_awaySupport_eq_empty (not_nonempty_iff_eq_empty.mp hs)
        hxa hxc hya hyc

/-- Every loop-free integer vector of zero degrees is a combination of at most
`24 * totalAbsEdgeWeight w` cliques. -/
lemma hasBoundedCliqueCombination_of_edgeDegree_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) (w : Sym2 α → ℤ)
    (hdiag : ∀ v, w s(v, v) = 0) (hdegree : ∀ v, edgeDegree w v = 0) :
    HasBoundedCliqueCombination q (24 * totalAbsEdgeWeight w) w := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset α)) (n := 3) (by simpa using (by grind : 3 ≤ Fintype.card α))
  obtain ⟨a, c, j, hac, haj, hcj, _⟩ := card_eq_three.mp hs
  apply (hasBoundedCliqueCombination_of_edgeDegree_eq_zero_of_distinct hq hcard hac haj.symm
    hcj.symm w hdiag hdegree).mono
  grind [sum_natAbs_le_totalAbsEdgeWeight w (awaySupport a c w)]

end SimpleGraph
