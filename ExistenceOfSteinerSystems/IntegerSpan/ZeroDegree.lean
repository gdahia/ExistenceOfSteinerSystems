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
Induction on the number of such edges reduces to a difference of weighted stars.

## Main definitions

* `subtractFourCycle`: subtract an edge's coefficient times an alternating four-cycle through it.
* `awaySupport`: the nonzero edges avoiding the two fixed vertices.

## Main statements

* `mem_cliqueSpan_of_edgeDegree_eq_zero`: every loop-free integer vector of zero degrees lies in
  the integer clique span.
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

/-- Repeated four-cycle subtraction reduces a zero-degree vector to two weighted stars. -/
private lemma mem_cliqueSpan_of_edgeDegree_eq_zero_of_distinct {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) {a c j : α} (hac : a ≠ c) (hja : j ≠ a) (hjc : j ≠ c)
    (w : Sym2 α → ℤ) (hdiag : ∀ v, w s(v, v) = 0)
    (hdegree : ∀ v, edgeDegree w v = 0) : w ∈ cliqueSpan α q := by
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
      have hrem : subtractFourCycle w a c i k ∈ cliqueSpan α q := by
        apply ih (awaySupport a c (subtractFourCycle w a c i k)).card
        · rw [← hn]
          apply card_awaySupport_subtractFourCycle_lt w a c _ he
          grind [List.nodup_cons]
        · intro v
          rw [subtractFourCycle_diag, hdiag]
        · intro v
          rw [edgeDegree_subtractFourCycle w hdistinct, hdegree]
        · rfl
      have hcycle := (cliqueSpan α q).smul_mem (w s(i, k))
        (fourCycleVector_mem_cliqueSpan hq hcard hdistinct)
      simpa [subtractFourCycle] using (cliqueSpan α q).add_mem hrem hcycle
    · apply mem_cliqueSpan_of_edgeDegree_eq_zero_of_supported_on_pair hq hcard w hac hja hjc
        hdiag hdegree
      intro x y hxa hxc hya hyc
      exact apply_mk_eq_zero_of_awaySupport_eq_empty (not_nonempty_iff_eq_empty.mp hs)
        hxa hxc hya hyc

/-- Every loop-free integer vector of zero degrees belongs to the integer clique span. -/
lemma mem_cliqueSpan_of_edgeDegree_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) (w : Sym2 α → ℤ)
    (hdiag : ∀ v, w s(v, v) = 0) (hdegree : ∀ v, edgeDegree w v = 0) :
    w ∈ cliqueSpan α q := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset α)) (n := 3) (by simpa using (by grind : 3 ≤ Fintype.card α))
  obtain ⟨a, c, j, hac, haj, hcj, _⟩ := card_eq_three.mp hs
  exact mem_cliqueSpan_of_edgeDegree_eq_zero_of_distinct hq hcard hac haj.symm hcj.symm
    w hdiag hdegree

end SimpleGraph
