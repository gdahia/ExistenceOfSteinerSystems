/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.Degrees
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Divisibility of integer edge vectors

Integer combinations of clique vectors have divisible degrees and divisible total weight.
Subtracting such a combination preserves these conditions.

## Main definitions

* `IsCliqueDivisibleVector`: a loop-free integer edge vector with divisible degrees and total
  weight.

## Main statements

* `isCliqueDivisibleVector_of_mem_cliqueSpan`: vectors in the clique span are divisible.
* `exists_mem_cliqueSpan_totalEdgeWeight_sub_eq_zero`: subtracting a multiple of one clique makes
  the total weight zero.
-/

public section

namespace SimpleGraph

variable {α : Type*} [Fintype α]

/-- A loop-free integer edge vector with the degree and total-weight divisibility conditions. -/
@[expose] def IsCliqueDivisibleVector (q : ℕ) (w : Sym2 α → ℤ) : Prop :=
  (∀ v, w s(v, v) = 0) ∧
    (∀ v, ((q - 1 : ℕ) : ℤ) ∣ edgeDegree w v) ∧ (q.choose 2 : ℤ) ∣ totalEdgeWeight w

private lemma isCliqueDivisibleVector_zero (q : ℕ) :
    IsCliqueDivisibleVector q (0 : Sym2 α → ℤ) := by
  simp [IsCliqueDivisibleVector]

private lemma IsCliqueDivisibleVector.add {q : ℕ} {w z : Sym2 α → ℤ}
    (hw : IsCliqueDivisibleVector q w) (hz : IsCliqueDivisibleVector q z) :
    IsCliqueDivisibleVector q (w + z) := by
  obtain ⟨hwdiag, hwdegree, hwtotal⟩ := hw
  obtain ⟨hzdiag, hzdegree, hztotal⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [hwdiag, hzdiag]
  · intro v
    simpa using dvd_add (hwdegree v) (hzdegree v)
  · simpa using dvd_add hwtotal hztotal

lemma IsCliqueDivisibleVector.sub {q : ℕ} {w z : Sym2 α → ℤ}
    (hw : IsCliqueDivisibleVector q w) (hz : IsCliqueDivisibleVector q z) :
    IsCliqueDivisibleVector q (w - z) := by
  obtain ⟨hwdiag, hwdegree, hwtotal⟩ := hw
  obtain ⟨hzdiag, hzdegree, hztotal⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [hwdiag, hzdiag]
  · intro v
    simpa using dvd_sub (hwdegree v) (hzdegree v)
  · simpa using dvd_sub hwtotal hztotal

private lemma IsCliqueDivisibleVector.smul {q : ℕ} {w : Sym2 α → ℤ}
    (hw : IsCliqueDivisibleVector q w) (m : ℤ) : IsCliqueDivisibleVector q (m • w) := by
  obtain ⟨hwdiag, hwdegree, hwtotal⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [hwdiag]
  · intro v
    simpa only [edgeDegree_smul] using dvd_mul_of_dvd_right (hwdegree v) m
  · simpa only [totalEdgeWeight_smul] using dvd_mul_of_dvd_right hwtotal m

variable [DecidableEq α]

private lemma isCliqueDivisibleVector_cliqueVector (s : Finset α) :
    IsCliqueDivisibleVector s.card (cliqueVector s) := by
  refine ⟨cliqueVector_diag s, ?_, ?_⟩
  · intro v
    rw [edgeDegree_cliqueVector]
    simp only [apply_ite, Nat.cast_zero]
    grind [dvd_refl, dvd_zero]
  · rw [totalEdgeWeight_cliqueVector]

/-- Necessity in the integer-span lemma. -/
lemma isCliqueDivisibleVector_of_mem_cliqueSpan {q : ℕ} {w : Sym2 α → ℤ}
    (hw : w ∈ cliqueSpan α q) : IsCliqueDivisibleVector q w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s, rfl, rfl⟩ := hw
    exact isCliqueDivisibleVector_cliqueVector s
  | zero => exact isCliqueDivisibleVector_zero q
  | add w z _ _ hw hz => exact hw.add hz
  | smul m w _ hw => exact hw.smul m

/-- Subtracting a multiple of one clique makes the total weight zero. -/
lemma exists_mem_cliqueSpan_totalEdgeWeight_sub_eq_zero {q : ℕ}
    (hcard : q ≤ Fintype.card α) {w : Sym2 α → ℤ}
    (hw : (q.choose 2 : ℤ) ∣ totalEdgeWeight w) :
    ∃ z ∈ cliqueSpan α q, totalEdgeWeight (w - z) = 0 := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ) (by simpa using hcard)
  obtain ⟨m, hm⟩ := hw
  refine ⟨m • cliqueVector s, (cliqueSpan α q).smul_mem m (cliqueVector_mem_cliqueSpan hs), ?_⟩
  simp [totalEdgeWeight_smul, totalEdgeWeight_cliqueVector, hs, hm, mul_comm]

end SimpleGraph
