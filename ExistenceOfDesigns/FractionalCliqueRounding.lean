/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith -- shake: keep

/-!
# Deterministic rounding of fractional hypergraph degrees

Weights can be converted to repeated hyperedges by taking the floor after
rescaling. The error at a vertex is at most its unweighted degree. Private
vertices then allow the ordinary simple-hypergraph matching theorem to apply.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset

variable {V : Type} [DecidableEq V]

/-- Index the prescribed number of copies of every edge. -/
abbrev EdgeCopies (H : Finset (Finset V)) (m : Finset V → ℕ) :=
  (Q : H) × Fin (m Q.val)

/-- The underlying edge of a labeled copy. -/
def copyLabel (H : Finset (Finset V)) (m : Finset V → ℕ) :
    EdgeCopies H m → Finset V := fun i => i.1.val

omit [DecidableEq V] in
lemma copyLabel_mem (H : Finset (Finset V)) (m : Finset V → ℕ) (i : EdgeCopies H m) :
    copyLabel H m i ∈ H := i.1.property

omit [DecidableEq V] in
lemma card_copyLabel_filter (H : Finset (Finset V)) (m : Finset V → ℕ)
    (p : Finset V → Prop) [DecidablePred p] :
    (univ.filter (fun i : EdgeCopies H m => p (copyLabel H m i))).card =
      ∑ Q ∈ H, if p Q then m Q else 0 := by
  rw [card_eq_sum_ones, sum_filter]
  change (∑ i : EdgeCopies H m, if p i.1.val then 1 else 0) = _
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ Q : H, if p Q.val then m Q.val else 0 := by
      apply sum_congr rfl
      intro Q _
      by_cases hQ : p Q.val <;> simp [hQ]
    _ = _ := Finset.sum_coe_sort H (fun Q => if p Q then m Q else 0)

omit [DecidableEq V] in
lemma card_edgeCopies (H : Finset (Finset V)) (m : Finset V → ℕ) :
    Fintype.card (EdgeCopies H m) = ∑ Q ∈ H, m Q := by
  simp [EdgeCopies, Fintype.card_sigma, Finset.sum_attach]

omit [DecidableEq V] in
lemma sum_floor_le_sum (S : Finset (Finset V)) (w : Finset V → ℝ)
    (hw : ∀ Q ∈ S, 0 ≤ w Q) :
    (∑ Q ∈ S, (⌊w Q⌋₊ : ℝ)) ≤ ∑ Q ∈ S, w Q :=
  sum_le_sum (fun Q hQ => Nat.floor_le (hw Q hQ))

omit [DecidableEq V] in
lemma sum_sub_card_le_sum_floor (S : Finset (Finset V)) (w : Finset V → ℝ) :
    (∑ Q ∈ S, w Q) - S.card ≤ ∑ Q ∈ S, (⌊w Q⌋₊ : ℝ) := by
  calc
    _ = ∑ Q ∈ S, (w Q - 1) := by simp [sum_sub_distrib]
    _ ≤ _ := sum_le_sum (fun Q _ => by linarith [Nat.lt_floor_add_one (w Q)])

omit [DecidableEq V] in
/-- Integer rounding preserves an upper bound on every weighted incidence. -/
lemma rounded_incidence_le (H : Finset (Finset V)) (w : Finset V → ℝ)
    (T : ℝ) (hT : 0 ≤ T) (hw : ∀ Q ∈ H, 0 ≤ w Q)
    (p : Finset V → Prop) [DecidablePred p] :
    ((univ.filter (fun i : EdgeCopies H (fun Q => ⌊T * w Q⌋₊) =>
      p (copyLabel H (fun Q => ⌊T * w Q⌋₊) i))).card : ℝ) ≤
        T * ∑ Q ∈ H.filter p, w Q := by
  rw [card_copyLabel_filter, ← sum_filter, Nat.cast_sum]
  calc
    _ ≤ ∑ Q ∈ H.filter p, T * w Q :=
      sum_floor_le_sum _ _ (fun Q hQ => mul_nonneg hT (hw Q (mem_filter.mp hQ).1))
    _ = _ := (mul_sum _ _ _).symm

omit [DecidableEq V] in
/-- The loss from rounding is bounded by the number of incident edges. -/
lemma rounded_incidence_ge (H : Finset (Finset V)) (w : Finset V → ℝ)
    (T : ℝ) (p : Finset V → Prop) [DecidablePred p] :
    T * (∑ Q ∈ H.filter p, w Q) - (H.filter p).card ≤
      ((univ.filter (fun i : EdgeCopies H (fun Q => ⌊T * w Q⌋₊) =>
        p (copyLabel H (fun Q => ⌊T * w Q⌋₊) i))).card : ℝ) := by
  rw [card_copyLabel_filter, ← sum_filter, Nat.cast_sum, mul_sum]
  exact sum_sub_card_le_sum_floor _ _

end ExistenceOfDesigns
