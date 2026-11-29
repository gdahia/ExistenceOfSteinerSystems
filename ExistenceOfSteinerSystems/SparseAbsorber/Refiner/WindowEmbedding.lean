/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.BalancedEmbedding
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Template
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

/-!
# Cyclic placement of matching windows

Old input vertices may be identified. Fresh vertices are placed cyclically;
each two-bin window is still embedded injectively if the pool has at least
`2q` vertices. Thus long requests can share a bounded pool.

## Main definitions

* `matchingWindowMap`: the placement of all local requests in consecutive segments of one pool.

## Main statements

* `matchingWindowMap_injOn`: each matching window is embedded injectively.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

private lemma matching_window_fresh_interval {m q j : ℕ} (x : Fin m × Fin q)
    (hx : Sum.inr x ∈ matchingTemplateWindow m q j) :
    (j - 1) * q ≤ (finProdFinEquiv x).val ∧
      (finProdFinEquiv x).val < (j - 1) * q + 2 * q := by
  have hb := x.2.isLt
  change (j - 1) * q ≤ x.2.val + q * x.1.val ∧
    x.2.val + q * x.1.val < (j - 1) * q + 2 * q
  rcases (mem_matchingTemplateWindow_inr m q j x).mp hx with hj | ⟨_, hj⟩
  · rw [hj]
    have hlo := Nat.mul_le_mul_right q (Nat.sub_le j 1)
    have hhi := Nat.mul_le_mul_right q (show j ≤ j - 1 + 1 by omega)
    constructor <;> nlinarith
  · rw [hj]
    constructor <;> nlinarith

variable {α : Type*} {s N : ℕ}

/-- All local requests use consecutive segments of one cyclic pool. -/
@[expose] def matchingWindowMap (hN : 0 < N) (m : Fin s → ℕ) (q : ℕ)
    (old : ∀ i, Fin (m i) → α) (i : Fin s) :
    MatchingTemplateVertex (m i) q → α ⊕ Fin N
  | Sum.inl v => Sum.inl (old i v)
  | Sum.inr v => Sum.inr (cyclicRequestMap hN (fun j => m j * q) i (finProdFinEquiv v))

/-- Arbitrary identification of old inputs does not collapse a matching
window: each window contains only one old input and at most two fresh bins. -/
theorem matchingWindowMap_injOn (hN : 0 < N) (m : Fin s → ℕ) (q : ℕ)
    (old : ∀ i, Fin (m i) → α) (hpool : 2 * q ≤ N) (i : Fin s) (j : ℕ) :
    Set.InjOn (matchingWindowMap hN m q old i) (matchingTemplateWindow (m i) q j) := by
  intro x hx y hy hxy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hxj := (mem_matchingTemplateWindow_inl (m i) q j x).mp hx
      have hyj := (mem_matchingTemplateWindow_inl (m i) q j y).mp hy
      exact congrArg Sum.inl (Fin.ext (hxj.trans hyj.symm))
    | inr y => cases hxy
  | inr x =>
    cases y with
    | inl y => cases hxy
    | inr y =>
      have hxint := matching_window_fresh_interval x hx
      have hyint := matching_window_fresh_interval y hy
      have hx' : (j - 1) * q ≤ (finProdFinEquiv x).val ∧
          (finProdFinEquiv x).val < (j - 1) * q + N := ⟨hxint.1, by omega⟩
      have hy' : (j - 1) * q ≤ (finProdFinEquiv y).val ∧
          (finProdFinEquiv y).val < (j - 1) * q + N := ⟨hyint.1, by omega⟩
      have hf := cyclicRequestMap_injOn_window hN (fun j => m j * q) i ((j - 1) * q)
        hx' hy' (Sum.inr.inj hxy)
      exact congrArg Sum.inr (finProdFinEquiv.injective hf)

end ExistenceOfSteinerSystems
