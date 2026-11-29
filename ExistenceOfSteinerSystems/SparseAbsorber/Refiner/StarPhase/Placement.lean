/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.WindowEmbedding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Placement of all star leaves in the target set

## Main definitions

* `starPhasePoolEmbedding`: the embedding of disjoint old and fresh pools into the vertex type.
* `starPhasePlacement`: the placement of a component's matching template in the two pools.

## Main statements

* `starPhasePlacement_fresh`: fresh template vertices are placed cyclically in the fresh pool.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type} [DecidableEq α] {U W : Finset α} {s : ℕ}

/-- Embed disjoint old and fresh vertex pools into the ambient vertex type. -/
@[expose] noncomputable def starPhasePoolEmbedding (hUW : Disjoint U W) : U ⊕ Fin W.card ↪ α where
  toFun x := match x with
    | Sum.inl x => x.val
    | Sum.inr x => ((Finset.equivFin W).symm x).val
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        have h' : (x : α) = ((W.equivFin).symm y).val := h
        exact False.elim (disjoint_left.mp hUW x.property (h'.symm ▸ ((W.equivFin).symm
          y).property))
    | inr x =>
      cases y with
      | inl y =>
        have h' : ((W.equivFin).symm x).val = (y : α) := h
        exact False.elim (disjoint_left.mp hUW y.property (h' ▸ ((W.equivFin).symm x).property))
      | inr y =>
        exact congrArg Sum.inr ((W.equivFin).symm.injective (Subtype.ext h))

private lemma starPhasePoolEmbedding_mem (hUW : Disjoint U W) (x : U ⊕ Fin W.card) :
    starPhasePoolEmbedding hUW x ∈ U ∪ W := by
  classical
  cases x with
  | inl x => exact mem_union_left _ x.property
  | inr x => exact mem_union_right _ ((W.equivFin).symm x).property

/-- Place a component's matching template in the old and fresh vertex pools. -/
@[expose] noncomputable def starPhasePlacement (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U) (i : Fin s) :
    MatchingTemplateVertex (m i) q → α :=
  starPhasePoolEmbedding hUW ∘ matchingWindowMap hW m q old i

omit [DecidableEq α] in
lemma starPhasePlacement_injOn (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U)
    (hpool : 2 * q ≤ W.card) (i : Fin s) (j : ℕ) :
    Set.InjOn (starPhasePlacement hUW hW m q old i) (matchingTemplateWindow (m i) q j) := by
  classical
  intro x hx y hy hxy
  apply matchingWindowMap_injOn hW m q old hpool i j hx hy
  exact (starPhasePoolEmbedding hUW).injective hxy

lemma starPhasePlacement_mem (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U)
    (i : Fin s) (v : MatchingTemplateVertex (m i) q) :
    starPhasePlacement hUW hW m q old i v ∈ U ∪ W :=
  starPhasePoolEmbedding_mem hUW _

lemma starPhasePlacement_ne_center (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U) (c : Fin s → α)
    (hc : ∀ i, c i ∉ U ∪ W) (i : Fin s) (v : MatchingTemplateVertex (m i) q) :
    starPhasePlacement hUW hW m q old i v ≠ c i := by
  classical
  intro h
  exact hc i (h ▸ starPhasePlacement_mem hUW hW m q old i v)

omit [DecidableEq α] in
@[simp] lemma starPhasePlacement_old (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U)
    (i : Fin s) (v : Fin (m i)) :
    starPhasePlacement hUW hW m q old i (Sum.inl v) = (old i v).val := rfl

omit [DecidableEq α] in
@[simp] lemma starPhasePlacement_fresh (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U)
    (i : Fin s) (v : Fin (m i) × Fin q) :
    starPhasePlacement hUW hW m q old i (Sum.inr v) =
      ((W.equivFin).symm (cyclicRequestMap hW (fun i => m i * q) i (finProdFinEquiv v))).val := rfl

end ExistenceOfSteinerSystems
