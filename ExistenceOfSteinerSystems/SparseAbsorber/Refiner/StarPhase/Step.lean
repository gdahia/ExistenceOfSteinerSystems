/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The finite star-refinement interface used in refine-down

## Main definitions

* `PairStarRefinementStep`: the local pair-star refinement assertion with bounded participation
  and degree.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

/-- The local pair-star refinement assertion with bounded participation and degree. -/
@[expose] def PairStarRefinementStep (k C : ℕ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p : ι → Finset α) (X : Finset ι) (S U W : Finset α),
    (∀ i ∈ X, p i ∈ S.powersetCard 2) → U ⊆ S → W ⊆ S →
    Disjoint U W → 2 * (k - 1) ≤ W.card →
    (∀ i ∈ X, ∃ v ∈ p i, v ∈ U) →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ),
    ∃ p' : (ι ⊕ κ) → Finset α, ∃ R Y : Finset (ι ⊕ κ),
    ∃ H : Finset (Finset (ι ⊕ κ)),
      (∀ i, p' (Sum.inl i) = p i) ∧
      (∀ i, Sum.inl i ∉ R) ∧
      IsLabeledPairRefinerWithRemainder k p' R (X.map Function.Embedding.inl) Y H ∧
      HasRefinementParticipation C R (X.map Function.Embedding.inl) Y H ∧
      (∀ i ∈ X.map Function.Embedding.inl ∪ R, p' i ∈ S.powersetCard 2) ∧
      (∀ i ∈ Y, p' i ⊆ U ∪ W) ∧
      (∀ v, labeledPairDegree p' R v ≤
        C * (labeledPairDegree p X v + X.card / W.card + 1))

end ExistenceOfSteinerSystems
