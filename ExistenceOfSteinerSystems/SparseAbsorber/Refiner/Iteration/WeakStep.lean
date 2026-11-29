/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Global
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The finite weak refine-down interface

A step halves the vertex set supporting the remainder. Its auxiliary degree
is bounded by a constant multiple of the current maximum degree plus one.
Fresh labels are explicitly separated from every pre-existing label.

## Main definitions

* `WeakPairRefineDownStep`: the weak pair refinement assertion above a pool-size threshold.
* `HasWeakPairRefineDown`: the existence of positive constants for weak pair refinement.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

/-- The weak pair refinement assertion above a prescribed pool-size threshold. -/
@[expose] def WeakPairRefineDownStep (k C s₀ : ℕ) : Prop :=
    ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
      (p : ι → Finset α) (X : Finset ι) (S : Finset α) (d : ℕ),
      s₀ ≤ S.card →
      (∀ i ∈ X, p i ∈ S.powersetCard 2) →
      (∀ e, (X.filter (p · = e)).card ≤ multiplicityPacketSize k) →
      (∀ v, labeledPairDegree p X v ≤ d) →
      ∃ m : ℕ, ∃ p' : (ι ⊕ Fin m) → Finset α,
      ∃ R Y : Finset (ι ⊕ Fin m), ∃ H : Finset (Finset (ι ⊕ Fin m)),
      ∃ Z : Finset α,
        (∀ i, p' (Sum.inl i) = p i) ∧
        (∀ i ∈ R, ∃ j, i = Sum.inr j) ∧
        IsLabeledPairRefinerWithRemainder k p' R (X.map Function.Embedding.inl) Y H ∧
        HasRefinementParticipation C R (X.map Function.Embedding.inl) Y H ∧
        (∀ i ∈ X.map Function.Embedding.inl ∪ R, p' i ∈ S.powersetCard 2) ∧
        Z ⊆ S ∧ Z.card ≤ S.card / 2 ∧
        (∀ i ∈ Y, p' i ⊆ Z) ∧
        (∀ e, (Y.filter (p' · = e)).card ≤ multiplicityPacketSize k) ∧
        (∀ v, labeledPairDegree p' R v ≤ C * (d + 1))

/-- Existence of positive constants for weak pair refinement. -/
@[expose] def HasWeakPairRefineDown (k : ℕ) : Prop :=
  ∃ C s₀ : ℕ, 0 < C ∧ 0 < s₀ ∧ WeakPairRefineDownStep k C s₀

end ExistenceOfSteinerSystems
