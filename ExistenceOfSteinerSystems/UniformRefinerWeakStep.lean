/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerParticipation
public import ExistenceOfSteinerSystems.UniformRefinerDegree
public import ExistenceOfSteinerSystems.UniformRefinerPacket
public import Mathlib.Data.Real.Basic

/-! # Quantitative interfaces for refinement on a smaller vertex set -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset

/-- A refinement step with a smaller remainder and separate bounds for reserve
codegrees and incidences with the supports of pieces. -/
structure WeakRefinementCertificate {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (r k C μ : ℕ) (p : ι → Finset α) (X : Finset ι) (S P : Finset α)
    (D : ℝ) (m : ℕ) (p' : ι ⊕ Fin m → Finset α)
    (R Y : Finset (ι ⊕ Fin m)) (H : Finset (Finset (ι ⊕ Fin m)))
    (Z : Finset α) : Prop where
  roots : ∀ i, p' (Sum.inl i) = p i
  new_labels : ∀ e ∈ R, ∃ j, e = Sum.inr j
  refiner : IsLabeledRefinerWithRemainder r k p' R (X.map Function.Embedding.inl) Y H
  participation : HasRefinementParticipation C R (X.map Function.Embedding.inl) Y H
  uniform : ∀ e ∈ X.map Function.Embedding.inl ∪ R, (p' e).card = r
  ambient : ∀ e ∈ X.map Function.Embedding.inl ∪ R, p' e ⊆ S
  fresh : ∀ e ∈ R, (p' e ∩ P).Nonempty
  remainder_pool : Z ⊆ P
  remainder_small : Z.card ≤ S.card / 2
  remainder_large : S.card / 4 ≤ Z.card
  remainder_support : ∀ e ∈ Y, p' e ⊆ Z
  remainder_new : ∀ e ∈ Y, ∃ j, e = Sum.inr j
  remainder_multiplicity : ∀ e, (Y.filter (p' · = e)).card ≤ μ
  reserve_degree : ∀ s, s.card = r - 1 → (labeledSubsetDegree p' R s : ℝ) ≤ D
  family_degree : ∀ s, s.card = r - 1 → (refinementSubsetDegree p' H s : ℝ) ≤ D

/-- Existence of one step at a specified input and output degree budget. -/
def WeakRefinementStep (r k C μ : ℕ) (n₀ : ℕ) (input output : ℕ → ℝ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [DecidableEq ι] [Fintype ι],
    ∀ (p : ι → Finset α) (X : Finset ι) (S P : Finset α),
      n₀ ≤ S.card → P ⊆ S → S.card ≤ 3 * P.card →
      (∀ e ∈ X, (p e).card = r ∧ p e ⊆ S) →
      (∀ e, (X.filter (p · = e)).card ≤ μ) →
      (∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ input S.card) →
      ∃ m, ∃ p' : ι ⊕ Fin m → Finset α,
      ∃ R Y H Z, WeakRefinementCertificate r k C μ p X S P (output S.card) m p' R Y H Z

/-- Dense and sparse bounds share the same participation constant. The fixed
multiplicity cap is retained when the step is iterated. -/
def HasWeakRefinement (r k μ : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ,
    WeakRefinementStep r k C μ n₀ (fun n => μ * n) (fun n => A * n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      WeakRefinementStep r k C μ n₁ (fun n => ρ * n) (fun n => ε * n)

/-- A step that also controls how often one reserve support is repeated. -/
def WeakRefinementStepWithMultiplicity (r k C μ : ℕ) (n₀ : ℕ)
    (M : ℕ → ℕ) (input output : ℕ → ℝ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [DecidableEq ι] [Fintype ι],
    ∀ (p : ι → Finset α) (X : Finset ι) (S P : Finset α),
      n₀ ≤ S.card → P ⊆ S → S.card ≤ 3 * P.card →
      (∀ e ∈ X, (p e).card = r ∧ p e ⊆ S) →
      (∀ e, (X.filter (p · = e)).card ≤ μ) →
      (∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ input S.card) →
      ∃ m, ∃ p' : ι ⊕ Fin m → Finset α,
      ∃ R Y H Z, WeakRefinementCertificate r k C μ p X S P (output S.card) m p' R Y H Z ∧
        HasSupportMultiplicity p' R (M S.card)

lemma WeakRefinementStepWithMultiplicity.toStep {r k C μ n₀ : ℕ}
    {M : ℕ → ℕ} {input output : ℕ → ℝ}
    (h : WeakRefinementStepWithMultiplicity r k C μ n₀ M input output) :
    WeakRefinementStep r k C μ n₀ input output := by
  intro α ι _ _ _ _ p X S P hn hPS hSP hs hμ hd
  obtain ⟨m, p', R, Y, H, Z, hc, _⟩ := h α ι p X S P hn hPS hSP hs hμ hd
  exact ⟨m, p', R, Y, H, Z, hc⟩

end SteinerSystems.Uniform
