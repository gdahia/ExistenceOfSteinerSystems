/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerOmni
public import ExistenceOfSteinerSystems.UniformRefinerDegree
public import ExistenceOfSteinerSystems.UniformRefinerCliqueBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Refined omni-absorbers with degree and multiplicity bounds -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset

/-- Quantitative data for an omni-absorber inside a prescribed vertex set.
The support multiplicity budget is separate from the fixed participation bound. -/
structure RefinedOmniCertificate {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (r k C M : ℕ) (p : ι → Finset α) (X : Finset ι) (S P : Finset α)
    (D : ℝ) (m : ℕ) (p' : ι ⊕ Fin m → Finset α)
    (A : Finset (ι ⊕ Fin m)) (H : Finset (Finset (ι ⊕ Fin m))) : Prop where
  roots : ∀ i, p' (Sum.inl i) = p i
  new_labels : ∀ e ∈ A, ∃ j, e = Sum.inr j
  omni : IsLabeledOmniAbsorber r k p' A (X.map Function.Embedding.inl) H
  uniform : ∀ e ∈ X.map Function.Embedding.inl ∪ A, (p' e).card = r
  ambient : ∀ e ∈ X.map Function.Embedding.inl ∪ A, p' e ⊆ S
  fresh : ∀ e ∈ A, (p' e ∩ P).Nonempty
  old_card : ∀ Q ∈ H, (Q ∩ X.map Function.Embedding.inl).card ≤ 1
  participation : ∀ e, Pseudorandom.degree H e ≤ C
  multiplicity : ∀ e, ((X.map Function.Embedding.inl ∪ A).filter (p' · = e)).card ≤ M
  reserve_degree : ∀ s, s.card = r - 1 → (labeledSubsetDegree p' A s : ℝ) ≤ D

/-- Existence of refined omni-absorbers with specified input and reserve budgets. -/
def RefinedOmniStep (r k C μ n₀ : ℕ) (multiplicity : ℕ → ℕ) (input output : ℕ → ℝ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [DecidableEq ι] [Fintype ι],
    ∀ (p : ι → Finset α) (X : Finset ι) (S P : Finset α),
      n₀ ≤ S.card → P ⊆ S → S.card ≤ 3 * P.card →
      (∀ e ∈ X, (p e).card = r ∧ p e ⊆ S) →
      (∀ e, (X.filter (p · = e)).card ≤ μ) →
      (∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ input S.card) →
      ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ A H,
        RefinedOmniCertificate r k C (multiplicity S.card) p X S P (output S.card) m p' A H

/-- A fixed power of a logarithm, rounded up to an integer budget. -/
noncomputable def refinerLogBudget (C L n : ℕ) : ℕ :=
  C * ⌈(1 + Real.log ((n : ℝ) + 1)) ^ L⌉₊

/-- Participation is bounded by a constant; support multiplicity is bounded by
a fixed power of a logarithm, uniformly in the requested sparse degree. -/
def HasDenseSparseOmni (r k μ : ℕ) : Prop :=
  ∃ C L : ℕ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ,
    RefinedOmniStep r k C μ n₀ (refinerLogBudget C L) (fun n => μ * n) (fun n => A * n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      RefinedOmniStep r k C μ n₁ (refinerLogBudget C L) (fun n => ρ * n) (fun n => ε * n)

end SteinerSystems.Uniform
