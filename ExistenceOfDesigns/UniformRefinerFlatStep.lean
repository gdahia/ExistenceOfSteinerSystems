/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerOmniBounds
public import ExistenceOfDesigns.UniformRefinerFlatness
public import ExistenceOfDesigns.RefinerParticipation
public import ExistenceOfDesigns.UniformRefinerDegree

/-! # Quantitative interfaces for the finite flatness induction -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- A single phase reduces the number of vertices outside the new pool and
then caps the remainder multiplicity. -/
structure FlatRefinementCertificate {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (r k i C μ M : ℕ) (p : ι → Finset α) (X : Finset ι) (V Z : Finset α)
    (D : ℝ) (m : ℕ) (p' : ι ⊕ Fin m → Finset α)
    (R T : Finset (ι ⊕ Fin m)) (H : Finset (Finset (ι ⊕ Fin m))) : Prop where
  roots : ∀ e, p' (Sum.inl e) = p e
  new_labels : ∀ e ∈ R, ∃ j, e = Sum.inr j
  refiner : IsLabeledRefinerWithRemainder r k p' R (X.map Function.Embedding.inl) T H
  participation : HasRefinementParticipation C R (X.map Function.Embedding.inl) T H
  uniform : ∀ e ∈ X.map Function.Embedding.inl ∪ R, (p' e).card = r
  ambient : ∀ e ∈ X.map Function.Embedding.inl ∪ R, p' e ⊆ V
  fresh : ∀ e ∈ R, (p' e ∩ Z).Nonempty
  remainder_flat : IsFlat p' T Z (i - 1)
  remainder_new : ∀ e ∈ T, ∃ j, e = Sum.inr j
  remainder_multiplicity : HasSupportMultiplicity p' T μ
  reserve_multiplicity : HasSupportMultiplicity p' R M
  reserve_degree : ∀ s, s.card = r - 1 → (labeledSubsetDegree p' R s : ℝ) ≤ D
  family_degree : ∀ s, s.card = r - 1 → (refinementSubsetDegree p' H s : ℝ) ≤ D

/-- Pools may be a small fixed fraction of the full vertex set. Their fresh
part occupies at least a third of the local ambient set. -/
def FlatRefinementStep (r k i C μ b n₀ : ℕ) (M : ℕ → ℕ)
    (input output : ℕ → ℝ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι],
    ∀ (p : ι → Finset α) (X : Finset ι) (V Y Z : Finset α),
      n₀ ≤ V.card → Y ⊆ Z → Z ⊆ V → V.card ≤ b * (Z \ Y).card →
      Z.card ≤ 3 * (Z \ Y).card →
      (∀ e ∈ X, (p e).card = r ∧ p e ⊆ V) →
      IsFlat p X Y i → HasSupportMultiplicity p X μ →
      (∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ input V.card) →
      ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R T H,
        FlatRefinementCertificate r k i C μ (M V.card) p X V Z (output V.card) m p' R T H

/-- The dense and sparse forms share fixed participation and logarithmic
multiplicity constants, for a prescribed lower bound on the pool fraction. -/
def HasDenseSparseFlatRefinement (r k i μ b : ℕ) : Prop :=
  ∃ C L : ℕ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ,
    FlatRefinementStep r k i C μ b n₀ (refinerLogBudget C L)
      (fun n => μ * n) (fun n => A * n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      FlatRefinementStep r k i C μ b n₁ (refinerLogBudget C L)
        (fun n => ρ * n) (fun n => ε * n)

end ExistenceOfDesigns.Uniform
