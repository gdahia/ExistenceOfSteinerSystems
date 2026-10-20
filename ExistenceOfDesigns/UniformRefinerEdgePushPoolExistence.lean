/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerEdgePushCompletions
public import ExistenceOfDesigns.UniformRefinerEdgePushGlobalPool

/-! # Existence of the first general-uniformity flatness phase -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter
universe u v

/-- A pool phase with explicit reserve and refinement incidence bounds at
both relevant ranks. Original labels are retained by the left inclusion. -/
def HasEdgePushPoolPhase {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (r k M : ℕ) (p : ι → Finset α) (X : Finset ι) (V U : Finset α) (A B : ℕ) : Prop :=
  ∃ R Y : Finset (GlobalEdgePushLabel α ι M),
    ∃ H : Finset (Finset (GlobalEdgePushLabel α ι M)),
      IsLabeledRefinerWithRemainder r k (globalEdgePushSupport p M)
        R (X.map Function.Embedding.inl) Y H ∧
      RefinesEverySubset R (X.map Function.Embedding.inl) Y H ∧
      HasRefinementParticipation (k.choose r + 1) R (X.map Function.Embedding.inl) Y H ∧
      (∀ i, Sum.inl i ∉ R) ∧
      (∀ j ∈ X.map Function.Embedding.inl ∪ R,
        (globalEdgePushSupport p M j).card = r ∧ globalEdgePushSupport p M j ⊆ V) ∧
      (∀ j ∈ R ∪ Y, ∃ v ∈ globalEdgePushSupport p M j, v ∈ U) ∧
      (∀ s, s.card = r - 1 → labeledSubsetDegree (globalEdgePushSupport p M) R s ≤
        M * (k - r + 1) * A) ∧
      (∀ s, s.card = r → labeledSubsetDegree (globalEdgePushSupport p M) R s ≤ M * B) ∧
      (∀ s, s.card = r - 1 →
        (H.filter (fun Q => s ⊆ Q.biUnion (globalEdgePushSupport p M))).card ≤ A) ∧
      (∀ s, s.card = r →
        (H.filter (fun Q => s ⊆ Q.biUnion (globalEdgePushSupport p M))).card ≤ B) ∧
      R.card ≤ M * k.choose r * X.card ∧ H.card ≤ X.card

/-- Bounded input multiplicity allows the first flatness phase at every
sufficiently large order, with codegree linear in the original codegree and
constant full-rank multiplicity. This includes uniformity one. -/
theorem exists_edgePush_pool_refiner_fraction_constants (r k M μ b : ℕ) (hb : 0 < b)
    (hr : 0 < r) (hk : r < k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M) :
    ∃ q K : ℕ, 0 < q ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type u) [DecidableEq α] (ι : Type v) [DecidableEq ι]
        (V : Finset α) (X : Finset ι) (p : ι → Finset α) (U : Finset α) (D : ℕ),
        V.card = n → U ⊆ V → n ≤ b * U.card → 0 < D →
        (∀ i ∈ X, p i ⊆ V) → (∀ i ∈ X, (p i).card = r) →
        HasSupportMultiplicity p X μ →
        (∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D) →
        HasEdgePushPoolPhase r k M p X V U (K * D) (μ + q) := by
  obtain ⟨q, K, hq, hK, hcompletion⟩ := exists_edgePush_pool_completion_fraction_constants r k
    μ b hb hr hk
  refine ⟨q, K, hq, hK, ?_⟩
  filter_upwards [hcompletion] with n hn
  intro α _ ι _ V X p U D hV hUV hU hD hpV hpr hmult hdegree
  obtain ⟨S, hS, hload, hfull⟩ := hn α ι V X p U D hV hUV hU hD hpV hpr hmult hdegree
  exact edgePush_pool_refiner_of_completions r k M hr hk.le hM hmod p S X X V U (K * D) (μ + q)
    (Subset.refl _) hpr hpV hUV (fun i hi => (hS i hi).1)
    (fun i hi => (hS i hi).2.1) (fun i hi => (hS i hi).2.2)
    (by intro i hi; simp at hi) hload hfull

/-- The one-third-pool specialization. -/
theorem exists_edgePush_pool_refiner_constants (r k M μ : ℕ)
    (hr : 0 < r) (hk : r < k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M) :
    ∃ q K : ℕ, 0 < q ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type u) [DecidableEq α] (ι : Type v) [DecidableEq ι]
        (V : Finset α) (X : Finset ι) (p : ι → Finset α) (U : Finset α) (D : ℕ),
        V.card = n → U ⊆ V → n ≤ 3 * U.card → 0 < D →
        (∀ i ∈ X, p i ⊆ V) → (∀ i ∈ X, (p i).card = r) →
        HasSupportMultiplicity p X μ →
        (∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D) →
        HasEdgePushPoolPhase r k M p X V U (K * D) (μ + q) :=
  exists_edgePush_pool_refiner_fraction_constants r k M μ 3 (by norm_num) hr hk hM hmod

end ExistenceOfDesigns.Uniform
