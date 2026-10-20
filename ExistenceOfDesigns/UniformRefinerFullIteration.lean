/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPoolIteration
public import ExistenceOfDesigns.UniformRefinerSparseMultiplicity

/-! # Dense and sparse full refiners from shrinking refinement steps -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- The refinement assertion controlling participation, multiplicity, and input and output
degrees. -/
def RefinedRefinerStep (r k C μ n₀ : ℕ) (multiplicity : ℕ → ℕ)
    (input output : ℕ → ℝ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [DecidableEq ι] [Fintype ι],
    ∀ (p : ι → Finset α) (X : Finset ι) (S P : Finset α),
      n₀ ≤ S.card → P ⊆ S → S.card ≤ 3 * P.card →
      (∀ e ∈ X, (p e).card = r ∧ p e ⊆ S) →
      (∀ e, (X.filter (p · = e)).card ≤ μ) →
      (∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ input S.card) →
      ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R H,
        RefinedRefinerCertificate r k C (multiplicity S.card)
          p X S P (output S.card) m p' R H

theorem exists_dense_full_refiner {r k C μ n₀ : ℕ} {A : ℝ} {M : ℕ → ℕ}
    (hr : 0 < r) (hA : 0 ≤ A) (hn₀ : 2 ≤ n₀) (hM : Monotone M)
    (hstep : WeakRefinementStepWithMultiplicity r k C μ n₀ M
      (fun n => μ * n) (fun n => A * n)) :
    ∃ n₁, RefinedRefinerStep r k (terminalRefinerConstant C (n₀.choose r * μ)) μ n₁
      (fun n => μ + M n * (Nat.log 2 n + 1))
      (fun n => μ * n) (fun n => (2 * A + 1) * n) := by
  let B := n₀.choose r * μ
  refine ⟨max n₀ (2 ^ B), ?_⟩
  intro α ι _ _ _ _ p X S P hn hPS hSP hs hμ hd
  classical
  have hnstep : n₀ ≤ S.card := (le_max_left _ _).trans hn
  have hnconst : 2 ^ B ≤ S.card := (le_max_right _ _).trans hn
  obtain ⟨m, p₁, R, Y, H, Z, h, hm⟩ :=
    hstep α ι p X S P hnstep hPS hSP hs hμ hd
  have hYs : ∀ i ∈ Y, p₁ i ∈ Z.powersetCard r := fun i hi =>
    mem_powersetCard.mpr ⟨h.remainder_support i hi,
      h.uniform i (h.refiner.remainder_subset hi)⟩
  obtain ⟨t, ht⟩ := exists_dense_bounded_refinement_with_multiplicity hr hA hn₀ hM hstep
    Z.card α (ι ⊕ Fin m) p₁ Y Z rfl hYs h.remainder_multiplicity
  obtain ⟨m', p', R', H', hc⟩ := h.finish_with_tail hr hPS hμ hm t ht
  refine ⟨m', p', R', H', hc.enlarge le_rfl ?_ ?_⟩
  · exact Nat.add_le_add_left
      (refinement_multiplicity_budget_step M hM (hn₀.trans hnstep) h.remainder_small) μ
  · have hz : 2 * Z.card ≤ S.card := by have := h.remainder_small; omega
    have hz' : 2 * (Z.card : ℝ) ≤ S.card := by exact_mod_cast hz
    have hc' : ((2 ^ B : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hnconst
    have := mul_le_mul_of_nonneg_left hz' hA
    change A * S.card + 2 * A * Z.card + (2 ^ B : ℕ) ≤ (2 * A + 1) * S.card
    nlinarith

/-- A first sparse step puts every new support into contact with the pool.
Sparse iteration inside its remainder preserves that condition. -/
theorem exists_sparse_full_refiner {r k C μ B : ℕ} {a : ℝ} {M : ℕ → ℕ}
    (hr : 0 < r) (ha : 0 ≤ a) (hM : Monotone M)
    (hdense : ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι],
      ∀ (p : ι → Finset α) (X : Finset ι) (S : Finset α),
        (∀ i ∈ X, p i ∈ S.powersetCard r) →
        (∀ e, (X.filter (p · = e)).card ≤ μ) →
        ∃ t : BoundedRefinement r k C B p X S (a * S.card),
          HasSupportMultiplicity t.support t.reserve (M S.card * (Nat.log 2 S.card + 1)))
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      WeakRefinementStepWithMultiplicity r k C μ n₁ M
        (fun n => ρ * n) (fun n => ε * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁, RefinedRefinerStep r k (terminalRefinerConstant C B) μ n₁
      (fun n => μ + M n * (Nat.log 2 n + 1))
      (fun n => ρ * n) (fun n => ε * n) := by
  obtain ⟨ρ₀, hρ₀, n₀, htail⟩ := exists_sparse_bounded_refinement_with_multiplicity
    ha hM hdense hstep (ε / 4) (by positivity)
  let δ := min (ε / 4) (ρ₀ / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨ρ₁, hρ₁, n₁, hfirst⟩ := hstep δ hδ
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * (2 ^ B : ℕ) / ε : ℝ)
  let ρ := min ρ₁ (ρ₀ / 16)
  refine ⟨ρ, lt_min hρ₁ (by positivity), max n₁ (max (4 * n₀) (max 8 n₂)), ?_⟩
  intro α ι _ _ _ _ p X S P hn hPS hSP hs hμ hd
  classical
  have hn₁ : n₁ ≤ S.card := (le_max_left _ _).trans hn
  have hn₀ : 4 * n₀ ≤ S.card := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnrest : max 8 n₂ ≤ S.card := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn8 : 8 ≤ S.card := (le_max_left _ _).trans hnrest
  have hnconst : n₂ ≤ S.card := (le_max_right _ _).trans hnrest
  have hnnonneg : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hρρ₁ : ρ ≤ ρ₁ := min_le_left _ _
  have hρsmall : ρ ≤ ρ₀ / 16 := min_le_right _ _
  have hδsmall : δ ≤ ρ₀ / 16 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨m, p₁, R, Y, H, Z, h, hm⟩ := hfirst α ι p X S P hn₁ hPS hSP hs hμ
    (fun s hsc => (hd s hsc).trans (mul_le_mul_of_nonneg_right hρρ₁ hnnonneg))
  have hZlarge : S.card ≤ 8 * Z.card := by have := h.remainder_large; omega
  have hZthreshold : n₀ ≤ Z.card := by have := h.remainder_large; omega
  have hZsmall : Z.card ≤ S.card := by have := h.remainder_small; omega
  have hYsupported : ∀ i ∈ Y, p₁ i ∈ Z.powersetCard r := fun i hi =>
    mem_powersetCard.mpr ⟨h.remainder_support i hi,
      h.uniform i (h.refiner.remainder_subset hi)⟩
  have hYdegree : ∀ s, s.card = r - 1 →
      (labeledSubsetDegree p₁ Y s : ℝ) ≤ ρ₀ * Z.card := by
    intro s hsc
    have hmono := labeledSubsetDegree_mono p₁ h.refiner.remainder_subset s
    rw [labeledSubsetDegree_union p₁ h.refiner.disjoint.symm,
      labeledSubsetDegree_map_preserving_support p p₁ Function.Embedding.inl h.roots] at hmono
    have hmono' : (labeledSubsetDegree p₁ Y s : ℝ) ≤
        labeledSubsetDegree p X s + labeledSubsetDegree p₁ R s := by exact_mod_cast hmono
    have hd₁ := hd s hsc
    have hd₂ := h.reserve_degree s hsc
    have h1 := mul_le_mul_of_nonneg_right hρsmall hnnonneg
    have h2 := mul_le_mul_of_nonneg_right hδsmall hnnonneg
    have hz : (S.card : ℝ) ≤ 8 * Z.card := by exact_mod_cast hZlarge
    have h3 := mul_le_mul_of_nonneg_left hz hρ₀.le
    nlinarith
  obtain ⟨t, ht⟩ := htail α (ι ⊕ Fin m) p₁ Y Z hZthreshold hYsupported
    h.remainder_multiplicity hYdegree
  obtain ⟨m', p', R', H', hc⟩ := h.finish_with_tail hr hPS hμ hm t ht
  refine ⟨m', p', R', H', hc.enlarge le_rfl ?_ ?_⟩
  · exact Nat.add_le_add_left
      (refinement_multiplicity_budget_step M hM (by omega) h.remainder_small) μ
  · have hn₂' : (n₂ : ℝ) ≤ S.card := by exact_mod_cast hnconst
    have hconst : ((2 ^ B : ℕ) : ℝ) ≤ ε / 2 * S.card := by
      have hh := (div_lt_iff₀ hε).mp hn₂
      have := mul_le_mul_of_nonneg_left hn₂' hε.le
      nlinarith
    have hz : (Z.card : ℝ) ≤ S.card := by exact_mod_cast hZsmall
    have h1 := mul_le_mul_of_nonneg_right hδε hnnonneg
    have h2 := mul_le_mul_of_nonneg_left hz (show 0 ≤ ε / 4 by positivity)
    change δ * S.card + ε / 4 * Z.card + (2 ^ B : ℕ) ≤ ε * S.card
    linarith

end ExistenceOfDesigns.Uniform
