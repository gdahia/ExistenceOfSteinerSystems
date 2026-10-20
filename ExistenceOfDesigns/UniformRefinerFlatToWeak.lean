/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerFlatIterationFinite
public import ExistenceOfDesigns.UniformRefinerFlatCommonBounds
public import ExistenceOfDesigns.UniformRefinerPools
public import ExistenceOfDesigns.UniformRefinerWeakBounds

/-! # From finitely many flatness phases to a shrinking refinement step -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

lemma FlatChainStep.mono_constants {r k t C C' μ b n₀ : ℕ}
    {M M' : ℕ → ℕ} {input output : ℕ → ℝ}
    (h : FlatChainStep r k t C μ b n₀ M input output)
    (hC : C ≤ C') (hM : ∀ n, M n ≤ M' n) :
    FlatChainStep r k t C' μ b n₀ M' input output := by
  intro α ι _ _ _ _ p X V pool hn ha hp hg hs hf hm hd
  obtain ⟨m, p', R, T, H, hc⟩ := h α ι p X V pool hn ha hp hg hs hf hm hd
  exact ⟨m, p', R, T, H, hc.mono_constants hC (hM V.card) le_rfl⟩

theorem FlatChainStep.toWeak {r k C μ n₀ : ℕ}
    {M : ℕ → ℕ} {input output : ℕ → ℝ} (hr : 0 < r)
    (h : FlatChainStep r k r C μ (12 * 2 ^ r) n₀ M input output) :
    WeakRefinementStepWithMultiplicity r k C μ (max n₀ (12 * 2 ^ r)) M input output := by
  intro α ι _ _ _ _ p X V P hn hPV hVP hs hμ hd
  classical
  obtain ⟨pool, hlast, hP, hlo, hhi, hanti, hpV, hgap⟩ :=
    exists_refiner_phase_pools r hr V P hPV hVP ((le_max_right _ _).trans hn)
  have hflat : IsFlat p X (pool r) r := by
    intro e he
    rw [hlast, sdiff_empty, (hs e he).1]
  obtain ⟨m, p', R, T, H, hc⟩ := h α ι p X V pool ((le_max_left _ _).trans hn)
    hanti (hpV 0) hgap hs hflat hμ hd
  refine ⟨m, p', R, T, H, pool 0,
    ⟨hc.roots, hc.new_labels, hc.refiner, hc.participation, hc.uniform, hc.ambient,
      ?_, hP, hhi, hlo, ?_, hc.remainder_new, hc.remainder_multiplicity,
      hc.reserve_degree, hc.family_degree⟩, hc.reserve_multiplicity⟩
  · intro e he
    obtain ⟨v, hv⟩ := hc.fresh e he
    exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hP (mem_inter.mp hv).2⟩⟩
  · intro e he
    have hh : (p' e \ pool 0).card ≤ 0 := hc.remainder_flat e he
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

/-- All constants are fixed before the requested sparse density is chosen.
There are only `r` flatness phases, followed by a smaller capped remainder. -/
theorem has_dense_sparse_weak_refinement_of_flat_phases {r k μ : ℕ} (hr : 0 < r)
    (h : ∀ i, 0 < i → i ≤ r →
      HasDenseSparseFlatRefinement r k i μ (12 * 2 ^ r)) :
    HasDenseSparseWeakRefinement r k μ := by
  obtain ⟨C, L, hC, A, hA, n₀, hd, hs⟩ := exists_common_flat_phase_bounds hr h
  have hCC : C ≤ r * C := by nlinarith
  have hm (n : ℕ) : r * refinerLogBudget C L n ≤ refinerLogBudget (r * C) L n := by
    unfold refinerLogBudget
    exact le_of_eq (mul_assoc _ _ _).symm
  have hdense := ((dense_flat_chain hr hd r hr le_rfl).mono_constants hCC hm).toWeak hr
  refine ⟨r * C, L, Nat.mul_pos hr hC, r * A, mul_pos (Nat.cast_pos.mpr hr) hA,
    max n₀ (12 * 2 ^ r), hdense, ?_⟩
  intro ε hε
  obtain ⟨ρ, hρ, n₁, hh⟩ := sparse_flat_chain hs r hr le_rfl ε hε
  exact ⟨ρ, hρ, max n₁ (12 * 2 ^ r), (hh.mono_constants hCC hm).toWeak hr⟩

end ExistenceOfDesigns.Uniform
