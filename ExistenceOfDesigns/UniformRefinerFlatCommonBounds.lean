/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFlatBudgets
public import ExistenceOfDesigns.UniformRefinerLogBudget

/-! # Common constants for the finite family of flatness phases -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

theorem exists_common_flat_phase_bounds {r k q μ b : ℕ} (hq : 0 < q)
    (h : ∀ i, 0 < i → i ≤ q → HasDenseSparseFlatRefinement r k i μ b) :
    ∃ C L : ℕ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧ ∃ n₀,
      (∀ i, 0 < i → i ≤ q →
        FlatRefinementStep r k i C μ b n₀ (refinerLogBudget C L)
          (fun n => μ * n) (fun n => A * n)) ∧
      (∀ i, 0 < i → i ≤ q → ∀ ε : ℝ, 0 < ε →
        ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁,
          FlatRefinementStep r k i C μ b n₁ (refinerLogBudget C L)
            (fun n => ρ * n) (fun n => ε * n)) := by
  classical
  have hf : ∀ i : Fin q, HasDenseSparseFlatRefinement r k (i.val + 1) μ b :=
    fun i => h _ (by omega) (by omega)
  choose C L hC A hA n hd hs using hf
  let C₀ := ∑ i, C i
  let L₀ := ∑ i, L i
  let A₀ := ∑ i, A i
  let n₀ := ∑ i, n i
  have hCl (i : Fin q) : C i ≤ C₀ :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hLl (i : Fin q) : L i ≤ L₀ :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hAl (i : Fin q) : A i ≤ A₀ :=
    single_le_sum (fun j _ => (hA j).le) (mem_univ i)
  have hnl (i : Fin q) : n i ≤ n₀ :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hm (i : Fin q) (v : ℕ) : refinerLogBudget (C i) (L i) v ≤ refinerLogBudget C₀ L₀ v :=
    (refinerLogBudget_mono_constant (hCl i) (L i) v).trans
      (refinerLogBudget_mono_exponent C₀ v (hLl i))
  refine ⟨C₀, L₀, (hC ⟨0, hq⟩).trans_le (hCl _), A₀,
    (hA ⟨0, hq⟩).trans_le (hAl _), n₀, ?_, ?_⟩
  · intro i hi hiq
    let j : Fin q := ⟨i - 1, by omega⟩
    have hj : j.val + 1 = i := by dsimp [j]; omega
    have hh := (hd j).mono_budgets (hCl j) (hnl j) (hm j)
      (fun _ => le_rfl)
      (fun v => mul_le_mul_of_nonneg_right (hAl j) (Nat.cast_nonneg v))
    simpa only [hj] using hh
  · intro i hi hiq ε hε
    let j : Fin q := ⟨i - 1, by omega⟩
    have hj : j.val + 1 = i := by dsimp [j]; omega
    obtain ⟨ρ, hρ, n₁, hh⟩ := hs j ε hε
    refine ⟨ρ, hρ, n₁, ?_⟩
    simpa only [hj] using hh.mono_budgets (hCl j) le_rfl (hm j)
      (fun _ => le_rfl) (fun _ => le_rfl)

end ExistenceOfDesigns.Uniform
