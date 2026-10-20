/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerToOmni
public import ExistenceOfDesigns.UniformRefinerFullIteration
public import ExistenceOfDesigns.UniformRefinerWeakBounds
public import ExistenceOfDesigns.UniformRefinerLogBudget

/-! # Dense and sparse omni-absorbers from shrinking refinements -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

private def RefinerToOmniConversion (r k C K : ℕ) (A : ℝ) (n : ℕ) : Prop :=
  ∀ (α ι : Type) [DecidableEq α] [DecidableEq ι]
    (p : ι → Finset α) (X : Finset ι) (S P : Finset α) (D : ℝ) (M m : ℕ)
    (q : ι ⊕ Fin m → Finset α) (R : Finset (ι ⊕ Fin m))
    (H : Finset (Finset (ι ⊕ Fin m))),
    S.card = n → P ⊆ S → n ≤ 3 * P.card → 1 ≤ D → D ≤ A * n →
    RefinedRefinerCertificate r k C M p X S P D m q R H →
    ∃ m', ∃ p' : ι ⊕ Fin m' → Finset α, ∃ R' H',
      RefinedOmniCertificate r k K (M + K) p X S P ((K : ℝ) * D) m' p' R' H'

private lemma full_step_to_omni {r k C K μ n₀ n₁ : ℕ} {A a : ℝ}
    {M : ℕ → ℕ} {input : ℕ → ℝ}
    (hconv : ∀ n ≥ n₁, RefinerToOmniConversion r k C K A n)
    (hstep : RefinedRefinerStep r k C μ n₀ M input (fun n => a * n))
    (ha : 0 < a) (haA : a ≤ A) :
    ∃ n₂, RefinedOmniStep r k K μ n₂ (fun n => M n + K) input (fun n => (K : ℝ) * a * n) := by
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1/a)
  refine ⟨max n₀ (max n₁ n₂), ?_⟩
  intro α ι _ _ _ _ p X S P hn hPS hSP hs hμ hd
  have hn₀ : n₀ ≤ S.card := (le_max_left _ _).trans hn
  have hn₁ : n₁ ≤ S.card := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnn₂ : n₂ ≤ S.card := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hbudget : 1 ≤ a * (S.card : ℝ) := by
    have hh : 1/a < (S.card : ℝ) := hn₂.trans_le (Nat.cast_le.mpr hnn₂)
    have := (div_lt_iff₀ ha).mp hh
    nlinarith
  obtain ⟨m, q, R, H, hc⟩ := hstep α ι p X S P hn₀ hPS hSP hs hμ hd
  obtain ⟨m', q', R', H', ho⟩ := hconv S.card hn₁ α ι p X S P (a * S.card) (M S.card)
    m q R H rfl hPS hSP hbudget (mul_le_mul_of_nonneg_right haA (Nat.cast_nonneg _)) hc
  exact ⟨m', q', R', H', by simpa only [mul_assoc] using ho⟩

private lemma RefinedOmniStep.mono_budgets {r k C C' μ n₀ : ℕ}
    {M M' : ℕ → ℕ} {input output output' : ℕ → ℝ}
    (h : RefinedOmniStep r k C μ n₀ M input output)
    (hC : C ≤ C') (hM : ∀ n, M n ≤ M' n) (houtput : ∀ n, output n ≤ output' n) :
    RefinedOmniStep r k C' μ n₀ M' input output' := by
  intro α ι _ _ _ _ p X S P hn hPS hSP hs hμ hd
  obtain ⟨m, q, R, H, hc⟩ := h α ι p X S P hn hPS hSP hs hμ hd
  exact ⟨m, q, R, H, hc.mono_bounds hC (hM S.card) (houtput S.card)⟩

/-- The logarithmic multiplicity budget absorbs all shrinking stages and the
constant loss from replacing bounded pieces by private finite absorbers. -/
theorem HasDenseSparseWeakRefinement.toOmni {r k μ : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (h : HasDenseSparseWeakRefinement r k μ) : HasDenseSparseOmni r k μ := by
  obtain ⟨C, L, hC, A, hA, n₀, hdense, hsparse⟩ := h
  let nbase := max n₀ 2
  let M := refinerLogBudget C L
  have hM : Monotone M := refinerLogBudget_mono C L
  have hdense' : WeakRefinementStepWithMultiplicity r k C μ nbase M
      (fun n => μ * n) (fun n => A * n) := by
    intro α ι _ _ _ _ p X S P hn hPS hSP hs hμ hd
    exact hdense α ι p X S P ((le_max_left n₀ 2).trans hn) hPS hSP hs hμ hd
  let B := nbase.choose r * μ
  let C₁ := terminalRefinerConstant C B
  have hbase : 2 ≤ nbase := le_max_right _ _
  obtain ⟨ndense, hfull_dense⟩ := exists_dense_full_refiner hr hA.le hbase hM hdense'
  have hbounded : ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι],
      ∀ (p : ι → Finset α) (X : Finset ι) (S : Finset α),
        (∀ i ∈ X, p i ∈ S.powersetCard r) →
        (∀ e, (X.filter (p · = e)).card ≤ μ) →
        ∃ t : BoundedRefinement r k C B p X S ((2 * A) * S.card),
          HasSupportMultiplicity t.support t.reserve (M S.card * (Nat.log 2 S.card + 1)) := by
    intro α ι _ _ _ _ p X S hs hμ
    exact exists_dense_bounded_refinement_with_multiplicity hr hA.le hbase hM hdense'
      S.card α ι p X S rfl hs hμ
  obtain ⟨K, hK, hconvert⟩ := exists_refiner_to_omni_constants r k C₁ hr hrk (2 * A + 2)
  have hconvert' : ∀ᶠ n : ℕ in atTop, RefinerToOmniConversion r k C₁ K (2 * A + 2) n := hconvert
  obtain ⟨nconv, hnconv⟩ := eventually_atTop.mp hconvert'
  obtain ⟨J, hJ⟩ := exists_refinerLogBudget_iteration C L
  let C₂ := μ + J + K
  have hKC : K ≤ C₂ := by dsimp [C₂]; omega
  have hmult : ∀ n, μ + M n * (Nat.log 2 n + 1) + K ≤ refinerLogBudget C₂ (L + 1) n := by
    intro n
    rw [show C₂ = μ + J + K from rfl, refinerLogBudget_add, refinerLogBudget_add]
    exact Nat.add_le_add (Nat.add_le_add (refinerLogBudget_ge μ (L + 1) n) (hJ n))
      (refinerLogBudget_ge K (L + 1) n)
  obtain ⟨nfinal, hfinal⟩ := full_step_to_omni hnconv hfull_dense
    (show 0 < 2 * A + 1 by positivity) (by linarith)
  refine ⟨C₂, L + 1, lt_of_lt_of_le hK hKC, (K : ℝ) * (2 * A + 1), by positivity, nfinal,
    hfinal.mono_budgets hKC hmult (fun _ => le_rfl), ?_⟩
  intro ε hε
  let δ := min (ε/(K : ℝ)) (2 * A + 2)
  have hδ : 0 < δ := lt_min (div_pos hε (Nat.cast_pos.mpr hK)) (by positivity)
  have hδA : δ ≤ 2 * A + 2 := min_le_right _ _
  have hKδ : (K : ℝ) * δ ≤ ε := by
    have hh := (min_le_left (ε/(K : ℝ)) (2 * A + 2))
    simpa only [δ, mul_comm] using (le_div_iff₀ (Nat.cast_pos.mpr hK)).mp hh
  obtain ⟨ρ, hρ, nsparse, hfull_sparse⟩ := exists_sparse_full_refiner hr
    (show 0 ≤ 2 * A by positivity) hM hbounded hsparse δ hδ
  obtain ⟨nfinal', hfinal'⟩ := full_step_to_omni hnconv hfull_sparse hδ hδA
  refine ⟨ρ, hρ, nfinal', hfinal'.mono_budgets hKC hmult ?_⟩
  intro n
  exact mul_le_mul_of_nonneg_right hKδ (Nat.cast_nonneg n)

end ExistenceOfDesigns.Uniform
