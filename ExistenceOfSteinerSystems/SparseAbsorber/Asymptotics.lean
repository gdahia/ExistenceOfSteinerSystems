/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.FiniteAbsorber.Size
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import ExistenceOfSteinerSystems.SparseAbsorber.Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Lemma

/-!
# From sparse refiners to sparse absorbers

The refiner hypothesis records the output of the refined-absorption construction, with explicit
constants. The conversion below proves all finite absorber placement and asymptotic parameter
choices.

## Main definitions

* `HasSparsePairRefinersAt`: at a fixed order, every sparse graph has a pair refiner with
  bounded pieces and small relative refinement degree.
* `HasSparsePairRefiners`: refiners with pieces on at most `2 ^ (2 ^ 6 * k ^ 4)` vertices at every
  relative refinement degree `δ ≤ 1`, for graphs of relative maximum degree
  `(δ / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)` on at least the inverse of that many vertices.
* `HasSparseAbsorbers`: every sparse graph has a universal absorber of arbitrarily small relative
  maximum degree.

## Main statements

* `sparse_embedding_budgets`: the degree and space budgets of the embedding theorem at an
  explicit relative degree, above an explicit order.
* `HasSparsePairRefiners.hasSparseAbsorbers`: sparse refiners and finite absorbers give sparse
  absorbers.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Filter

/-- At order `n`, every graph of maximum degree at most `ρ * n` has a pair refiner whose pieces
span at most `C` vertices, with maximum degree and vertex participation at most `δ * n` and with
at most `δ * n ^ 2` pieces. -/
@[expose] def HasSparsePairRefinersAt (k C : ℕ) (ρ δ : ℝ) (n : ℕ) : Prop :=
  ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard 2 →
    (∀ v, Pseudorandom.degree X v ≤ ρ * n) →
    ∃ R : Finset (Finset (Fin n)), ∃ H : Finset (Finset (Finset (Fin n))),
      IsPairRefiner k R X H ∧ Pseudorandom.IsUniform (X ∪ R) 2 ∧
      (∀ Q ∈ H, (Q.biUnion id).card ≤ C) ∧
      (∀ v, Pseudorandom.degree (X ∪ R) v ≤ δ * n) ∧
      (∀ v, (H.filter (fun Q => v ∈ Q.biUnion id)).card ≤ δ * n) ∧
      H.card ≤ δ * n ^ 2

private lemma HasSparsePairRefinersAt.mono {k C n : ℕ} {ρ δ δ' : ℝ}
    (h : HasSparsePairRefinersAt k C ρ δ n) (hδ : δ ≤ δ') : HasSparsePairRefinersAt k C ρ δ' n := by
  intro X hX hXdeg
  obtain ⟨R, H, href, hunif, hsize, hdeg, hinc, hcard⟩ := h X hX hXdeg
  refine ⟨R, H, href, hunif, hsize, ?_, ?_, ?_⟩
  · intro v
    grw [hdeg v, hδ]
  · intro v
    grw [hinc v, hδ]
  · grw [hcard, hδ]

/-- Sparse pair refiners with explicit constants. For every `0 < δ ≤ 1`, put
`ρ = (δ / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)`. On at least `1 / ρ` vertices, every graph of
maximum degree at most `ρ * n` has a pair refiner whose pieces span at most
`2 ^ (2 ^ 6 * k ^ 4)` vertices, with maximum degree and vertex participation at most `δ * n`
and with at most `δ * n ^ 2` pieces. -/
@[expose] def HasSparsePairRefiners (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ n : ℕ, (2 ^ (2 ^ 9 * k ^ 4) / δ) ^ (2 ^ 4 * k ^ 2) ≤ n →
    HasSparsePairRefinersAt k (2 ^ (2 ^ 6 * k ^ 4)) ((δ / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2))
      δ n

/-- The explicit refiners at every relative degree `δ`, in the eventual form used by the
absorber construction. -/
private lemma HasSparsePairRefiners.eventually {k : ℕ} (href : HasSparsePairRefiners k) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ n : ℕ in atTop, HasSparsePairRefinersAt k (2 ^ (2 ^ 6 * k ^ 4)) ρ δ n := by
  have hδ₁ : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨(min δ 1 / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2), by positivity,
    eventually_atTop.2 ⟨⌈(2 ^ (2 ^ 9 * k ^ 4) / min δ 1) ^ (2 ^ 4 * k ^ 2)⌉₊, ?_⟩⟩
  intro n hn
  exact (href (min δ 1) hδ₁ (min_le_right _ _) n (Nat.ceil_le.mp hn)).mono (min_le_left _ _)

private lemma sparse_embedding_floor_bounds (n : ℕ) (τ : ℝ) (_hτ : 0 < τ)
    (hn : 8 ≤ (n : ℝ)) (hτn : 2 ≤ τ * n) :
    0 < ⌊τ * n⌋₊ ∧ τ * n / 2 ≤ (⌊τ * n⌋₊ : ℝ) ∧
      (n : ℝ) / 8 ≤ (⌊(n : ℝ) / 4⌋₊ : ℝ) := by
  have ht := Nat.lt_floor_add_one (τ * n)
  have hz := Nat.lt_floor_add_one ((n : ℝ) / 4)
  have htl : 1 ≤ (⌊τ * n⌋₊ : ℝ) := by linarith
  exact ⟨by exact_mod_cast (show (0 : ℝ) < (⌊τ * n⌋₊ : ℝ) by linarith),
    by linarith, by linarith⟩

/-- The degree and space budgets from constants `τ` and `δ = τ / (64 * (M + 1))`, once `τ * n`
is at least `2` and at least `M`. -/
private lemma sparse_embedding_budgets_of_constants (C N M : ℕ) {ε τ δ : ℝ} (hτ : 0 < τ)
    (hδ : 0 < δ) (hτε : 4 * τ ≤ ε) (hτspace : 16 * ((C + N : ℕ) + 1 : ℝ) * τ ≤ 1)
    (hδeq : 64 * ((M : ℝ) + 1) * δ = τ) {n : ℕ} (hn8 : 8 ≤ (n : ℝ)) (hτn : 2 ≤ τ * n)
    (hnC : 4 * ((C + N : ℕ) + 2 * (C + N : ℕ) * M + 1 : ℝ) ≤ n) (hMn : (M : ℝ) ≤ τ * n) :
    ∃ T Z D : ℕ, 0 < T ∧
      (∀ a : ℕ, (a : ℝ) ≤ δ * n → a ≤ D) ∧
      2 * M * δ * (n : ℝ) ^ 2 ≤ (T : ℝ) * Z ∧
      C + Z + N + 2 * (C + N) * (D + T + M + M * D) < n ∧
      ((D + T + M + M * D : ℕ) : ℝ) ≤ ε * n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨hTpos, hTlow, hZlow⟩ := sparse_embedding_floor_bounds n τ hτ hn8 hτn
  let T := ⌊τ * n⌋₊
  let Z := ⌊(n : ℝ) / 4⌋₊
  let D := ⌊δ * n⌋₊
  have hTup : (T : ℝ) ≤ τ * n := Nat.floor_le (by positivity)
  have hZup : (Z : ℝ) ≤ (n : ℝ) / 4 := Nat.floor_le (by positivity)
  have hDup : (D : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hδM : ((M : ℝ) + 1) * δ ≤ τ := by nlinarith
  have hsum : ((D + T + M + M * D : ℕ) : ℝ) ≤ 2 * τ * n + M := by
    push_cast
    have hm := mul_le_mul_of_nonneg_left hDup (Nat.cast_nonneg M)
    have hd := mul_le_mul_of_nonneg_right hδM hn
    nlinarith
  refine ⟨T, Z, D, hTpos, fun a ha => Nat.le_floor ha, ?_, ?_, ?_⟩
  · have hprod := mul_le_mul hTlow hZlow (by positivity) (Nat.cast_nonneg T)
    have hcoeff : 2 * (M : ℝ) * δ ≤ τ / 16 := by nlinarith
    have hsq := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (n : ℝ))
    dsimp [T, Z] at *
    nlinarith
  · have hspace : 4 * ((C + N : ℕ) : ℝ) * τ ≤ 1 / 4 := by nlinarith
    have hspacen := mul_le_mul_of_nonneg_right hspace hn
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * (C + N : ℕ) by positivity)
    have hstrict : ((C + Z + N + 2 * (C + N) * (D + T + M + M * D) : ℕ) : ℝ) < n := by
      push_cast at *
      nlinarith
    exact_mod_cast hstrict
  · have heps := mul_le_mul_of_nonneg_right hτε hn
    nlinarith

/-- Explicit degree and space budgets for the simultaneous embedding theorem at the relative
degree `ε / (2 ^ 10 * (C + N + 1) * (M + 1))`, once `16 * (C + N + 1) * (M + 8) ≤ ε * n`. -/
lemma sparse_embedding_budgets (C N M : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {n : ℕ}
    (hn : 16 * (C + N + 1) * (M + 8) ≤ ε * n) :
    ∃ T Z D : ℕ, 0 < T ∧
      (∀ a : ℕ, (a : ℝ) ≤ ε / (2 ^ 10 * (C + N + 1) * (M + 1)) * n → a ≤ D) ∧
      2 * M * (ε / (2 ^ 10 * (C + N + 1) * (M + 1))) * (n : ℝ) ^ 2 ≤ (T : ℝ) * Z ∧
      C + Z + N + 2 * (C + N) * (D + T + M + M * D) < n ∧
      ((D + T + M + M * D : ℕ) : ℝ) ≤ ε * n := by
  have hK : (0 : ℝ) < C + N + 1 := by positivity
  have hεn : ε * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) hε₁
  have hτn : (M : ℝ) + 8 ≤ ε / (16 * (C + N + 1)) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  apply sparse_embedding_budgets_of_constants C N M (τ := ε / (16 * (C + N + 1))) (by positivity)
    (by positivity) _ _ _ _ (by linarith) _ (by linarith)
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · push_cast
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · field_simp
    ring
  · nlinarith
  · push_cast
    nlinarith

/-- Explicit degree and space budgets for the simultaneous embedding theorem
hold eventually at fixed positive density. -/
private lemma eventually_sparse_embedding_budgets (C N M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ T Z D : ℕ, 0 < T ∧
        (∀ a : ℕ, (a : ℝ) ≤ δ * n → a ≤ D) ∧
        2 * M * δ * (n : ℝ) ^ 2 ≤ (T : ℝ) * Z ∧
        C + Z + N + 2 * (C + N) * (D + T + M + M * D) < n ∧
        ((D + T + M + M * D : ℕ) : ℝ) ≤ ε * n := by
  have hε₁ : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨min ε 1 / (2 ^ 10 * (C + N + 1) * (M + 1)), by positivity, eventually_atTop.2
    ⟨⌈16 * (C + N + 1) * (M + 8) / min ε 1⌉₊, ?_⟩⟩
  intro n hn
  obtain ⟨T, Z, D, hT, hD, hTZ, hspace, hbound⟩ := sparse_embedding_budgets C N M hε₁
    (min_le_right _ _) (n := n) (by rw [← div_le_iff₀' hε₁]; exact Nat.ceil_le.mp hn)
  exact ⟨T, Z, D, hT, hD, hTZ, hspace, hbound.trans (by gcongr; exact min_le_left _ _)⟩

/-- Every sufficiently sparse graph has a universal absorber of arbitrarily
small relative maximum degree, within the same complete graph. -/
@[expose] def HasSparseAbsorbers (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard 2 →
      (∀ v, (Pseudorandom.degree X v : ℝ) ≤ ρ * n) →
      ∃ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 ∧
        IsAbsorber k A X ∧ ∀ v, (Pseudorandom.degree A v : ℝ) ≤ ε * n

/-- The structural sparse-refiner theorem, together with finite absorbers,
implies the precise sparse universal absorber interface. -/
theorem HasSparsePairRefiners.hasSparseAbsorbers {k : ℕ}
    (href : HasSparsePairRefiners k) (hfinite : HasFiniteAbsorbers k) : HasSparseAbsorbers k := by
  obtain ⟨N, M, hNM⟩ := hfinite.absorber_of_bounded_refiner (2 ^ (2 ^ 6 * k ^ 4))
  intro ε hε
  obtain ⟨δ, hδ, hbudget⟩ := eventually_sparse_embedding_budgets (2 ^ (2 ^ 6 * k ^ 4)) N M ε hε
  obtain ⟨ρ, hρ, hρref⟩ := href.eventually hδ
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hbudget, hρref] with n hbudget hρref
  intro X hX hXdeg
  obtain ⟨T, Z, D, hT, hD, hTZ, hspace, hεbound⟩ := hbudget
  obtain ⟨R, H, href, hunif, hsize, hdeg, hinc, hcard⟩ := hρref X hX hXdeg
  have hcardbudget : 2 * M * H.card ≤ T * Z := by
    have hm := mul_le_mul_of_nonneg_left hcard (show (0 : ℝ) ≤ 2 * M by positivity)
    have ht : (2 * M * H.card : ℕ) ≤ T * Z := by
      exact_mod_cast (show (2 * (M : ℝ) * H.card) ≤ (T : ℝ) * Z by nlinarith)
    exact ht
  obtain ⟨A, hAsub, hA, hAdeg⟩ := hNM n X R H T Z D D href hunif hsize
    (fun v => hD _ (hdeg v)) (fun v => hD _ (hinc v)) hT hcardbudget hspace
  refine ⟨A, hAsub, hA, fun v => ?_⟩
  have hR : Pseudorandom.degree R v ≤ D :=
    (Pseudorandom.degree_mono (subset_union_right : R ⊆ X ∪ R) v).trans (hD _ (hdeg v))
  have ha : Pseudorandom.degree A v ≤ D + T + M + M * D := by
    have := hAdeg v
    omega
  exact (Nat.cast_le.mpr ha).trans hεbound

end ExistenceOfSteinerSystems
