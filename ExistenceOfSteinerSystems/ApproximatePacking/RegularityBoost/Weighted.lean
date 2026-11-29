/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.ApproximatePacking.RegularityBoost.Copies
import Mathlib.Tactic.Lemma

/-!
# Matchings from bounded fractional degrees

This version accepts an indexed family, including repeated edges. Rounding
the rescaled weights loses at most one per incident index, and the private
vertex construction converts the resulting multiplicities to a simple
hypergraph.

## Main definitions

* `WeightedCopies`: copies of each index, as many as its rescaled weight rounded down.
* `weightedCopyLabel`: the edge of the index underlying a weighted copy.

## Main statements

* `exists_matching_of_fractional_edges`: fractional unit degrees, small weighted codegrees and
  polynomially many indices give a matching with local leftover bounds.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Copies of each index, with multiplicity given by its scaled weight rounded down. -/
abbrev WeightedCopies (w : I → ℝ) (Δ : ℝ) :=
  (i : I) × Fin ⌊Δ * w i⌋₊

/-- The support of the original index underlying a weighted copy. -/
def weightedCopyLabel (L : I → Finset V) (w : I → ℝ) (Δ : ℝ) :
    WeightedCopies w Δ → Finset V := fun i => L i.1

omit [DecidableEq I] [DecidableEq V] in
private lemma weightedCopy_filter_card (L : I → Finset V) (w : I → ℝ) (Δ : ℝ)
    (p : Finset V → Prop) [DecidablePred p] :
    (univ.filter (fun i : WeightedCopies w Δ => p (weightedCopyLabel L w Δ i))).card =
      ∑ i : I, if p (L i) then ⌊Δ * w i⌋₊ else 0 := by
  rw [card_eq_sum_ones, sum_filter]
  change (∑ i : WeightedCopies w Δ, if p (L i.1) then 1 else 0) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases hi : p (L i) <;> simp [hi]

omit [DecidableEq I] [DecidableEq V] in
private lemma weightedCopy_filter_upper (L : I → Finset V) (w : I → ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hw : ∀ i, 0 ≤ w i)
    (p : Finset V → Prop) [DecidablePred p] :
    ((univ.filter (fun i : WeightedCopies w Δ =>
      p (weightedCopyLabel L w Δ i))).card : ℝ) ≤
        Δ * ∑ i : I, if p (L i) then w i else 0 := by
  rw [weightedCopy_filter_card, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : p (L i)
  · simp only [hi, ↓reduceIte]
    exact Nat.floor_le (mul_nonneg hΔ (hw i))
  · simp [hi]

omit [DecidableEq I] [DecidableEq V] in
private lemma weightedCopy_filter_lower (L : I → Finset V) (w : I → ℝ) (Δ : ℝ)
    (p : Finset V → Prop) [DecidablePred p] :
    Δ * (∑ i : I, if p (L i) then w i else 0) -
      ((univ.filter (fun i => p (L i))).card : ℝ) ≤
        ((univ.filter (fun i : WeightedCopies w Δ =>
          p (weightedCopyLabel L w Δ i))).card : ℝ) := by
  rw [weightedCopy_filter_card, Nat.cast_sum, ← sum_boole, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : p (L i)
  · simp only [hi, ↓reduceIte]
    linarith [Nat.lt_floor_add_one (Δ * w i)]
  · simp [hi]

omit [DecidableEq I] in
private lemma weightedCopies_card_upper (w : I → ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hw : ∀ i, 0 ≤ w i) :
    (Fintype.card (WeightedCopies w Δ) : ℝ) ≤ Δ * ∑ i, w i := by
  rw [Fintype.card_sigma, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro i _
  simpa using Nat.floor_le (mul_nonneg hΔ (hw i))

/-- Fractional unit degrees, small weighted codegrees and a polynomial number
of indices suffice for a matching with simultaneous local leftover bounds.
All numerical conditions are explicit. -/
theorem exists_matching_of_fractional_edges
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : ℕ) (hr : 1 ≤ r) :
    ∃ Δ₀ : ℝ, ∀ Δ : ℝ, Δ₀ ≤ Δ →
    ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
      (L : I → Finset V) (w : I → ℝ) (D : ℝ),
      (∀ i, (L i).card = r) →
      (∀ i, 0 ≤ w i) →
      (∀ v, (∑ i : I, if v ∈ L i then w i else 0) ≤ 1) →
      (∀ v u, v ≠ u →
        Δ * (∑ i : I, if v ∈ L i ∧ u ∈ L i then w i else 0) ≤ Δ ^ (1 - δ)) →
      Δ * (∑ i, w i) ≤ Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      ∀ (J : Type) [Fintype J] (S : J → Finset V),
      (∀ j, ∀ v ∈ S j, (∑ i : I, if v ∈ L i then w i else 0) = 1) →
      (∀ j, ∀ v ∈ S j, ((univ.filter (fun i => v ∈ L i)).card : ℝ) ≤ D) →
      (Fintype.card J : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      (∀ j, (r + 1 : ℝ) * Δ ^ (1 + δ) ≤ (Δ - D) * (S j).card) →
      ∃ M ⊆ univ.image L, IsMatching M ∧
        ∀ j, ((S j \ M.biUnion id).card : ℝ) ≤
          (D / Δ + Δ ^ (-(δ / (50 * (r + 1) ^ 2)))) * (S j).card := by
  obtain ⟨Δ₀, hΔ₀⟩ := exists_matching_of_repeated_edges δ hδ0 hδ1 r hr
  refine ⟨max Δ₀ 1, ?_⟩
  intro Δ hΔ V I _ _ _ _ L w D huni hw hdegree hcode hcard J _ S hsaturated hD hJ hmass
  have hΔpos : 0 < Δ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hΔ)
  let L' := weightedCopyLabel L w Δ
  have huni' : ∀ i, (L' i).card = r := fun i => huni i.1
  have hdegree' : ∀ v,
      ((univ.filter (fun i : WeightedCopies w Δ => v ∈ L' i)).card : ℝ) ≤ Δ := by
    intro v
    apply (weightedCopy_filter_upper L w hΔpos.le hw (v ∈ ·)).trans
    simpa using mul_le_mul_of_nonneg_left (hdegree v) hΔpos.le
  have hcode' : ∀ v u, v ≠ u →
      ((univ.filter (fun i : WeightedCopies w Δ => v ∈ L' i ∧ u ∈ L' i)).card : ℝ) ≤
        Δ ^ (1 - δ) := by
    intro v u hvu
    exact (weightedCopy_filter_upper L w hΔpos.le hw (fun Q => v ∈ Q ∧ u ∈ Q)).trans
      (hcode v u hvu)
  have hmin' : ∀ j, ∀ v ∈ S j, (1 - D / Δ) * Δ ≤
      ((univ.filter (fun i : WeightedCopies w Δ => v ∈ L' i)).card : ℝ) := by
    intro j v hv
    have h := weightedCopy_filter_lower L w Δ (v ∈ ·)
    rw [hsaturated j v hv, mul_one] at h
    have heq : (1 - D / Δ) * Δ = Δ - D := by field_simp
    rw [heq]
    exact (sub_le_sub_left (hD j v hv) Δ).trans h
  have hmass' : ∀ j, (r + 1 : ℝ) * Δ ^ (1 + δ) ≤
      (1 - D / Δ) * Δ * (S j).card := by
    intro j
    have heq : (1 - D / Δ) * Δ = Δ - D := by field_simp
    rw [heq]
    exact hmass j
  obtain ⟨M, hMsub, hM, hleave⟩ :=
    hΔ₀ Δ ((le_max_left _ _).trans hΔ) V (WeightedCopies w Δ) L'
      huni' hdegree' hcode'
      ((weightedCopies_card_upper w hΔpos.le hw).trans hcard)
      J S (D / Δ) hmin' hJ hmass'
  refine ⟨M, ?_, hM, hleave⟩
  intro Q hQ
  obtain ⟨i, _, rfl⟩ := mem_image.mp (hMsub hQ)
  exact mem_image.mpr ⟨i.1, mem_univ _, rfl⟩

end ExistenceOfSteinerSystems
