/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Absorbers

An absorber for `X` decomposes together with any divisible subgraph of `X`.
Once a packing outside the absorber leaves only edges of `X`, divisibility
allows the absorber to complete the packing. This module proves that assembly
step; it does not assert the existence of absorbers.

## Main definitions

* `IsAbsorber`: `A` absorbs every divisible subset of the edge set `X`.

## Main statements

* `IsAbsorber.decompose_of_packing`: an absorber completes a packing whose leftover lies in `X`.
* `IsAbsorber.decompose_of_reserve_completion`: an absorber completes a packing outside it and a
  reserve, together with a reserve completion of its leftover.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- `A` absorbs every divisible subset of the edge set `X`. -/
@[expose] def IsAbsorber (k : ℕ) (A X : Finset (Finset α)) : Prop :=
  Disjoint A X ∧ ∀ L ⊆ X, IsPairDivisible k L →
    ∃ B, IsPairDecomposition k (A ∪ L) B

/-- An absorber itself has a decomposition, by taking the empty leftover. -/
private lemma IsAbsorber.exists_decomposition {k : ℕ} {A X : Finset (Finset α)}
    (h : IsAbsorber k A X) : ∃ B, IsPairDecomposition k A B := by
  simpa using h.2 ∅ (empty_subset X) (by
    constructor
    · simp
    · simp [Pseudorandom.degree])

/-- Complete a packing whose leftover lies in the absorber's prescribed edge set. -/
theorem IsAbsorber.decompose_of_packing {k : ℕ} {E A X P B : Finset (Finset α)}
    (hA : IsAbsorber k A X) (hk : 2 ≤ k) (hE : IsPairDivisible k E)
    (hAE : A ⊆ E) (hP : IsPairDecomposition k P B) (hPE : P ⊆ E \ A)
    (hleft : (E \ A) \ P ⊆ X) : ∃ C, IsPairDecomposition k E C := by
  obtain ⟨BA, hBA⟩ := hA.exists_decomposition
  have hdiv : IsPairDivisible k ((E \ A) \ P) :=
    (hE.sdiff (hBA.isPairDivisible hk) hAE).sdiff (hP.isPairDivisible hk) hPE
  obtain ⟨C, hC⟩ := hA.2 _ hleft hdiv
  have hdisj : Disjoint P (A ∪ ((E \ A) \ P)) := by
    apply disjoint_left.mpr
    intro e he he'
    have heEA := mem_sdiff.mp (hPE he)
    rcases mem_union.mp he' with heA | heL
    · exact heEA.2 heA
    · exact (mem_sdiff.mp heL).2 he
  have hcover : P ∪ (A ∪ ((E \ A) \ P)) = E := by
    ext e
    simp only [mem_union, mem_sdiff]
    have hp : e ∈ P → e ∈ E ∧ e ∉ A := fun he => mem_sdiff.mp (hPE he)
    have ha : e ∈ A → e ∈ E := fun he => hAE he
    tauto
  exact ⟨B ∪ C, hcover ▸ hP.union hC hdisj⟩

/-- Combine a packing outside the absorber and reserve with a reserve completion
of its leftover. The unused reserve edges are then absorbed. -/
theorem IsAbsorber.decompose_of_reserve_completion
    {k : ℕ} {E A R P Q B C : Finset (Finset α)}
    (hA : IsAbsorber k A R) (hk : 2 ≤ k) (hE : IsPairDivisible k E)
    (hAE : A ⊆ E) (hRE : R ⊆ E \ A)
    (hP : IsPairDecomposition k P B) (hPE : P ⊆ E \ (A ∪ R))
    (hQ : IsPairDecomposition k Q C)
    (hcover : (E \ (A ∪ R)) \ P ⊆ Q)
    (hQE : Q ⊆ ((E \ (A ∪ R)) \ P) ∪ R) :
    ∃ D, IsPairDecomposition k E D := by
  have hPQ : Disjoint P Q := by
    apply disjoint_left.mpr
    intro e heP heQ
    rcases mem_union.mp (hQE heQ) with heL | heR
    · exact (mem_sdiff.mp heL).2 heP
    · exact (mem_sdiff.mp (hPE heP)).2 (mem_union_right _ heR)
  apply hA.decompose_of_packing hk hE hAE (hP.union hQ hPQ)
  · intro e he
    rcases mem_union.mp he with heP | heQ
    · obtain ⟨heE, heAR⟩ := mem_sdiff.mp (hPE heP)
      exact mem_sdiff.mpr ⟨heE, fun heA => heAR (mem_union_left _ heA)⟩
    · rcases mem_union.mp (hQE heQ) with heL | heR
      · obtain ⟨heEA, _⟩ := mem_sdiff.mp heL
        obtain ⟨heE, heAR⟩ := mem_sdiff.mp heEA
        exact mem_sdiff.mpr ⟨heE, fun heA => heAR (mem_union_left _ heA)⟩
      · exact hRE heR
  · intro e he
    obtain ⟨heEA, hePQ⟩ := mem_sdiff.mp he
    obtain ⟨heE, heA⟩ := mem_sdiff.mp heEA
    by_contra heR
    have heL : e ∈ (E \ (A ∪ R)) \ P := by
      simp only [mem_sdiff, mem_union, not_or] at *
      tauto
    exact hePQ (mem_union_right _ (hcover heL))

end ExistenceOfSteinerSystems
