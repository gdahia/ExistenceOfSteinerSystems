/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDivisibility

/-!
# Assembling a decomposition using an absorber

An absorber for `X` decomposes together with any divisible subgraph of `X`.
Once a packing outside the absorber leaves only edges of `X`, divisibility
allows the absorber to complete the packing. This module proves that assembly
step; it does not assert the existence of absorbers.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α : Type*} [DecidableEq α]

/-- `A` absorbs every divisible subset of the edge set `X`. -/
def IsAbsorber (r k : ℕ) (A X : Finset (Finset α)) : Prop :=
  Disjoint A X ∧ ∀ L ⊆ X, IsDivisible r k L →
    ∃ B, IsDecomposition r k (A ∪ L) B

/-- An absorber itself has a decomposition, by taking the empty leftover. -/
lemma IsAbsorber.exists_decomposition {r k : ℕ} {A X : Finset (Finset α)}
    (h : IsAbsorber r k A X) : ∃ B, IsDecomposition r k A B := by
  simpa using h.2 ∅ (empty_subset X) (by
    intro s _
    simp [subsetDegree])

/-- Complete a packing whose leftover lies in the absorber's prescribed edge set. -/
theorem IsAbsorber.decompose_of_packing {r k : ℕ} {E A X P B : Finset (Finset α)}
    (hA : IsAbsorber r k A X) (hr : 0 < r) (hk : r ≤ k) (hE : IsDivisible r k E)
    (hAE : A ⊆ E) (hP : IsDecomposition r k P B) (hPE : P ⊆ E \ A)
    (hleft : (E \ A) \ P ⊆ X) : ∃ C, IsDecomposition r k E C := by
  obtain ⟨BA, hBA⟩ := hA.exists_decomposition
  have hdiv : IsDivisible r k ((E \ A) \ P) :=
    (hE.sdiff (hBA.isDivisible hr hk) hAE).sdiff (hP.isDivisible hr hk) hPE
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
    {r k : ℕ} {E A R P Q B C : Finset (Finset α)}
    (hA : IsAbsorber r k A R) (hr : 0 < r) (hk : r ≤ k) (hE : IsDivisible r k E)
    (hAE : A ⊆ E) (hRE : R ⊆ E \ A)
    (hP : IsDecomposition r k P B) (hPE : P ⊆ E \ (A ∪ R))
    (hQ : IsDecomposition r k Q C)
    (hcover : (E \ (A ∪ R)) \ P ⊆ Q)
    (hQE : Q ⊆ ((E \ (A ∪ R)) \ P) ∪ R) :
    ∃ D, IsDecomposition r k E D := by
  have hPQ : Disjoint P Q := by
    apply disjoint_left.mpr
    intro e heP heQ
    rcases mem_union.mp (hQE heQ) with heL | heR
    · exact (mem_sdiff.mp heL).2 heP
    · exact (mem_sdiff.mp (hPE heP)).2 (mem_union_right _ heR)
  apply hA.decompose_of_packing hr hk hE hAE (hP.union hQ hPQ)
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

end ExistenceOfDesigns.Uniform
