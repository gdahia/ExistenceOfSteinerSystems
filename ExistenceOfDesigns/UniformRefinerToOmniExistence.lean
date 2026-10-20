/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerToOmniBounds

/-! # Simultaneously placing bounded finite labeled absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter
universe u v

/-- Sparse bounded pieces admit private absorber placements inside the prescribed pool. -/
theorem exists_placed_absorber_family_constants (r k C : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    ∃ B T : ℕ, 0 < B ∧ 0 < T ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type u) (ι : Type v) [DecidableEq α] [DecidableEq ι]
        (p : ι → Finset α) (H : Finset (Finset ι)) (V Y : Finset α) (D : ℕ),
        V.card = n → Y ⊆ V → n ≤ 3 * Y.card → 0 < D → (D : ℝ) ≤ γ * n →
        (∀ Q ∈ H, Q.card ≤ C ∧ Q.Nonempty ∧ IsLabeledDivisible r k p Q ∧
          ∀ i ∈ Q, (p i).card = r ∧ p i ⊆ V) →
        (∀ s, s.card = r - 1 → (H.filter (fun Q => s ⊆ pieceVertex p Q)).card ≤ D) →
        ∃ F : PlacedAbsorberFamily r k p H,
          (∀ Q, F.fresh Q ⊆ Y ∧ F.size Q ≤ B) ∧
          (∀ Q T, Q ≠ T → Disjoint
            (partialClique r (pieceVertex p Q.val) (F.fresh Q))
            (partialClique r (pieceVertex p T.val) (F.fresh T))) ∧
          ∀ s, s.card = r - 1 → subsetDegree F.partialEdges s ≤ T * D := by
  classical
  obtain ⟨B, hB⟩ := exists_bounded_piece_absorber r k C hr hrk
  obtain ⟨T, hT, ε, γ, hε, hγ, hembed⟩ :=
    exists_partialClique_pool_embedding_constants_on r (r*C) (B+1) hr (by omega)
  refine ⟨B+1, T, by omega, hT, γ, hγ, ?_⟩
  filter_upwards [hembed] with n hn
  intro α ι _ _ p H V Y D hV hYV hY hD hDsmall hpieces hdegree
  have hlocal (Q : H) : ∃ N ≤ B, ∃ m ≤ B,
      ∃ q : (Q.val ⊕ Fin m) → Finset (pieceVertex p Q.val ⊕ Fin N), ∃ A,
        IsRootedLabeledAbsorber r k (pieceSupport p Q.val) univ N m q A :=
    hB α ι p Q.val (hpieces Q.val Q.property).1
      (fun i hi => ((hpieces Q.val Q.property).2.2.2 i hi).1)
      (hpieces Q.val Q.property).2.2.1
  choose N hN m hm q A hA using hlocal
  have hrootV (Q : Finset ι) (hQ : Q ∈ H) : pieceVertex p Q ⊆ V := by
    intro v hv
    obtain ⟨i, hiQ, hvi⟩ := mem_biUnion.mp hv
    exact ((hpieces Q hQ).2.2.2 i hiQ).2 hvi
  have hrootcard (Q : Finset ι) (hQ : Q ∈ H) :
      r - 1 ≤ (pieceVertex p Q).card ∧ (pieceVertex p Q).card ≤ r*C := by
    obtain ⟨i, hi⟩ := (hpieces Q hQ).2.1
    have hsub : p i ⊆ pieceVertex p Q := subset_biUnion_of_mem p hi
    refine ⟨?_, pieceVertex_card_le p Q (hpieces Q hQ).1
      (fun i hi => ((hpieces Q hQ).2.2.2 i hi).1)⟩
    have hc := card_le_card hsub
    rw [((hpieces Q hQ).2.2.2 i hi).1] at hc
    omega
  obtain ⟨fresh, hfresh, hdisj, hdeg⟩ := hn α (Finset ι) V hV H
    (pieceVertex p) D 0 ∅ Y hYV hrootV hY hD hDsmall
    (by simpa using mul_nonneg hε.le (Nat.cast_nonneg n)) (empty_subset _) (by simp [subsetDegree]) hrootcard hdegree
  have hplaced (Q : H) : Nonempty (PlacedPieceAbsorber r k p Q.val (fresh Q.val) (m Q)) :=
    (hA Q).place p Q.val (fresh Q.val) (hfresh Q.val Q.property).2.1
      (by rw [(hfresh Q.val Q.property).2.2.1]; exact (hN Q).trans (by omega))
  let F : PlacedAbsorberFamily r k p H :=
    ⟨fun Q => fresh Q.val, m, fun Q => Classical.choice (hplaced Q)⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro Q
    exact ⟨(hfresh Q.val Q.property).1, (hm Q).trans (by omega)⟩
  · intro Q T hQT
    exact hdisj Q.property T.property (fun h => hQT (Subtype.ext h))
  · intro s hs
    have heq : F.partialEdges = H.biUnion (fun Q => partialClique r (pieceVertex p Q) (fresh Q)) := by
      ext e
      simp only [PlacedAbsorberFamily.partialEdges, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨Q, hQ⟩
        exact ⟨Q.val, Q.property, hQ⟩
      · rintro ⟨Q, hQ, he⟩
        exact ⟨⟨Q, hQ⟩, he⟩
    rw [heq]
    exact hdeg s hs

end ExistenceOfDesigns.Uniform
