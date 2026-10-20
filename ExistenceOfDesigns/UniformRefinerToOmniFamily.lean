/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerToOmniPlacement

/-! # Private label extensions for a family of placed absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A family of piece absorbers with chosen fresh sets and finite auxiliary label spaces. -/
structure PlacedAbsorberFamily (r k : ℕ) (p : ι → Finset α) (H : Finset (Finset ι)) where
  /-- The fresh vertex set assigned to each component. -/
  fresh : H → Finset α
  /-- The number of auxiliary labels assigned to each piece absorber. -/
  size : H → ℕ
  /-- The placed absorber assigned to each refinement piece. -/
  absorber : ∀ Q : H, PlacedPieceAbsorber r k p Q.val (fresh Q) (size Q)

namespace PlacedAbsorberFamily
variable {r k : ℕ} {p : ι → Finset α} {H : Finset (Finset ι)}
  (F : PlacedAbsorberFamily r k p H)

/-- Auxiliary labels tagged by the piece absorber to which they belong. -/
abbrev NewLabel := Σ Q : H, Fin (F.size Q)

/-- The vertex set represented by each label. -/
def support : (ι ⊕ F.NewLabel) → Finset α
  | Sum.inl i => p i
  | Sum.inr a => (F.absorber a.1).support (Sum.inr a.2)

/-- Embed one piece absorber's labels into the shared global label space. -/
def labelEmbedding (Q : H) : (Q.val ⊕ Fin (F.size Q)) ↪ (ι ⊕ F.NewLabel) :=
  Function.Embedding.sumMap (Function.Embedding.subtype (· ∈ Q.val))
    (Function.Embedding.sigmaMk (β := fun Q : H => Fin (F.size Q)) Q)

lemma support_labelEmbedding (Q : H) (a : Q.val ⊕ Fin (F.size Q)) :
    F.support (F.labelEmbedding Q a) = (F.absorber Q).support a := by
  cases a with
  | inl i => exact ((F.absorber Q).roots i).symm
  | inr j => rfl

/-- The reserve labels used by the construction. -/
def reserve (Q : H) : Finset (ι ⊕ F.NewLabel) :=
  (F.absorber Q).reserve.map (F.labelEmbedding Q)

lemma reserve_new (Q : H) {a : ι ⊕ F.NewLabel} (ha : a ∈ F.reserve Q) :
    ∃ j : Fin (F.size Q), a = Sum.inr ⟨Q, j⟩ := by
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  obtain ⟨j, rfl⟩ := (F.absorber Q).new_labels b hb
  exact ⟨j, rfl⟩

lemma reserve_disjoint {Q T : H} (hQT : Q ≠ T) : Disjoint (F.reserve Q) (F.reserve T) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i, hi⟩ := F.reserve_new Q ha
  obtain ⟨j, hj⟩ := F.reserve_new T hb
  have h := Sum.inr.inj (hi.symm.trans hj)
  exact hQT (congrArg Sigma.fst h)

lemma reserve_disjoint_old (Q : H) (X : Finset ι) :
    Disjoint (F.reserve Q) (X.map Function.Embedding.inl) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i, rfl⟩ := F.reserve_new Q ha
  obtain ⟨j, hj, heq⟩ := mem_map.mp hb
  cases heq

lemma reserve_partial (Q : H) {a : ι ⊕ F.NewLabel} (ha : a ∈ F.reserve Q) :
    F.support a ∈ partialClique r (pieceVertex p Q.val) (F.fresh Q) := by
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  rw [F.support_labelEmbedding]
  exact (F.absorber Q).partial_mem b hb

lemma reserve_card_le (Q : H) : (F.reserve Q).card ≤ F.size Q := by
  rw [reserve, card_map]
  have hsub : (F.absorber Q).reserve ⊆
      (univ : Finset (Fin (F.size Q))).map Function.Embedding.inr := by
    intro a ha
    obtain ⟨j, rfl⟩ := (F.absorber Q).new_labels a ha
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  simpa using card_le_card hsub

/-- The chosen decomposition of a piece absorber's reserve without its input piece. -/
noncomputable def off (Q : H) : Finset (Finset (ι ⊕ F.NewLabel)) :=
  (Classical.choose (F.absorber Q).off).map (mapEmbedding (F.labelEmbedding Q)).toEmbedding

/-- The chosen decomposition of a piece absorber's reserve together with its input piece. -/
noncomputable def on (Q : H) : Finset (Finset (ι ⊕ F.NewLabel)) :=
  (Classical.choose (F.absorber Q).on).map (mapEmbedding (F.labelEmbedding Q)).toEmbedding

lemma off_decomposition (Q : H) :
    IsLabeledCliqueDecomposition r k F.support (F.reserve Q) (F.off Q) :=
  (Classical.choose_spec (F.absorber Q).off).map_labels F.support (F.labelEmbedding Q)
    (F.support_labelEmbedding Q)

lemma on_decomposition (Q : H) :
    IsLabeledCliqueDecomposition r k F.support
      (F.reserve Q ∪ Q.val.map Function.Embedding.inl) (F.on Q) := by
  have hh := (Classical.choose_spec (F.absorber Q).on).map_labels F.support
    (F.labelEmbedding Q) (F.support_labelEmbedding Q)
  have hroot : ((univ : Finset Q.val).map Function.Embedding.inl).map
      (F.labelEmbedding Q) = Q.val.map Function.Embedding.inl := by
    ext a
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Sum.inl ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
  rw [map_union, hroot] at hh
  exact hh

end PlacedAbsorberFamily
end ExistenceOfDesigns.Uniform
