/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalExtension
public import ExistenceOfDesigns.UniformRefinerLocalFlatness

/-! # Quantitative transport on the active labels of a local refiner -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma labeledSubsetDegree_map_on (p : ι → Finset α) (q : κ → Finset α)
    (f : ι ↪ κ) (E : Finset ι) (hf : ∀ i ∈ E, q (f i) = p i) (s : Finset α) :
    labeledSubsetDegree q (E.map f) s = labeledSubsetDegree p E s := by
  unfold labeledSubsetDegree
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro i hi
  simp only [Function.comp_apply, hf i hi]

omit [DecidableEq ι] [DecidableEq κ] in
lemma biUnion_support_map_on (p : ι → Finset α) (q : κ → Finset α)
    (f : ι ↪ κ) (E : Finset ι) (hf : ∀ i ∈ E, q (f i) = p i) :
    (E.map f).biUnion q = E.biUnion p := by
  ext v
  simp only [mem_biUnion, mem_map]
  constructor
  · rintro ⟨i, ⟨j, hj, rfl⟩, hv⟩
    exact ⟨j, hj, (hf j hj) ▸ hv⟩
  · rintro ⟨i, hi, hv⟩
    exact ⟨f i, ⟨i, hi, rfl⟩, (hf i hi).symm ▸ hv⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma refinementSubsetDegree_map_on (p : ι → Finset α) (q : κ → Finset α)
    (f : ι ↪ κ) (H : Finset (Finset ι))
    (hf : ∀ Q ∈ H, ∀ i ∈ Q, q (f i) = p i) (s : Finset α) :
    refinementSubsetDegree q (H.map (mapEmbedding f).toEmbedding) s =
      refinementSubsetDegree p H s := by
  unfold refinementSubsetDegree
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro Q hQ
  change (s ⊆ (Q.map f).biUnion q) ↔ (s ⊆ Q.biUnion p)
  rw [biUnion_support_map_on p q f Q (hf Q hQ)]

omit [DecidableEq ι] [DecidableEq κ] in
lemma IsFlat.map_labels_on {p : ι → Finset α} {E : Finset ι} {Z : Finset α} {i : ℕ}
    (h : IsFlat p E Z i) (q : κ → Finset α) (f : ι ↪ κ)
    (hf : ∀ e ∈ E, q (f e) = p e) : IsFlat q (E.map f) Z i := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := mem_map.mp he
  rw [hf a ha]
  exact h a ha

/-- Transfer lower-clique roots along the injective map to actual cone pieces. -/
noncomputable def preparedPieceRoot {β γ : Type*} [Nonempty β]
    (f : β ↪ γ) (t : β → Finset α) (Q : γ) : Finset α := t (Function.invFun f Q)

omit [DecidableEq α] in
lemma preparedPieceRoot_apply {β γ : Type*} [Nonempty β]
    (f : β ↪ γ) (t : β → Finset α) (Q : β) : preparedPieceRoot f t (f Q) = t Q := by
  rw [preparedPieceRoot, Function.leftInverse_invFun f.injective]

lemma preparedPieceRoot_incidence {β γ : Type*} [Nonempty β]
      (f : β ↪ γ) (t : β → Finset α)
    (H : Finset β) (s : Finset α) :
    ((H.map f).filter (fun Q => s ⊆ preparedPieceRoot f t Q)).card =
      (H.filter (fun Q => s ⊆ t Q)).card := by
  rw [filter_map, card_map]
  simp only [Function.comp_apply, preparedPieceRoot_apply]

end ExistenceOfDesigns.Uniform
