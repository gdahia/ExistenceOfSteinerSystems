/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerClique

/-! # Labels for extending lower-uniformity cliques across a center -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Original labels together with auxiliary edges tagged by their piece and copy index. -/
abbrev LocalRefinerLabel (α ι : Type*) (M : ℕ) :=
  ι ⊕ ((Finset ι × Finset α) × Fin (M + 1))

/-- Extend old supports by the center and use the prescribed edges for auxiliary labels. -/
def localRefinerSupport (S : Finset α) (p : ι → Finset α) (M : ℕ) :
    LocalRefinerLabel α ι M → Finset α
  | Sum.inl i => S ∪ p i
  | Sum.inr a => a.1.2

/-- The edges in the center-root clique that do not contain the center. -/
def localRefinerMissing (r : ℕ) (S t : Finset α) : Finset (Finset α) :=
  ((S ∪ t).powersetCard r).filter (fun e => ¬ S ⊆ e)

/-- Tag an auxiliary edge by its refinement piece and copy index. -/
def localRefinerExtraEmbedding (M : ℕ) (Q : Finset ι) (j : Fin (M + 1)) :
    Finset α ↪ LocalRefinerLabel α ι M where
  toFun e := Sum.inr ((Q, e), j)
  inj' := by intro e f h; simpa using h

/-- The original labels of a piece together with copies of its missing edges. -/
def localRefinerPiece (r M : ℕ) (S : Finset α) (t : Finset ι → Finset α)
    (Q : Finset ι) (j : Fin (M + 1)) : Finset (LocalRefinerLabel α ι M) :=
  Q.map Function.Embedding.inl ∪
    (localRefinerMissing r S (t Q)).map (localRefinerExtraEmbedding M Q j)

@[simp] lemma inl_mem_localRefinerPiece (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (Q : Finset ι) (j : Fin (M + 1)) (i : ι) :
    Sum.inl i ∈ localRefinerPiece r M S t Q j ↔ i ∈ Q := by
  simp [localRefinerPiece, localRefinerExtraEmbedding]

@[simp] lemma inr_mem_localRefinerPiece (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (Q P : Finset ι) (j l : Fin (M + 1)) (e : Finset α) :
    Sum.inr ((P, e), l) ∈ localRefinerPiece r M S t Q j ↔
      e ∈ localRefinerMissing r S (t Q) ∧ P = Q ∧ l = j := by
  simp [localRefinerPiece, localRefinerExtraEmbedding, eq_comm, and_assoc, and_left_comm]

lemma localRefinerPiece_disjoint {r M : ℕ} (S : Finset α)
    (t : Finset ι → Finset α) {Q P : Finset ι} (hQP : Disjoint Q P)
    (hne : Q ≠ P) (j l : Fin (M + 1)) :
    Disjoint (localRefinerPiece r M S t Q j) (localRefinerPiece r M S t P l) := by
  apply disjoint_left.mpr
  intro a haQ haP
  cases a with
  | inl i =>
    exact disjoint_left.mp hQP
      ((inl_mem_localRefinerPiece _ _ _ _ _ _ _).mp haQ)
      ((inl_mem_localRefinerPiece _ _ _ _ _ _ _).mp haP)
  | inr a =>
    obtain ⟨_, hQ, _⟩ := (inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp haQ
    obtain ⟨_, hP, _⟩ := (inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp haP
    exact hne (hQ.symm.trans hP)

lemma localRefinerPiece_clique {r k M : ℕ} (S : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α) (Q : Finset ι)
    (hSr : S.card ≤ r) (hSk : S.card ≤ k) (hSt : Disjoint S (t Q))
    (hQ : IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (j : Fin (M + 1)) :
    IsLabeledClique r k (localRefinerSupport S p M)
      (localRefinerPiece r M S t Q j) (S ∪ t Q) := by
  constructor
  · rw [card_union_of_disjoint hSt, hQ.card]
    omega
  · intro a ha b hb hab
    cases a with
    | inl a =>
      have haQ := (inl_mem_localRefinerPiece _ _ _ _ _ _ _).mp ha
      cases b with
      | inl b =>
        have hbQ := (inl_mem_localRefinerPiece _ _ _ _ _ _ _).mp hb
        exact congrArg Sum.inl (cone_injective S hSt hQ haQ hbQ hab)
      | inr b =>
        obtain ⟨hbe, _, _⟩ := (inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp hb
        change S ∪ p a = b.1.2 at hab
        exact False.elim ((mem_filter.mp hbe).2 (hab ▸ subset_union_left))
    | inr a =>
      obtain ⟨hae, haQ, haj⟩ := (inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp ha
      cases b with
      | inl b =>
        change a.1.2 = S ∪ p b at hab
        exact False.elim ((mem_filter.mp hae).2 (hab.symm ▸ subset_union_left))
      | inr b =>
        obtain ⟨_, hbQ, hbj⟩ := (inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp hb
        exact congrArg Sum.inr (Prod.ext (Prod.ext (haQ.trans hbQ.symm) hab)
          (haj.trans hbj.symm))
  · rw [localRefinerPiece, image_union, map_eq_image, map_eq_image, image_image, image_image]
    change Q.image (fun i => S ∪ p i) ∪
      (localRefinerMissing r S (t Q)).image id = _
    rw [image_id, cone_edges S hSr hSt hQ]
    unfold localRefinerMissing
    ext e
    simp only [mem_union, mem_filter]
    tauto

end ExistenceOfDesigns.Uniform
