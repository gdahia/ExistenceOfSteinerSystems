/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocal
public import ExistenceOfDesigns.RefinerParticipation

/-! # Support and participation bounds for general local refiners -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma IsLabeledClique.card_labels {r k : ℕ} {p : ι → Finset α} {Q : Finset ι}
    {t : Finset α} (h : IsLabeledClique r k p Q t) : Q.card = k.choose r := by
  rw [← card_image_of_injOn h.injective, h.edges, card_powersetCard, h.card]

omit [DecidableEq ι] in
lemma IsLabeledClique.support {r k : ℕ} {p : ι → Finset α} {Q : Finset ι}
    {t : Finset α} (h : IsLabeledClique r k p Q t) (hr : 0 < r) (hrk : r ≤ k) :
    Q.biUnion p = t := by
  calc
    Q.biUnion p = (Q.image p).biUnion id := by rw [image_biUnion]; rfl
    _ = t := by rw [h.edges]; exact powersetCard_biUnion (Nat.ne_of_gt hr) (h.card ▸ hrk)

lemma localRefinerPiece_injective (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (j : Fin (M + 1)) :
    Function.Injective (fun Q => localRefinerPiece r M S t Q j) := by
  intro Q P hQP
  ext i
  have hi := congrArg (fun E => Sum.inl i ∈ E) hQP
  exact Eq.to_iff (by simpa only [inl_mem_localRefinerPiece] using hi)

lemma localRefinerPiece_inter_input (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (Q X : Finset ι) (j : Fin (M + 1)) :
    localRefinerPiece r M S t Q j ∩ X.map Function.Embedding.inl =
      (Q ∩ X).map Function.Embedding.inl := by
  ext a
  cases a with
  | inl i => simp
  | inr a => simp

lemma localRefinerFamily_old_degree (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (H : Finset (Finset ι)) (i : ι) :
    Pseudorandom.degree (localRefinerFamily r M S t H) (Sum.inl i) =
      Pseudorandom.degree H i := by
  unfold Pseudorandom.degree localRefinerFamily
  rw [filter_image, card_image_of_injective _ (localRefinerPiece_injective r M S t 0)]
  congr 1
  apply filter_congr
  intro Q hQ
  exact inl_mem_localRefinerPiece r M S t Q 0 i

lemma localRefinerFamily_new_degree (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (H : Finset (Finset ι))
    (a : (Finset ι × Finset α) × Fin (M + 1)) :
    Pseudorandom.degree (localRefinerFamily r M S t H) (Sum.inr a) ≤ 1 := by
  have hsub : (localRefinerFamily r M S t H).filter (Sum.inr a ∈ ·) ⊆
      {localRefinerPiece r M S t a.1.1 0} := by
    intro U hU
    obtain ⟨hUH, haU⟩ := mem_filter.mp hU
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hUH
    have hQa := ((inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp haU).2.1
    rw [mem_singleton, hQa]
  exact (card_le_card hsub).trans_eq (card_singleton _)

lemma localRefinerRemainder_disjoint_input (r M : ℕ) (S : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (X : Finset ι) :
    Disjoint (X.map Function.Embedding.inl) (localRefinerRemainder r M S p t H J₀) := by
  apply disjoint_left.mpr
  intro a haX haY
  obtain ⟨i, hi, rfl⟩ := mem_map.mp haX
  exact (mem_filter.mp haY).2 subset_union_left

/-- Constant participation survives the cone extension. In particular, every
new label belongs to at most one refinement piece. -/
lemma localRefiner_participation {r k M B : ℕ} (S : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (X : Finset ι)
    (hSr : S.card ≤ r) (hSk : S.card ≤ k)
    (hclique : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (hSt : ∀ Q ∈ H, Disjoint S (t Q))
    (hOld : ∀ Q ∈ H, (Q ∩ X).card ≤ 1)
    (hB : ∀ i, Pseudorandom.degree H i ≤ B) :
    HasRefinementParticipation (max (max (k.choose r) B) 1)
      (localRefinerReserve r M S t H J₀) (X.map Function.Embedding.inl)
      (localRefinerRemainder r M S p t H J₀) (localRefinerFamily r M S t H) := by
  let C := max (max (k.choose r) B) 1
  have hpart (a : LocalRefinerLabel α ι M) :
      Pseudorandom.degree (localRefinerFamily r M S t H) a ≤ C := by
    cases a with
    | inl i =>
      rw [localRefinerFamily_old_degree]
      exact (hB i).trans ((le_max_right _ _).trans (le_max_left _ _))
    | inr a => exact (localRefinerFamily_new_degree r M S t H a).trans (le_max_right _ _)
  constructor
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    rw [(localRefinerPiece_clique S p t Q hSr hSk (hSt Q hQH) (hclique Q hQH) 0).card_labels]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    rw [localRefinerPiece_inter_input, card_map]
    exact hOld Q hQH
  · intro Q hQ
    have he := (disjoint_iff_inter_eq_empty.mp (localRefinerRemainder_disjoint_input
      r M S p t H J₀ X))
    rw [he]
    exact disjoint_empty_right _
  · exact fun i _ => hpart i
  · exact fun i _ => hpart i
  · intro i hi
    exact (hpart i).trans (by omega)

/-- The codegree of the refinement family is exactly its incidence on the
vertex sets obtained by adjoining the center to the lower clique roots. -/
lemma localRefinerFamily_subset_degree {r k M : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (S : Finset α) (p : ι → Finset α) (t : Finset ι → Finset α)
    (H : Finset (Finset ι)) (hSr : S.card ≤ r) (hSk : S.card ≤ k)
    (hclique : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (hSt : ∀ Q ∈ H, Disjoint S (t Q)) (s : Finset α) :
    ((localRefinerFamily r M S t H).filter
      (fun Q => s ⊆ Q.biUnion (localRefinerSupport S p M))).card =
      (H.filter (fun Q => s ⊆ S ∪ t Q)).card := by
  unfold localRefinerFamily
  rw [filter_image, card_image_of_injective _ (localRefinerPiece_injective r M S t 0)]
  congr 1
  apply filter_congr
  intro Q hQ
  rw [(localRefinerPiece_clique S p t Q hSr hSk (hSt Q hQ) (hclique Q hQ) 0).support hr hrk]

end ExistenceOfDesigns.Uniform
