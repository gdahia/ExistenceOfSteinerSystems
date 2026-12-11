/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Reserve
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Local star refiners

Only divisibility of the center degree is required of an input subset.
Refinement removes all star edges and confines the leftover to internal pairs.

## Main definitions

* `IsLabeledStarRefiner`: a labeled pair refiner whose remainder avoids the star center.
* `localStarFamily`: the local star pieces using copy index zero.
* `localStarRemainder`: the reserve labels whose supports avoid the star center.

## Main statements

* `localStarRefiner_of_template`: a perfect matching template gives a local star refiner.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α ι β : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β]

/-- A labeled pair refiner with a remainder avoiding the star center. -/
structure IsLabeledStarRefiner (k : ℕ) (p : ι → Finset α)
    (R X Y : Finset ι) (H : Finset (Finset ι)) : Prop where
  disjoint : Disjoint R X
  remainder_subset : Y ⊆ R
  reserve_divisible : IsLabeledPairDivisible k p R
  divisible : ∀ ⦃Q⦄, Q ∈ H → IsLabeledPairDivisible k p Q
  subset : ∀ ⦃Q⦄, Q ∈ H → Q ⊆ X ∪ R
  refine : ∀ ⦃L⦄, L ⊆ X → (k - 1) ∣ L.card →
    ∃ J ⊆ H, (J : Set (Finset ι)).PairwiseDisjoint id ∧
      J.biUnion id ⊆ L ∪ R ∧ (L ∪ R) \ J.biUnion id ⊆ Y

/-- The local star pieces using copy index zero. -/
@[expose] def localStarFamily (M : ℕ) (H : Finset (Finset β)) :
    Finset (Finset (LocalStarLabel β M)) :=
  H.image (fun T => localStarPiece M T 0)

/-- The reserve labels whose supports avoid the star center. -/
@[expose] def localStarRemainder (M : ℕ) (H J₀ : Finset (Finset β)) :
    Finset (LocalStarLabel β M) :=
  (localStarReserve M H J₀).filter (fun e => none ∉ localStarSupport M e)

private lemma localStarFamily_union (M : ℕ) (J : Finset (Finset β)) :
    (localStarFamily M J).biUnion id = J.biUnion (fun T => localStarPiece M T 0) := by
  rw [localStarFamily, image_biUnion]
  rfl

private lemma localStarFamily_disjoint (M : ℕ) {J : Finset (Finset β)} (hJ : IsMatching J) :
    (↑(localStarFamily M J) : Set (Finset (LocalStarLabel β M))).PairwiseDisjoint id := by
  intro Q hQ P hP hQP
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hP
  exact localStarPiece_disjoint
    (hJ T hT U hU (fun h => hQP (congrArg (fun T => localStarPiece M T 0) h))) (M := M) 0 0

omit [DecidableEq β] in
private lemma exists_input_leaf_set {M : ℕ} {X : Finset β} {L : Finset (LocalStarLabel β M)}
    (hL : L ⊆ X.map Function.Embedding.inl) :
    ∃ U ⊆ X, U.map Function.Embedding.inl = L := by
  classical
  refine ⟨X.filter (fun v => Sum.inl v ∈ L), filter_subset _ _, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨v, hv, rfl⟩ := mem_map.mp he
    exact (mem_filter.mp hv).2
  · intro he
    obtain ⟨v, hv, rfl⟩ := mem_map.mp (hL he)
    exact mem_map.mpr ⟨v, mem_filter.mpr ⟨hv, he⟩, rfl⟩

private lemma localStarFamily_refines {k M : ℕ} (hM : 0 < M)
    {H J₀ : Finset (Finset β)} {X R : Finset β}
    (hJ₀cover : J₀.biUnion id = R)
    (hmatch : ∀ U ⊆ X, (k - 1) ∣ U.card → ∃ J ⊆ H, IsMatching J ∧ J.biUnion id = U ∪ R)
    {L : Finset (LocalStarLabel β M)} (hL : L ⊆ X.map Function.Embedding.inl)
    (hdiv : (k - 1) ∣ L.card) :
    ∃ J ⊆ localStarFamily M H,
      (J : Set (Finset (LocalStarLabel β M))).PairwiseDisjoint id ∧
      J.biUnion id ⊆ L ∪ localStarReserve M H J₀ ∧
      (L ∪ localStarReserve M H J₀) \ J.biUnion id ⊆ localStarRemainder M H J₀ := by
  obtain ⟨U, hUX, hUL⟩ := exists_input_leaf_set hL
  have hUdiv : (k - 1) ∣ U.card := by
    have hc : U.card = L.card := by rw [← hUL, card_map]
    rwa [hc]
  obtain ⟨J, hJH, hJ, hJU⟩ := hmatch U hUX hUdiv
  refine ⟨localStarFamily M J, image_subset_image hJH, localStarFamily_disjoint M hJ, ?_, ?_⟩
  · rw [localStarFamily_union]
    intro e he
    obtain ⟨T, hTJ, heT⟩ := mem_biUnion.mp he
    have hTsub : T ⊆ U ∪ J₀.biUnion id := by
      rw [hJ₀cover, ← hJU]
      exact subset_biUnion_of_mem id hTJ
    have hsub := localStarPiece_subset_reserve hM (hJH hTJ) hTsub
    rw [hUL] at hsub
    exact hsub heT
  · intro e he
    obtain ⟨heLR, heJ⟩ := mem_sdiff.mp he
    have hinternal : none ∉ localStarSupport M e := by
      intro hecenter
      obtain ⟨v, rfl⟩ := (center_mem_localStarSupport e).mp hecenter
      apply heJ
      rw [localStarFamily_union, inl_mem_localStarPiece_union, hJU]
      rcases mem_union.mp heLR with heL | heR
      · rw [← hUL] at heL
        exact mem_union_left _ (by simpa using heL)
      · exact mem_union_right _ (hJ₀cover ▸ (inl_mem_localStarReserve M H J₀ v).mp heR)
    apply mem_filter.mpr
    refine ⟨?_, hinternal⟩
    rcases mem_union.mp heLR with heL | heR
    · obtain ⟨v, _, rfl⟩ := mem_map.mp (hL heL)
      exact False.elim (hinternal (by simp))
    · exact heR

/-- A perfect matching template produces a local star refiner. -/
theorem localStarRefiner_of_template {k M : ℕ} (hk : 2 ≤ k) (hM : 0 < M)
    (hMcard : k.choose 2 ∣ M) (hMdegree : k - 1 ∣ M)
    {H J₀ : Finset (Finset β)} {X R : Finset β}
    (hXR : Disjoint X R) (hH : IsUniform H (k - 1))
    (hHsub : ∀ T ∈ H, T ⊆ X ∪ R)
    (hJ₀H : J₀ ⊆ H) (hJ₀ : IsMatching J₀) (hJ₀cover : J₀.biUnion id = R)
    (hmatch : ∀ U ⊆ X, (k - 1) ∣ U.card → ∃ J ⊆ H, IsMatching J ∧ J.biUnion id = U ∪ R) :
    IsLabeledStarRefiner k (localStarSupport M)
      (localStarReserve M H J₀) (X.map Function.Embedding.inl)
      (localStarRemainder M H J₀) (localStarFamily M H) := by
  constructor
  · exact localStarReserve_disjoint_input H (hJ₀cover ▸ hXR.symm)
  · exact filter_subset _ _
  · exact localStarReserve_divisible hk hMcard hMdegree H hJ₀ (fun T hT => hH T (hJ₀H hT))
  · intro Q hQ
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
    exact localStarPiece_divisible hk (hH T hT) 0
  · intro Q hQ
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
    apply localStarPiece_subset_reserve hM hT
    rw [hJ₀cover]
    exact hHsub T hT
  · exact fun _ hL hdiv => localStarFamily_refines hM hJ₀cover hmatch hL hdiv

lemma localStarRemainder_no_center {M : ℕ} {H J₀ : Finset (Finset β)} :
    ∀ ⦃e⦄, e ∈ localStarRemainder M H J₀ → none ∉ localStarSupport M e :=
  fun _ he => (mem_filter.mp he).2

lemma localStarFamily_leaf_participation (M : ℕ) (H : Finset (Finset β)) (v : β) :
    ((localStarFamily M H).filter
      (fun Q => some v ∈ Q.biUnion (localStarSupport M))).card = degree H v := by
  rw [localStarFamily, filter_image,
    card_image_of_injective _ (localStarPiece_injective (M := M) 0)]
  simp only [leaf_mem_localStarPiece_vertices]
  rfl

lemma localStarFamily_center_participation_le (M : ℕ) (H : Finset (Finset β)) :
    ((localStarFamily M H).filter
      (fun Q => none ∈ Q.biUnion (localStarSupport M))).card ≤ H.card := by
  apply (card_filter_le _ _).trans
  exact card_image_le

lemma localStarFamily_piece_bounds {k M : ℕ} (hk : 2 ≤ k)
    {H : Finset (Finset β)} (hH : IsUniform H (k - 1))
    {X : Finset β} (hX : ∀ T ∈ H, (T ∩ X).card ≤ 1)
    {Q : Finset (LocalStarLabel β M)} (hQ : Q ∈ localStarFamily M H) :
    Q.card = k.choose 2 ∧ (Q.biUnion (localStarSupport M)).card = k ∧
      (Q ∩ X.map Function.Embedding.inl).card ≤ 1 := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
  have hTne : T.Nonempty := card_pos.mp (by rw [hH T hT]; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [card_localStarPiece, hH T hT, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · rw [localStarPiece_vertices (M := M) 0 hTne]
    have hnot : none ∉ T.map ⟨some, Option.some_injective β⟩ := by
      intro h
      obtain ⟨v, _, hv⟩ := mem_map.mp h
      cases hv
    rw [card_insert_of_notMem hnot, card_map, hH T hT]
    omega
  · rw [localStarPiece_inter_input, card_map]
    exact hX T hT

lemma localStarReserve_support_card {M : ℕ} {H J₀ : Finset (Finset β)}
    {e : LocalStarLabel β M} (he : e ∈ localStarReserve M H J₀) :
    (localStarSupport M e).card = 2 := by
  rcases mem_union.mp he with hebase | heextra
  · cases e with
    | inl v => exact False.elim (not_inl_mem_localStarBase M _ v hebase)
    | inr e =>
      obtain ⟨T, _, heT⟩ := mem_biUnion.mp ((inr_mem_localStarBase _ e.1 e.2).mp hebase).1
      simpa [localStarSupport] using (mem_powersetCard.mp heT).2
  · obtain ⟨T, _, heT⟩ := mem_biUnion.mp heextra
    exact localStarPiece_support_card heT

end ExistenceOfSteinerSystems
