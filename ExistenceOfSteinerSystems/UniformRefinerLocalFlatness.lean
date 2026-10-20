/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerLocalDegree
public import ExistenceOfSteinerSystems.UniformRefinerFlatness

/-! # Ambient supports and fresh vertices in a local refinement reserve -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma localRefinerMissing_fresh {r : ℕ} {S t Y Z e : Finset α}
    (hSr : S.card ≤ r) (htZ : t ⊆ Z) (hflat : (t ∩ Y).card ≤ r - S.card)
    (he : e ∈ localRefinerMissing r S t) : (e ∩ (Z \ Y)).Nonempty := by
  obtain ⟨her, hmissing⟩ := mem_filter.mp he
  obtain ⟨hest, hecard⟩ := mem_powersetCard.mp her
  by_contra hnone
  have hsub : e ⊆ S ∪ (t ∩ Y) := by
    intro v hv
    rcases mem_union.mp (hest hv) with hvS | hvt
    · exact mem_union_left _ hvS
    · apply mem_union_right
      refine mem_inter.mpr ⟨hvt, ?_⟩
      by_contra hvY
      exact hnone ⟨v, mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨htZ hvt, hvY⟩⟩⟩
  have hcard : (S ∪ (t ∩ Y)).card ≤ e.card := by
    have hle := card_union_le S (t ∩ Y)
    rw [hecard]
    omega
  have heq := eq_of_subset_of_card_le hsub hcard
  exact hmissing (heq.symm ▸ subset_union_left)

lemma localRefinerReserve_uniform_ambient {r k M : ℕ} (S Z : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (hSr : S.card ≤ r) (hSk : S.card ≤ k)
    (hclique : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (hSt : ∀ Q ∈ H, Disjoint S (t Q)) (htZ : ∀ Q ∈ H, t Q ⊆ Z)
    (hJ : J₀ ⊆ H) :
    ∀ a ∈ localRefinerReserve r M S t H J₀,
      (localRefinerSupport S p M a).card = r ∧ localRefinerSupport S p M a ⊆ S ∪ Z := by
  intro a ha
  obtain ⟨Q, hQ, haQ⟩ := mem_biUnion.mp
    (localRefinerReserve_subset_all_pieces r M S t H J₀ hJ ha)
  obtain ⟨j, _, haj⟩ := mem_biUnion.mp haQ
  have hC := localRefinerPiece_clique S p t Q hSr hSk (hSt Q hQ) (hclique Q hQ) j
  exact ⟨hC.uniform a haj, (hC.support_subset a haj).trans (union_subset_union_right (htZ Q hQ))⟩

lemma localRefinerReserve_fresh {r M : ℕ} (S Y Z : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (A : Finset ι)
    (hSr : S.card ≤ r) (htZ : ∀ Q ∈ H, t Q ⊆ Z)
    (hflat : ∀ Q ∈ H, (t Q ∩ Y).card ≤ r - S.card)
    (hJ : J₀ ⊆ H) (hcover : J₀.biUnion id = A)
    (hAfresh : ∀ a ∈ A, (p a ∩ (Z \ Y)).Nonempty) :
    ∀ a ∈ localRefinerReserve r M S t H J₀,
      (localRefinerSupport S p M a ∩ (Z \ Y)).Nonempty := by
  intro a ha
  cases a with
  | inl a =>
    have haA : a ∈ A := hcover ▸ (inl_mem_localRefinerReserve r M S t H J₀ a).mp ha
    obtain ⟨v, hv⟩ := hAfresh a haA
    refine ⟨v, mem_inter.mpr ⟨?_, (mem_inter.mp hv).2⟩⟩
    exact mem_union_right _ (mem_inter.mp hv).1
  | inr a =>
    obtain ⟨Q, hQ, haQ⟩ := mem_biUnion.mp
      (localRefinerReserve_subset_all_pieces r M S t H J₀ hJ ha)
    obtain ⟨j, _, haj⟩ := mem_biUnion.mp haQ
    obtain ⟨he, hQa, _⟩ := (inr_mem_localRefinerPiece r M S t Q a.1.1 j a.2 a.1.2).mp haj
    exact localRefinerMissing_fresh hSr (htZ Q hQ) (hflat Q hQ) he

lemma localRefinerRemainder_flat {r k M i : ℕ} (hi : 0 < i)
    (S Z : Finset α) (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (hS : S.card = i) (hSZ : Disjoint S Z)
    (hSr : S.card ≤ r) (hSk : S.card ≤ k)
    (hclique : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (hSt : ∀ Q ∈ H, Disjoint S (t Q)) (htZ : ∀ Q ∈ H, t Q ⊆ Z)
    (hJ : J₀ ⊆ H) :
    IsFlat (localRefinerSupport S p M) (localRefinerRemainder r M S p t H J₀) Z (i - 1) := by
  intro a ha
  obtain ⟨haR, hmissing⟩ := mem_filter.mp ha
  exact flatness_decreases_of_missing_center hi hS
    (localRefinerReserve_uniform_ambient S Z p t H J₀ hSr hSk hclique hSt htZ hJ a haR).2
    hSZ hmissing

end SteinerSystems.Uniform
