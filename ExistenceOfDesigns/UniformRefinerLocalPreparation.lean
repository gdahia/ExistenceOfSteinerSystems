/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalPreparationData
public import ExistenceOfDesigns.RefinerParticipationAssembly
public import ExistenceOfDesigns.UniformRefinerLocalExtension
public import ExistenceOfDesigns.UniformRefinerLocalFlatness
public import ExistenceOfDesigns.UniformRefinerLocalPreparationMap
public import ExistenceOfDesigns.UniformRefinerOmniLocal

/-! # Preparing a normalized local refiner from a lower omni-absorber -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Embed each prepared piece into its extended local refinement piece. -/
def localPreparedPieceEmbedding (r m M : ℕ) (S : Finset α)
    (t : Finset (ι ⊕ Fin m) → Finset α) :
    Finset (ι ⊕ Fin m) ↪ Finset (ι ⊕ LocalExtensionAux α ι m M) :=
  (⟨fun Q => localRefinerPiece r M S t Q 0, localRefinerPiece_injective r M S t 0⟩ :
    Finset (ι ⊕ Fin m) ↪ Finset (LocalRefinerLabel α (ι ⊕ Fin m) M)).trans
      (mapEmbedding (localExtensionEmbedding α ι m M)).toEmbedding

lemma localPreparedFamily_eq (r m M : ℕ) (S : Finset α)
    (t : Finset (ι ⊕ Fin m) → Finset α) (H : Finset (Finset (ι ⊕ Fin m))) :
    H.map (localPreparedPieceEmbedding r m M S t) =
      (localRefinerFamily r M S t H).map (mapEmbedding (localExtensionEmbedding α ι m
        M)).toEmbedding := by
  simp only [localRefinerFamily, Finset.map_eq_image, image_image]
  rfl

/-- Every lower omni-absorber yields a normalized local component, with the
same lower-root incidence estimates and only new reserve labels. -/
theorem prepare_local_refiner {r k i m M B U μ DX DA : ℕ}
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (S Y Z : Finset α) (hS : S.card = i) (hSZ : Disjoint S Z)
    (p : ι → Finset α) (X : Finset ι)
    (q : ι ⊕ Fin m → Finset α) (A : Finset (ι ⊕ Fin m))
    (H : Finset (Finset (ι ⊕ Fin m)))
    (hroots : ∀ e, q (Sum.inl e) = p e \ S) (hSX : ∀ e ∈ X, S ⊆ p e)
    (hnew : ∀ e ∈ A, ∃ a, e = Sum.inr a)
    (homni : IsLabeledOmniAbsorber (r - i) (k - i) q A (X.map Function.Embedding.inl) H)
    (hE : ∀ e ∈ X.map Function.Embedding.inl ∪ A, (q e).card = r - i ∧ q e ⊆ Z)
    (hfresh : ∀ e ∈ A, (q e ∩ (Z \ Y)).Nonempty)
    (hold : ∀ Q ∈ H, (Q ∩ X.map Function.Embedding.inl).card ≤ 1)
    (hpart : ∀ e, Pseudorandom.degree H e ≤ B)
    (hmult : HasSupportMultiplicity q (X.map Function.Embedding.inl ∪ A) U)
    (hμ : HasSupportMultiplicity q (X.map Function.Embedding.inl) μ)
    (hDX : ∀ s, s.card = r - i - 1 → labeledSubsetDegree q (X.map Function.Embedding.inl) s ≤ DX)
    (hDA : ∀ s, s.card = r - i - 1 → labeledSubsetDegree q A s ≤ DA) :
    Nonempty (PreparedLocalRefiner α ι (LocalExtensionAux α ι m M) r k i
      (max (max (k.choose r) B) 1) ((M + 1) * k.choose r) (B * U) (B * μ)
      (B * (DX + DA)) S Y Z p X) := by
  have hr' : 0 < r - i := by omega
  have hrk' : r - i ≤ k - i := Nat.sub_le_sub_right hrk i
  obtain ⟨t, J₀, hJ, hJdisj, hJcover, ht, htZ, htflat, htinput, htlower, htupper, htold⟩ :=
    homni.local_witnesses hr' hrk' Y Z hE hfresh hold hpart hmult hμ hDX hDA
  have hSr : S.card ≤ r := by omega
  have hSk : S.card ≤ k := by omega
  have ht' : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) q Q (t Q) := by
    simpa only [hS] using ht
  have hSt : ∀ Q ∈ H, Disjoint S (t Q) := fun Q hQ => hSZ.mono_right (htZ Q hQ)
  have hSX' : ∀ e ∈ X.map (Function.Embedding.inl : ι ↪ ι ⊕ Fin m), Disjoint S (q e) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    simp only [Function.Embedding.inl_apply, hroots]
    exact disjoint_sdiff_self_right
  have hraw := localRefiner_of_lower_omni S q t hSr hSk hM hmod
    (by simpa only [hS] using homni.toIsLabeledRefiner) ht' hSt hSX' hJ hJdisj hJcover
  let f := localExtensionEmbedding α ι m M
  let fQ := localPreparedPieceEmbedding r m M S t
  let p' := localExtensionSupport S p q M
  let R := (localRefinerReserve r M S t H J₀).map f
  let Y' := (localRefinerRemainder r M S q t H J₀).map f
  let H' := H.map fQ
  let t' := preparedPieceRoot fQ t
  have hactive : ∀ a ∈ (X.map (Function.Embedding.inl : ι ↪ ι ⊕ Fin m)).map Function.Embedding.inl ∪
      localRefinerReserve r M S t H J₀, p' (f a) = localRefinerSupport S q M a :=
    localExtensionSupport_active S p q X t H J₀ A hroots hSX hJcover hnew
  have hnorm : IsLocalRefiner r k S p' R (X.map Function.Embedding.inl) Y' H' := by
    rw [show H' = (localRefinerFamily r M S t H).map (mapEmbedding f).toEmbedding from
      localPreparedFamily_eq r m M S t H]
    exact localRefiner_normalize_extension S p q X t H J₀ A hroots hSX hJcover hnew hraw
  have htmap (Q) : t' (fQ Q) = t Q := preparedPieceRoot_apply fQ t Q
  have hcount (s : Finset α) :
      (H'.filter (fun Q => s ⊆ t' Q)).card = (H.filter (fun Q => s ⊆ t Q)).card :=
    preparedPieceRoot_incidence fQ t H s
  have hextcount (s : Finset α) :
      (H'.filter (fun Q => s ⊆ S ∪ t' Q)).card =
        (H.filter (fun Q => s ⊆ S ∪ t Q)).card := by
    rw [filter_map, card_map]
    simp only [Function.comp_apply, htmap]
  refine ⟨{
    support := p'
    roots := fun _ => rfl
    reserve := R
    remainder := Y'
    family := H'
    root := t'
    local_refiner := hnorm
    participation := ?_
    new_labels := localExtensionReserve_new S t H J₀ A hJcover hnew
    reserve_uniform := ?_
    reserve_fresh := ?_
    remainder_flat := ?_
    root_subset := ?_
    root_card := ?_
    root_flat := ?_
    old_input := ?_
    root_eq := ?_
    lower_degree := fun s hs => (hcount s).le.trans (htlower s hs)
    upper_degree := fun s hs => (hcount s).le.trans (htupper s hs)
    old_degree := fun s hsY hs => (hcount s).le.trans (htold s hsY hs)
    reserve_bound := ?_ }⟩
  · have hp := (localRefiner_participation S q t H J₀ (X.map Function.Embedding.inl)
      hSr hSk ht' hSt hold hpart).map_labels f
    rw [localExtensionEmbedding_input, ← localPreparedFamily_eq] at hp
    exact hp
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    rw [hactive a (mem_union_right _ ha)]
    exact localRefinerReserve_uniform_ambient S Z q t H J₀ hSr hSk ht' hSt htZ hJ a ha
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    rw [hactive a (mem_union_right _ ha)]
    exact localRefinerReserve_fresh S Y Z q t H J₀ A hSr htZ
      (by simpa only [hS] using htflat) hJ hJcover hfresh a ha
  · exact (localRefinerRemainder_flat hi S Z q t H J₀ hS hSr hSk ht' hSt htZ hJ).map_labels_on
      p' f (fun a ha => hactive a (mem_union_right _ (hraw.remainder_subset ha)))
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [htmap]
    exact htZ Q hQH
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [htmap]
    exact (ht Q hQH).card
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [htmap]
    exact htflat Q hQH
  · intro Q hQ hcard
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [htmap] at hcard ⊢
    obtain ⟨e, he, hqe⟩ := htinput Q hQH hcard
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    refine ⟨a, ha, ?_⟩
    simp only [Function.Embedding.inl_apply, hroots] at hqe
    rw [← hqe, union_sdiff_of_subset (hSX a ha)]
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [htmap]
    change ((localRefinerPiece r M S t Q 0).map f).biUnion p' = S ∪ t Q
    have hQraw : localRefinerPiece r M S t Q 0 ∈ localRefinerFamily r M S t H := by
      simp only [localRefinerFamily, mem_image]
      exact ⟨Q, hQH, rfl⟩
    rw [biUnion_support_map_on (localRefinerSupport S q M) p' f _ (fun a ha =>
      hactive a (hraw.subset _ hQraw ha))]
    exact (localRefinerPiece_clique S q t Q hSr hSk (hSt Q hQH) (ht' Q hQH) 0).support
      (by omega) hrk
  · intro s
    rw [labeledSubsetDegree_map_on (localRefinerSupport S q M) p' f _
      (fun a ha => hactive a (mem_union_right _ ha)), hextcount]
    exact localRefinerReserve_degree_le S q t H J₀ hSr hSk ht' hSt hJ s

end ExistenceOfDesigns.Uniform
