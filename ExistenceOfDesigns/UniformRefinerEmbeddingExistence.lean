/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerReplacementRoots
public import ExistenceOfDesigns.UniformColoredPartialCliqueExistence
public import ExistenceOfDesigns.UniformRefinerColoring
public import ExistenceOfDesigns.UniformRefinerSimpleReduction

/-! # Sparse reserve embeddings from colored partial-clique placement -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

lemma HasColoredPartialCliquePlacements.toRefinerEmbeddings {r C N : ℕ}
    (hr : 2 ≤ r)
    (h : HasColoredPartialCliquePlacements r N (C * r) C (C * C + 1)) :
    HasSparseRefinerEmbeddings r C N := by
  classical
  obtain ⟨K, hK, γ, hγ, hplace⟩ := h
  refine ⟨K, hK, γ, hγ, ?_⟩
  filter_upwards [hplace] with n hn
  intro ι _ _ p R X H D hD hDγ hRX hunif hsub hcard hpart hoccur hdegree hfamily
  let J := H.erase ∅
  let group := fun i => J.filter (i ∈ ·)
  let roots := fun Q : Finset ι => Q.biUnion p
  obtain ⟨color, hcolor⟩ := exists_refiner_label_coloring C R H hcard hpart
  have hforbid : X.image p ⊆ univ.powersetCard r := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, hunif i (mem_union_left _ hi)⟩
  have hforbidDegree : ∀ s, s.card = r - 1 → subsetDegree (X.image p) s ≤ D := by
    intro s hs
    exact (subsetDegree_image_le_labeled p X s).trans
      ((labeledSubsetDegree_mono p subset_union_left s).trans (hdegree s hs))
  have hgroups : ∀ i ∈ R, (group i).Nonempty ∧ (group i).card ≤ C ∧ group i ⊆ J := by
    intro i hi
    obtain ⟨Q, hQ, hiQ⟩ := hoccur i hi
    have hQne : Q ≠ ∅ := ne_empty_of_mem hiQ
    refine ⟨⟨Q, mem_filter.mpr ⟨mem_erase.mpr ⟨hQne, hQ⟩, hiQ⟩⟩, ?_, filter_subset _ _⟩
    exact (card_le_card (filter_subset_filter (i ∈ ·) (erase_subset _ _))).trans (hpart i)
  have hprivate : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → color i = color j → Disjoint (group i) (group j) := by
    intro i hi j hj hij hc
    exact (same_color_piece_groups_disjoint R H color hcolor hi hj hij hc).mono
      (filter_subset_filter _ (erase_subset _ _)) (filter_subset_filter _ (erase_subset _ _))
  have hrootIn : ∀ i ∈ R, ∀ Q ∈ group i, p i ⊆ roots Q := by
    intro i _ Q hQ
    exact subset_biUnion_of_mem p (mem_filter.mp hQ).2
  have hroots : ∀ Q ∈ J, r - 1 ≤ (roots Q).card ∧ (roots Q).card ≤ C * r := by
    intro Q hQ
    have hQH := mem_of_mem_erase hQ
    have hQu : ∀ i ∈ Q, (p i).card = r := fun i hi => hunif i (hsub Q hQH hi)
    exact ⟨(Nat.sub_le _ _).trans (original_piece_root_card_ge p Q hQu
      (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hQ))),
      original_piece_root_card_le p Q hQu (hcard Q hQH)⟩
  have hrootdegree : ∀ s, s.card = r - 1 → (J.filter (fun Q => s ⊆ roots Q)).card ≤ D := by
    intro s hs
    exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hfamily s hs)
  obtain ⟨fresh, W, hfresh, havoid, hdisjoint, hload, hWold, hWfresh, hWdegree⟩ :=
    hn ι (Finset ι) R J group p roots color (X.image p) D hD hDγ
      hforbid hforbidDegree hgroups hprivate hrootIn hroots hrootdegree
  refine ⟨fresh, replacementPieceRoot p fresh R, hfresh, havoid, hdisjoint, hload, ?_, ?_, ?_, ?_⟩
  · intro Q hQ i hi
    exact (subset_biUnion_of_mem p hi).trans subset_union_left
  · intro Q hQ i hi hiR
    exact (subset_biUnion_of_mem fresh (mem_inter.mpr ⟨hi, hiR⟩)).trans subset_union_right
  · intro Q hQ
    exact replacementPieceRoot_card_le p fresh R Q
      (fun i hi => (hunif i (hsub Q hQ hi)).le)
      (fun i hi => (hfresh i (mem_inter.mp hi).2).1.le) (hcard Q hQ)
  · apply replacement_root_degree_le hr p fresh R H W
    · intro Q hQ i hi
      exact (subset_biUnion_of_mem p hi).trans (hWold Q hQ)
    · intro Q hQ i hi hiR
      exact hWfresh i hiR Q (mem_filter.mpr ⟨hQ, hi⟩)
    · exact hWdegree

/-- Every bounded-participation sparse labeled refiner admits private reserve
placements whose enlarged piece supports retain bounded codegrees. -/
theorem has_sparse_refiner_embeddings (r C N : ℕ)
    (hr : 2 ≤ r) (hC : 0 < C) (hN : 0 < N) :
    HasSparseRefinerEmbeddings r C N :=
  (has_colored_partialClique_placements r N (C * r) C (C * C + 1)
    (by omega) hN hC).toRefinerEmbeddings hr

end ExistenceOfDesigns.Uniform
