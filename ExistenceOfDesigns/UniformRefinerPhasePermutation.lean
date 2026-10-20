/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPreparedPhase
public import ExistenceOfDesigns.UniformRefinerPoolMap
public import ExistenceOfDesigns.RefinerParticipationAssembly
public import ExistenceOfDesigns.UniformRefinerComponentMap
public import ExistenceOfDesigns.UniformRefinerLocalAssembly

/-! # Global refinement after independently moving the local components -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
namespace PreparedFlatPhase
variable {r k i C K U C₀ D DL : ℕ} (F : PreparedFlatPhase α ι r k i C K U C₀ D DL)

lemma reserve_private : (F.placement.centers : Set (Finset α)).PairwiseDisjoint F.reserve := by
  intro S hS T hT hST
  exact (F.components_disjoint hS hT hST).mono subset_union_right subset_union_right

lemma input_fixed (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) :
    ∀ S ∈ F.placement.centers, ∀ e ∈ labeledLinkEdges F.placement.support F.placement.input S,
      (F.placement.support e).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding =
        F.placement.support e := by
  intro S hS e he
  apply map_poolPermutation_of_disjoint
  have hScard := (mem_powersetCard.mp (F.placement.centers_uniform hS)).2
  have hSY := (F.placement.centers_outside S hS).mono_right F.placement.old_subset
  have heq := flat_link_outside_eq F.input_flat hScard hSY he
  apply disjoint_left.mpr
  intro v hv hvW
  have hvS : v ∈ S := heq ▸ mem_sdiff.mpr ⟨hv, (mem_sdiff.mp hvW).2⟩
  exact disjoint_left.mp (F.placement.centers_outside S hS) hvS (mem_sdiff.mp hvW).1

/-- The support map after applying each component's fresh-pool permutation. -/
noncomputable def permutedSupport
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) : ι → Finset α :=
  componentVertexSupport F.placement.support F.placement.centers F.reserve
    (fun S => Equiv.Perm.ofSubtype (σ S))

lemma permutedSupport_input
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y))
    {e : ι} (he : e ∈ F.placement.input) : F.permutedSupport σ e = F.placement.support e :=
  componentVertexSupport_input _ _ _ _ _ F.reserve_disjoint he

lemma permutedSupport_reserve
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y))
    {S : Finset α} (hS : S ∈ F.placement.centers) {e : ι} (he : e ∈ F.reserve S) :
    F.permutedSupport σ e =
      (F.placement.support e).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding :=
  componentVertexSupport_reserve _ _ _ _ F.reserve_private hS he

lemma permuted_local
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) :
    ∀ S ∈ F.placement.centers, IsLocalRefiner r k S (F.permutedSupport σ)
      (F.reserve S) (labeledLinkEdges F.placement.support F.placement.input S)
      (F.remainder S) (F.placement.pieces S) := by
  apply IsLocalRefiner.permute_components F.placement.support F.placement.centers id
    F.placement.input (labeledLinkEdges F.placement.support F.placement.input)
    F.reserve F.remainder F.placement.pieces (fun S => Equiv.Perm.ofSubtype (σ S))
    F.local_refiner F.reserve_disjoint F.reserve_private
    (fun _ _ => filter_subset _ _) (F.input_fixed σ)
  intro S hS
  exact map_poolPermutation_of_disjoint _ S (σ S)
    ((F.placement.centers_outside S hS).mono_right sdiff_subset)

/-- The input labels having fewer than `i` vertices outside the current pool. -/
noncomputable def untouched : Finset ι :=
  F.placement.input.filter (fun e => (F.placement.support e \ F.placement.Z).card < i)

lemma input_cover : F.placement.input =
    F.placement.centers.biUnion (labeledLinkEdges F.placement.support F.placement.input) ∪
      F.untouched := by
  apply Subset.antisymm
  · intro e he
    by_cases hlt : (F.placement.support e \ F.placement.Z).card < i
    · exact mem_union_right _ (mem_filter.mpr ⟨he, hlt⟩)
    · obtain ⟨S, hS, heS⟩ := flat_links_cover
        (F.input_flat.mono_pool F.placement.old_subset) F.placement.input_subset he (by omega)
      exact mem_union_left _ (mem_biUnion.mpr ⟨S, F.centers_eq ▸ hS, heS⟩)
  · intro e he
    rcases mem_union.mp he with heL | heB
    · obtain ⟨S, _, heS⟩ := mem_biUnion.mp heL
      exact (mem_filter.mp heS).1
    · exact (mem_filter.mp heB).1

lemma untouched_disjoint : Disjoint F.untouched
    (F.placement.centers.biUnion (labeledLinkEdges F.placement.support F.placement.input) ∪
      F.placement.centers.biUnion F.reserve) := by
  apply disjoint_union_right.mpr
  constructor
  · apply disjoint_left.mpr
    intro e heB heL
    obtain ⟨S, hS, heS⟩ := mem_biUnion.mp heL
    have heq := flat_link_outside_eq (F.input_flat.mono_pool F.placement.old_subset)
      (mem_powersetCard.mp (F.placement.centers_uniform hS)).2
      (F.placement.centers_outside S hS) heS
    have hlt := (mem_filter.mp heB).2
    rw [heq, (mem_powersetCard.mp (F.placement.centers_uniform hS)).2] at hlt
    omega
  · exact F.reserve_disjoint.symm.mono_left (filter_subset _ _)

lemma permuted_refiner
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) :
    IsLabeledRefinerWithRemainder r k (F.permutedSupport σ)
      (F.placement.centers.biUnion F.reserve) F.placement.input
      (F.untouched ∪ F.placement.centers.biUnion F.remainder)
      (F.placement.centers.biUnion F.placement.pieces) := by
  apply assemble_local_refiners (F.permutedSupport σ) F.placement.centers id F.placement.input
    F.untouched (labeledLinkEdges F.placement.support F.placement.input)
    F.reserve F.remainder F.placement.pieces (F.permuted_local σ)
    (fun _ _ => filter_subset _ _) (filter_subset _ _)
  · rw [← union_comm, ← F.input_cover]
  · exact F.reserve_disjoint
  · exact F.components_disjoint
  · intro L hLX hL S _
    have hlinks : labeledLinkEdges (F.permutedSupport σ) F.placement.input S =
        labeledLinkEdges F.placement.support F.placement.input S := by
      apply filter_congr
      intro e he
      rw [F.permutedSupport_input σ he]
    simpa only [hlinks, id_eq] using hL.link_subgraph hLX S

lemma permuted_participation : HasRefinementParticipation C
    (F.placement.centers.biUnion F.reserve) F.placement.input
    (F.untouched ∪ F.placement.centers.biUnion F.remainder)
    (F.placement.centers.biUnion F.placement.pieces) := by
  have hp := HasRefinementParticipation.biUnion C F.placement.centers F.reserve
    (labeledLinkEdges F.placement.support F.placement.input) F.remainder F.placement.pieces
    F.participation (fun S hS => (F.local_refiner S hS).subset)
    (fun S hS => (F.local_refiner S hS).remainder_subset.trans subset_union_right)
      F.components_disjoint
  have hsub : ∀ Q ∈ F.placement.centers.biUnion F.placement.pieces,
      Q ⊆ F.placement.centers.biUnion (labeledLinkEdges F.placement.support F.placement.input) ∪
        F.placement.centers.biUnion F.reserve := by
    intro Q hQ e he
    obtain ⟨S, hS, hQS⟩ := mem_biUnion.mp hQ
    rcases mem_union.mp ((F.local_refiner S hS).subset Q hQS he) with heX | heR
    · exact mem_union_left _ (mem_biUnion.mpr ⟨S, hS, heX⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨S, hS, heR⟩)
  have hm := hp.add_untouched hsub F.untouched_disjoint
  rw [← F.input_cover, union_comm (F.placement.centers.biUnion F.remainder)] at hm
  exact hm

lemma permuted_remainder_flat
    (σ : Finset α → Equiv.Perm ↥(F.placement.Z \ F.placement.Y)) :
    IsFlat (F.permutedSupport σ)
      (F.untouched ∪ F.placement.centers.biUnion F.remainder) F.placement.Z (i - 1) := by
  intro e he
  rcases mem_union.mp he with heB | heY
  · have hb := mem_filter.mp heB
    rw [F.permutedSupport_input σ hb.1]
    omega
  · obtain ⟨S, hS, heS⟩ := mem_biUnion.mp heY
    rw [F.permutedSupport_reserve σ hS ((F.local_refiner S hS).remainder_subset heS)]
    exact (F.remainder_flat S hS).poolPermutation (σ S) sdiff_subset e heS

end PreparedFlatPhase
end ExistenceOfDesigns.Uniform
