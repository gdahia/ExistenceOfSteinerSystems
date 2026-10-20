/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerEdgePushGlobalAssembly
public import ExistenceOfDesigns.UniformRefinerComponentUnion
public import ExistenceOfDesigns.RefinerParticipationAssembly
public import ExistenceOfDesigns.UniformRefinerEdgePushGlobalLabels
public import ExistenceOfDesigns.UniformRefinerLabelMap

/-! # Simultaneous clique completions of selected edge labels -/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma edgePushComponents_disjoint (r : ℕ) (M : ℕ) (p S : ι → Finset α) :
    Pairwise (fun i j => Disjoint
      ({Sum.inl i} ∪ (edgePushReserve r M (S i) (p i)).map (edgePushLabelEmbedding M i))
      ({Sum.inl j} ∪ (edgePushReserve r M (S j) (p j)).map (edgePushLabelEmbedding M j))) := by
  intro i j hij
  simpa only [map_union, map_singleton, edgePushLabelEmbedding_none] using
    edgePushLabels_disjoint M (fun i => {none} ∪ edgePushReserve r M (S i) (p i)) hij

/-- Process the selected labels independently, leaving all other old labels untouched. -/
theorem global_edgePush_refiner (r : ℕ) {k M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (I X : Finset ι) (hIX : I ⊆ X)
    (hS : ∀ i ∈ I, (S i).card = k) (he : ∀ i ∈ I, p i ∈ (S i).powersetCard r)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M) :
    IsLabeledRefinerWithRemainder r k (globalEdgePushSupport p M)
      (globalEdgePushReserve r M p S I) (X.map Function.Embedding.inl)
      (globalEdgePushReserve r M p S I ∪ (X \ I).map Function.Embedding.inl)
      (globalEdgePushFamily r hM p S I) ∧
    RefinesEverySubset (globalEdgePushReserve r M p S I) (X.map Function.Embedding.inl)
      (globalEdgePushReserve r M p S I ∪ (X \ I).map Function.Embedding.inl)
      (globalEdgePushFamily r hM p S I) := by
  let R := fun i => (edgePushReserve r M (S i) (p i)).map (edgePushLabelEmbedding M i)
  let X₀ := fun i => ({Sum.inl i} : Finset (GlobalEdgePushLabel α ι M))
  let H := fun i => ({edgePushClique r hM (S i) (p i)} : Finset (Finset (EdgePushLabel α M))).map
    (mapEmbedding (edgePushLabelEmbedding M i)).toEmbedding
  have href : ∀ i ∈ I, IsLabeledRefinerWithRemainder r k (globalEdgePushSupport p M)
      (R i) (X₀ i) (R i) (H i) := by
    intro i hi
    simpa only [R, X₀, H, map_singleton, edgePushLabelEmbedding_none] using
      (edgePush_refiner r hM (S i) (p i) (hS i hi) (he i hi) hmod).map_labels
        (globalEdgePushSupport p M) (edgePushLabelEmbedding M i)
        (globalEdgePushSupport_embedding p M i)
  have hall : ∀ i ∈ I, RefinesEverySubset (R i) (X₀ i) (R i) (H i) := by
    intro i hi
    simpa only [R, X₀, H, map_singleton, edgePushLabelEmbedding_none] using
      (edgePush_refines_every_subset r hM (S i) (p i) (he i hi)).map_labels
        (edgePushLabelEmbedding M i)
  have hdisj : (I : Set ι).PairwiseDisjoint (fun i => X₀ i ∪ R i) :=
    fun i _ j _ hij => edgePushComponents_disjoint r M p S hij
  have hg := IsLabeledRefinerWithRemainder.biUnion I R X₀ R H href hall hdisj
  have ha := RefinesEverySubset.biUnion I R X₀ R H hall (fun i hi => (href i hi).subset) hdisj
  have hX : I.biUnion X₀ = I.map Function.Embedding.inl := singleton_input_biUnion I M
  have hH : I.biUnion H = globalEdgePushFamily r hM p S I := globalEdgePushFamily_biUnion r hM p S I
  change IsLabeledRefinerWithRemainder r k (globalEdgePushSupport p M)
    (globalEdgePushReserve r M p S I) _ (globalEdgePushReserve r M p S I) _ at hg
  change RefinesEverySubset (globalEdgePushReserve r M p S I) _ (globalEdgePushReserve r M p S
    I) _ at ha
  rw [hX, hH] at hg ha
  have hg' := hg.add_untouched ha ((X \ I).map Function.Embedding.inl)
    (untouched_disjoint_processed r p S I X)
  have ha' := ha.add_untouched ((X \ I).map Function.Embedding.inl)
  rw [input_union_untouched I X hIX] at hg' ha'
  exact ⟨hg', ha'⟩

theorem global_edgePush_participation (r : ℕ) {k M : ℕ} (hM : 0 < M)
    (p S : ι → Finset α) (I X : Finset ι) (hIX : I ⊆ X)
    (hS : ∀ i ∈ I, (S i).card = k) (he : ∀ i ∈ I, p i ∈ (S i).powersetCard r)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M) :
    HasRefinementParticipation (k.choose r + 1)
      (globalEdgePushReserve r M p S I) (X.map Function.Embedding.inl)
      (globalEdgePushReserve r M p S I ∪ (X \ I).map Function.Embedding.inl)
      (globalEdgePushFamily r hM p S I) := by
  let R := fun i => (edgePushReserve r M (S i) (p i)).map (edgePushLabelEmbedding M i)
  let X₀ := fun i => ({Sum.inl i} : Finset (GlobalEdgePushLabel α ι M))
  let H := fun i => ({edgePushClique r hM (S i) (p i)} : Finset (Finset (EdgePushLabel α M))).map
    (mapEmbedding (edgePushLabelEmbedding M i)).toEmbedding
  have href : ∀ i ∈ I, IsLabeledRefinerWithRemainder r k (globalEdgePushSupport p M)
      (R i) (X₀ i) (R i) (H i) := by
    intro i hi
    simpa only [R, X₀, H, map_singleton, edgePushLabelEmbedding_none] using
      (edgePush_refiner r hM (S i) (p i) (hS i hi) (he i hi) hmod).map_labels
        (globalEdgePushSupport p M) (edgePushLabelEmbedding M i)
        (globalEdgePushSupport_embedding p M i)
  have hpart : ∀ i ∈ I, HasRefinementParticipation (k.choose r + 1) (R i) (X₀ i) (R i) (H i) := by
    intro i hi
    simpa only [R, X₀, H, map_singleton, edgePushLabelEmbedding_none] using
      (edgePush_participation r hM (S i) (p i) (hS i hi)).map_labels (edgePushLabelEmbedding M i)
  have hdisj : (I : Set ι).PairwiseDisjoint (fun i => X₀ i ∪ R i) :=
    fun i _ j _ hij => edgePushComponents_disjoint r M p S hij
  have hp := HasRefinementParticipation.biUnion (k.choose r + 1) I R X₀ R H hpart
    (fun i hi => (href i hi).subset) (fun _ _ => subset_union_right) hdisj
  have hX : I.biUnion X₀ = I.map Function.Embedding.inl := singleton_input_biUnion I M
  have hH : I.biUnion H = globalEdgePushFamily r hM p S I := globalEdgePushFamily_biUnion r hM p S I
  change HasRefinementParticipation (k.choose r + 1)
    (globalEdgePushReserve r M p S I) _ (globalEdgePushReserve r M p S I) _ at hp
  rw [hX, hH] at hp
  have hg := (global_edgePush_refiner r hM p S I I (Subset.refl _) hS he hmod).1
  have hsub : ∀ Q ∈ globalEdgePushFamily r hM p S I,
      Q ⊆ I.map Function.Embedding.inl ∪ globalEdgePushReserve r M p S I := hg.subset
  have hp' := hp.add_untouched hsub (untouched_disjoint_processed r p S I X)
  rw [input_union_untouched I X hIX] at hp'
  exact hp'

end ExistenceOfDesigns.Uniform
