/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerOmni
public import ExistenceOfDesigns.RefinerLabelMap

/-! # Relabeling and assembling labeled clique decompositions -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α β ι κ : Type*} [DecidableEq α] [DecidableEq β]
  [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
lemma IsLabeledClique.map_vertices {r k : ℕ} {p : ι → Finset α}
    {Q : Finset ι} {t : Finset α} (h : IsLabeledClique r k p Q t) (f : α ↪ β) :
    IsLabeledClique r k (fun i => (p i).map f) Q (t.map f) := by
  refine ⟨by simpa using h.card, ?_, ?_⟩
  · intro i hi j hj hij
    exact h.injective hi hj (Finset.map_injective f hij)
  · rw [powersetCard_map, ← h.edges, map_eq_image, image_image]
    rfl

omit [DecidableEq ι] in
omit [DecidableEq κ] in
lemma IsLabeledClique.map_labels {r k : ℕ} {p : ι → Finset α}
    {Q : Finset ι} {t : Finset α} (h : IsLabeledClique r k p Q t)
    (q : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, q (f i) = p i) :
    IsLabeledClique r k q (Q.map f) t := by
  classical
  refine ⟨h.card, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    rw [hf, hf] at hab
    exact congrArg f (h.injective hi hj hab)
  · simpa only [map_eq_image, image_image, Function.comp_def, hf] using h.edges

lemma IsLabeledCliqueDecomposition.map_vertices {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledCliqueDecomposition r k p E H) (f : α ↪ β) :
    IsLabeledCliqueDecomposition r k (fun i => (p i).map f) E H := by
  refine ⟨?_, h.disjoint, h.cover⟩
  intro Q hQ
  obtain ⟨t, ht⟩ := h.cliques Q hQ
  exact ⟨t.map f, ht.map_vertices f⟩

lemma IsLabeledCliqueDecomposition.map_labels {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledCliqueDecomposition r k p E H)
    (q : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, q (f i) = p i) :
    IsLabeledCliqueDecomposition r k q (E.map f) (H.map (mapEmbedding f).toEmbedding) := by
  refine ⟨?_, pairwiseDisjoint_map_labels h.disjoint f, ?_⟩
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := mem_map.mp hQ
    obtain ⟨t, ht⟩ := h.cliques P hP
    exact ⟨t, ht.map_labels q f hf⟩
  · rw [map_biUnion_labels, h.cover]

lemma IsLabeledCliqueDecomposition.union {r k : ℕ} {p : ι → Finset α}
    {E F : Finset ι} {H J : Finset (Finset ι)}
    (hH : IsLabeledCliqueDecomposition r k p E H)
    (hJ : IsLabeledCliqueDecomposition r k p F J) (hEF : Disjoint E F) :
    IsLabeledCliqueDecomposition r k p (E ∪ F) (H ∪ J) := by
  refine ⟨fun Q hQ => (mem_union.mp hQ).elim (hH.cliques Q) (hJ.cliques Q), ?_, ?_⟩
  · intro P hP Q hQ hne
    have hsubH (P) (hP : P ∈ H) : P ⊆ E := by
      rw [← hH.cover]
      exact subset_biUnion_of_mem id hP
    have hsubJ (P) (hP : P ∈ J) : P ⊆ F := by
      rw [← hJ.cover]
      exact subset_biUnion_of_mem id hP
    rcases mem_union.mp hP with hP | hP <;> rcases mem_union.mp hQ with hQ | hQ
    · exact hH.disjoint hP hQ hne
    · exact hEF.mono (hsubH P hP) (hsubJ Q hQ)
    · exact hEF.symm.mono (hsubJ P hP) (hsubH Q hQ)
    · exact hJ.disjoint hP hQ hne
  · rw [union_biUnion, hH.cover, hJ.cover]

omit [DecidableEq κ] in
lemma IsLabeledCliqueDecomposition.of_indexed {r k : ℕ} (I : Finset κ)
    (p : ι → Finset α) (Q : κ → Finset ι) (t : κ → Finset α)
    (hc : ∀ i ∈ I, IsLabeledClique r k p (Q i) (t i))
    (hd : (I : Set κ).PairwiseDisjoint Q) :
    IsLabeledCliqueDecomposition r k p (I.biUnion Q) (I.image Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hP
    exact ⟨t i, hc i hi⟩
  · intro P hP R hR hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hP
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hR
    exact hd hi hj (fun hij => hne (hij ▸ rfl))
  · rw [image_biUnion]
    rfl

lemma IsDecomposition.toLabeled {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) :
    IsLabeledCliqueDecomposition r k id E (B.image (·.powersetCard r)) := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro Q hQ
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
    exact ⟨b, h.1 b hb, fun _ _ _ _ hij => hij, by simp⟩
  · rw [image_biUnion]
    exact h.2.2

omit [DecidableEq ι] in
lemma IsLabeledDivisible.map_vertices [Finite α] {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} (h : IsLabeledDivisible r k p E) (f : α ↪ β) :
    IsLabeledDivisible r k (fun i => (p i).map f) E := by
  classical
  let := Fintype.ofFinite α
  intro s hs
  by_cases hsf : s ⊆ univ.map f
  · obtain ⟨t, _, rfl⟩ := subset_map_iff.mp hsf
    simpa only [card_map, labeledSubsetDegree, map_subset_map] using h t (by simpa using hs)
  · have hz : E.filter (fun i => s ⊆ (p i).map f) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi hsi
      exact hsf (hsi.trans (map_subset_map.mpr (subset_univ _)))
    simp only [labeledSubsetDegree, hz, card_empty, dvd_zero]

end ExistenceOfDesigns.Uniform
