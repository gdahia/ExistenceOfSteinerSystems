/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerMultigraph

/-! # Labeled cliques and extending a link clique across a fixed center -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Every edge of the clique appears exactly once among the labels. -/
structure IsLabeledClique (r k : ℕ) (p : ι → Finset α) (Q : Finset ι)
    (t : Finset α) : Prop where
  card : t.card = k
  injective : Set.InjOn p Q
  edges : Q.image p = t.powersetCard r

omit [DecidableEq ι] in
lemma IsLabeledClique.uniform {r k : ℕ} {p : ι → Finset α} {Q : Finset ι}
    {t : Finset α} (h : IsLabeledClique r k p Q t) :
    ∀ i ∈ Q, (p i).card = r := by
  intro i hi
  have he := mem_image_of_mem p hi
  rw [h.edges] at he
  exact (mem_powersetCard.mp he).2

omit [DecidableEq ι] in
lemma IsLabeledClique.support_subset {r k : ℕ} {p : ι → Finset α} {Q : Finset ι}
    {t : Finset α} (h : IsLabeledClique r k p Q t) :
    ∀ i ∈ Q, p i ⊆ t := by
  intro i hi
  have he := mem_image_of_mem p hi
  rw [h.edges] at he
  exact (mem_powersetCard.mp he).1

lemma isDivisible_clique (r k : ℕ) (t : Finset α) (ht : t.card = k) :
    IsDivisible r k (t.powersetCard r) := by
  intro s hs
  by_cases hst : s ⊆ t
  · rw [subsetDegree_powersetCard r t s hst hs.le, ht]
  · have hz : (t.powersetCard r).filter (s ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hse
      exact hst (hse.trans (mem_powersetCard.mp he).1)
    simp [subsetDegree, hz]

omit [DecidableEq ι] in
lemma IsLabeledClique.divisible {r k : ℕ} {p : ι → Finset α} {Q : Finset ι}
    {t : Finset α} (h : IsLabeledClique r k p Q t) : IsLabeledDivisible r k p Q := by
  apply (labeledDivisible_iff_image p Q h.injective).mpr
  rw [h.edges]
  exact isDivisible_clique r k t h.card

omit [DecidableEq ι] in
/-- Adjoining the center to every link edge gives exactly those full edges
that contain the center. -/
lemma cone_edges {r k : ℕ} {p : ι → Finset α} {Q : Finset ι} {t : Finset α}
    (S : Finset α) (hSr : S.card ≤ r) (hSt : Disjoint S t)
    (h : IsLabeledClique (r - S.card) k p Q t) :
    Q.image (fun i => S ∪ p i) = ((S ∪ t).powersetCard r).filter (S ⊆ ·) := by
  ext e
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    have hSi : Disjoint S (p i) := hSt.mono_right (h.support_subset i hi)
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨union_subset_union Subset.rfl (h.support_subset i hi), ?_⟩,
      subset_union_left⟩
    rw [card_union_of_disjoint hSi, h.uniform i hi]
    omega
  · intro he
    obtain ⟨he, hSe⟩ := mem_filter.mp he
    obtain ⟨heSt, hecard⟩ := mem_powersetCard.mp he
    have het : e \ S ⊆ t := by
      intro v hv
      have hve := mem_sdiff.mp hv
      exact (mem_union.mp (heSt hve.1)).resolve_left hve.2
    have hdiff : e \ S ∈ t.powersetCard (r - S.card) :=
      mem_powersetCard.mpr ⟨het, by rw [card_sdiff_of_subset hSe, hecard]⟩
    rw [← h.edges] at hdiff
    obtain ⟨i, hi, hpi⟩ := mem_image.mp hdiff
    refine mem_image.mpr ⟨i, hi, ?_⟩
    rw [hpi, union_sdiff_of_subset hSe]

omit [DecidableEq ι] in
lemma cone_injective {r k : ℕ} {p : ι → Finset α} {Q : Finset ι} {t : Finset α}
    (S : Finset α) (hSt : Disjoint S t) (h : IsLabeledClique r k p Q t) :
    Set.InjOn (fun i => S ∪ p i) Q := by
  intro i hi j hj hij
  apply h.injective hi hj
  have hsi := hSt.mono_right (h.support_subset i hi)
  have hsj := hSt.mono_right (h.support_subset j hj)
  have hc := congrArg (fun e => e \ S) hij
  simpa [union_sdiff_left, sdiff_eq_left.mpr hsi.symm,
    sdiff_eq_left.mpr hsj.symm] using hc

end ExistenceOfDesigns.Uniform
