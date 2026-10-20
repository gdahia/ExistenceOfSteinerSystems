/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerMultigraph

/-! # Links of labeled divisible hypergraphs -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Keep the labels of the edges through `S`, and delete `S` from their supports. -/
def labeledLinkEdges (p : ι → Finset α) (E : Finset ι) (S : Finset α) : Finset ι :=
  E.filter (S ⊆ p ·)

omit [DecidableEq ι] in
lemma labeledSubsetDegree_link (p : ι → Finset α) (E : Finset ι)
    (S T : Finset α) (hST : Disjoint S T) :
    labeledSubsetDegree (fun i => p i \ S) (labeledLinkEdges p E S) T =
      labeledSubsetDegree p E (S ∪ T) := by
  unfold labeledSubsetDegree labeledLinkEdges
  congr 1
  ext i
  simp only [mem_filter, union_subset_iff, subset_sdiff]
  have hTS : Disjoint T S := hST.symm
  simp [hTS, and_assoc]

omit [DecidableEq ι] in
/-- Divisibility of a hypergraph induces the lower-uniformity divisibility of
its link. This includes non-singleton centers and parallel edge labels. -/
theorem IsLabeledDivisible.link {r k : ℕ} {p : ι → Finset α} {E : Finset ι}
    (h : IsLabeledDivisible r k p E) (S : Finset α) :
    IsLabeledDivisible (r - S.card) (k - S.card)
      (fun i => p i \ S) (labeledLinkEdges p E S) := by
  intro T hT
  by_cases hST : Disjoint S T
  · rw [labeledSubsetDegree_link p E S T hST]
    have hcard : (S ∪ T).card = S.card + T.card := card_union_of_disjoint hST
    have hs : (S ∪ T).card < r := by omega
    simpa only [hcard, Nat.sub_sub] using h (S ∪ T) hs
  · have hzero : labeledSubsetDegree (fun i => p i \ S)
        (labeledLinkEdges p E S) T = 0 := by
      unfold labeledSubsetDegree
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro i hi hTi
      apply hST
      apply disjoint_left.mpr
      intro v hvS hvT
      exact (mem_sdiff.mp (hTi hvT)).2 hvS
    rw [hzero]
    exact dvd_zero _

omit [DecidableEq ι] in
lemma labeledLink_uniform {r : ℕ} (p : ι → Finset α) (E : Finset ι)
    (hE : ∀ i ∈ E, (p i).card = r) (S : Finset α) :
    ∀ i ∈ labeledLinkEdges p E S, (p i \ S).card = r - S.card := by
  intro i hi
  obtain ⟨hiE, hSi⟩ := mem_filter.mp hi
  rw [card_sdiff_of_subset hSi, hE i hiE]

end ExistenceOfDesigns.Uniform
