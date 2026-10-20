/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDecomposition

/-!
# The auxiliary hypergraph of cliques

The auxiliary vertices are r-sets of original vertices. Each `k`-set gives an
auxiliary edge consisting of all its r-subsets. Matchings in this hypergraph are
edge-disjoint clique packings.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α : Type*} [DecidableEq α]

/-- The auxiliary hypergraph encoding all `k`-cliques on `V`. -/
def cliqueHypergraph (V : Finset α) (r k : ℕ) : Finset (Finset (Finset α)) :=
  (V.powersetCard k).image (fun b => b.powersetCard r)

omit [DecidableEq α] in
lemma r_edges_injective {V : Finset α} {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    Set.InjOn (fun b : Finset α => b.powersetCard r) (V.powersetCard k) := by
  intro b hb c hc hbc
  exact eq_of_powersetCard_eq
    ((mem_powersetCard.mp hb).2.trans (mem_powersetCard.mp hc).2.symm)
    (by omega : r ≠ 0) (by rw [(mem_powersetCard.mp hb).2]; exact hk) hbc

lemma cliqueHypergraph_uniform (V : Finset α) (r k : ℕ) :
    Pseudorandom.IsUniform (cliqueHypergraph V r k) (k.choose r) := by
  rintro Q hQ
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
  rw [card_powersetCard, (mem_powersetCard.mp hb).2]

lemma cliqueHypergraph_card (V : Finset α) {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    (cliqueHypergraph V r k).card = V.card.choose k := by
  rw [cliqueHypergraph, card_image_of_injOn (r_edges_injective hr hk), card_powersetCard]

/-- Every auxiliary vertex occurring in an edge is an `r`-set from `V`. -/
lemma cliqueHypergraph_vertex {V : Finset α} {r k : ℕ} {Q : Finset (Finset α)}
    (hQ : Q ∈ cliqueHypergraph V r k) {e : Finset α} (he : e ∈ Q) :
    e ∈ V.powersetCard r := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
  exact mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp he).1.trans (mem_powersetCard.mp hb).1,
      (mem_powersetCard.mp he).2⟩

/-- Filtering auxiliary edges can be counted before encoding the blocks as collections of `r`-sets. -/
lemma cliqueHypergraph_filter_card (V : Finset α) {r k : ℕ} (hr : 0 < r) (hk : r ≤ k)
    (p : Finset (Finset α) → Prop) [DecidablePred p] :
    ((cliqueHypergraph V r k).filter p).card =
      ((V.powersetCard k).filter (fun b => p (b.powersetCard r))).card := by
  rw [cliqueHypergraph, filter_image]
  exact card_image_of_injOn ((r_edges_injective hr hk).mono (filter_subset _ _))

/-- The exact number of `k`-cliques through a given `r`-set. -/
lemma cliqueHypergraph_degree {V : Finset α} {r k : ℕ} (hr : 0 < r) (hk : r ≤ k)
    {e : Finset α} (he : e ∈ V.powersetCard r) :
    Pseudorandom.degree (cliqueHypergraph V r k) e =
      (V.card - r).choose (k - r) := by
  unfold Pseudorandom.degree
  rw [cliqueHypergraph_filter_card V hr hk]
  have hfilter : (V.powersetCard k).filter (fun b => e ∈ b.powersetCard r) =
      (V.powersetCard k).filter (e ⊆ ·) := by
    ext b
    simp [(mem_powersetCard.mp he).2]
  rw [hfilter, card_filter_powersetCard_subset e V k (mem_powersetCard.mp he).1
    (by rw [(mem_powersetCard.mp he).2]; exact hk), (mem_powersetCard.mp he).2]

/-- Sets outside the ambient complete `r`-graph have degree zero. -/
lemma cliqueHypergraph_degree_eq_zero {V : Finset α} {r k : ℕ}
    {e : Finset α} (he : e ∉ V.powersetCard r) :
    Pseudorandom.degree (cliqueHypergraph V r k) e = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro Q hQ heQ
  exact he (cliqueHypergraph_vertex hQ heQ)

/-- A common-neighbour count reduces to counting blocks containing the union of two `r`-sets. -/
lemma cliqueHypergraph_codegree {V : Finset α} {r k : ℕ} (hr : 0 < r) (hk : r ≤ k)
    {e f : Finset α} (he : e ∈ V.powersetCard r) (hf : f ∈ V.powersetCard r)
    (hef : (e ∪ f).card ≤ k) :
    Pseudorandom.codegree (cliqueHypergraph V r k) e f =
      (V.card - (e ∪ f).card).choose (k - (e ∪ f).card) := by
  unfold Pseudorandom.codegree
  rw [cliqueHypergraph_filter_card V hr hk]
  have hfilter :
      (V.powersetCard k).filter (fun b => e ∈ b.powersetCard r ∧ f ∈ b.powersetCard r) =
      (V.powersetCard k).filter (e ∪ f ⊆ ·) := by
    ext b
    simp [(mem_powersetCard.mp he).2, (mem_powersetCard.mp hf).2, union_subset_iff]
  rw [hfilter, card_filter_powersetCard_subset _ V k
    (union_subset (mem_powersetCard.mp he).1 (mem_powersetCard.mp hf).1) hef]

/-- Distinct `r`-sets have codegree at most the number of cliques through an `(r + 1)`-set. -/
lemma cliqueHypergraph_codegree_le (V : Finset α) {r k : ℕ} (hr : 0 < r) (hk : r < k)
    (e f : Finset α) (hne : e ≠ f) :
    Pseudorandom.codegree (cliqueHypergraph V r k) e f ≤
      (V.card - (r + 1)).choose (k - (r + 1)) := by
  by_cases he : e ∈ V.powersetCard r
  · by_cases hf : f ∈ V.powersetCard r
    · have hecard := (mem_powersetCard.mp he).2
      have hfcard := (mem_powersetCard.mp hf).2
      have hthree : r + 1 ≤ (e ∪ f).card := by
        by_contra hlt
        have heq : e = e ∪ f :=
          eq_of_subset_of_card_le subset_union_left (by omega)
        have hfq : f = e ∪ f :=
          eq_of_subset_of_card_le subset_union_right (by omega)
        exact hne (heq.trans hfq.symm)
      obtain ⟨t, ht, htcard⟩ := exists_subset_card_eq hthree
      have htV : t ⊆ V := ht.trans
        (union_subset (mem_powersetCard.mp he).1 (mem_powersetCard.mp hf).1)
      unfold Pseudorandom.codegree
      rw [cliqueHypergraph_filter_card V hr (by omega)]
      calc
        _ ≤ ((V.powersetCard k).filter (t ⊆ ·)).card := by
          apply card_le_card
          intro b hb
          obtain ⟨hb, heb, hfb⟩ := mem_filter.mp hb
          exact mem_filter.mpr ⟨hb, ht.trans
            (union_subset (mem_powersetCard.mp heb).1 (mem_powersetCard.mp hfb).1)⟩
        _ = _ := by
          rw [card_filter_powersetCard_subset t V k htV (by omega), htcard]
    · have hz : Pseudorandom.codegree (cliqueHypergraph V r k) e f = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        rintro Q hQ ⟨_, hfQ⟩
        exact hf (cliqueHypergraph_vertex hQ hfQ)
      rw [hz]
      exact Nat.zero_le _
  · have hz : Pseudorandom.codegree (cliqueHypergraph V r k) e f = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      rintro Q hQ ⟨heQ, _⟩
      exact he (cliqueHypergraph_vertex hQ heQ)
    rw [hz]
    exact Nat.zero_le _

/-- Decode an auxiliary matching into a decomposition of the `r`-edges it covers. -/
theorem cliqueHypergraph_matching_decomposition {V : Finset α} {r k : ℕ}
    {M : Finset (Finset (Finset α))} (hM : M ⊆ cliqueHypergraph V r k)
    (hmatch : Pseudorandom.IsMatching M) :
    ∃ B, B ⊆ V.powersetCard k ∧ IsDecomposition r k (M.biUnion id) B := by
  let B := (V.powersetCard k).filter (fun b => b.powersetCard r ∈ M)
  have himage : B.image (fun b => b.powersetCard r) = M := by
    ext Q
    constructor
    · rintro hQ
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
      exact (mem_filter.mp hb).2
    · intro hQ
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (hM hQ)
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hQ⟩, rfl⟩
  refine ⟨B, filter_subset _ _, ?_, himage.symm ▸ hmatch, ?_⟩
  · intro b hb
    exact (mem_powersetCard.mp (mem_filter.mp hb).1).2
  · rw [← himage, image_biUnion]
    rfl

end ExistenceOfDesigns.Uniform
