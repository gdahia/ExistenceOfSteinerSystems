/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The auxiliary hypergraph of cliques

The auxiliary vertices are pairs of original vertices. Each `k`-set gives an
auxiliary edge consisting of all its pairs. Matchings in this hypergraph are
edge-disjoint clique packings.

## Main definitions

* `cliqueHypergraph`: the auxiliary hypergraph encoding all `k`-cliques on `V`.

## Main statements

* `cliqueHypergraph_codegree_le`: the codegrees of the auxiliary hypergraph.
* `cliqueHypergraph_matching_decomposition`: an auxiliary matching decomposes the pairs it covers.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- The auxiliary hypergraph encoding all `k`-cliques on `V`. -/
@[expose]
def cliqueHypergraph (V : Finset α) (k : ℕ) : Finset (Finset (Finset α)) :=
  (V.powersetCard k).image (fun b => b.powersetCard 2)

omit [DecidableEq α] in
private lemma pairs_injective {V : Finset α} {k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn (fun b : Finset α => b.powersetCard 2) (V.powersetCard k) := by
  intro b hb c hc hbc
  exact eq_of_powersetCard_eq
    ((mem_powersetCard.mp hb).2.trans (mem_powersetCard.mp hc).2.symm)
    (by decide : 2 ≠ 0) (by rw [(mem_powersetCard.mp hb).2]; exact hk) hbc

lemma cliqueHypergraph_uniform (V : Finset α) (k : ℕ) :
    Pseudorandom.IsUniform (cliqueHypergraph V k) (k.choose 2) := by
  rintro Q hQ
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
  rw [card_powersetCard, (mem_powersetCard.mp hb).2]

lemma cliqueHypergraph_card (V : Finset α) {k : ℕ} (hk : 2 ≤ k) :
    (cliqueHypergraph V k).card = V.card.choose k := by
  rw [cliqueHypergraph, card_image_of_injOn (pairs_injective hk), card_powersetCard]

/-- Every auxiliary vertex occurring in an edge is a pair from `V`. -/
lemma cliqueHypergraph_vertex {V : Finset α} {k : ℕ} {Q : Finset (Finset α)}
    (hQ : Q ∈ cliqueHypergraph V k) {e : Finset α} (he : e ∈ Q) :
    e ∈ V.powersetCard 2 := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
  exact mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp he).1.trans (mem_powersetCard.mp hb).1,
      (mem_powersetCard.mp he).2⟩

/-- Filtering auxiliary edges can be counted before encoding the blocks as pair sets. -/
lemma cliqueHypergraph_filter_card (V : Finset α) {k : ℕ} (hk : 2 ≤ k)
    (p : Finset (Finset α) → Prop) [DecidablePred p] :
    ((cliqueHypergraph V k).filter p).card =
      ((V.powersetCard k).filter (fun b => p (b.powersetCard 2))).card := by
  rw [cliqueHypergraph, filter_image]
  exact card_image_of_injOn ((pairs_injective hk).mono (filter_subset _ _))

/-- The exact number of `k`-cliques through a given pair. -/
lemma cliqueHypergraph_degree {V : Finset α} {k : ℕ} (hk : 2 ≤ k)
    {e : Finset α} (he : e ∈ V.powersetCard 2) :
    Pseudorandom.degree (cliqueHypergraph V k) e =
      (V.card - 2).choose (k - 2) := by
  unfold Pseudorandom.degree
  rw [cliqueHypergraph_filter_card V hk]
  have hfilter : (V.powersetCard k).filter (fun b => e ∈ b.powersetCard 2) =
      (V.powersetCard k).filter (e ⊆ ·) := by
    ext b
    simp [(mem_powersetCard.mp he).2]
  rw [hfilter, card_filter_powersetCard_subset e V k (mem_powersetCard.mp he).1
    (by rw [(mem_powersetCard.mp he).2]; exact hk), (mem_powersetCard.mp he).2]

/-- Pairs outside the ambient complete graph, and non-pairs, have degree zero. -/
lemma cliqueHypergraph_degree_eq_zero {V : Finset α} {k : ℕ}
    {e : Finset α} (he : e ∉ V.powersetCard 2) :
    Pseudorandom.degree (cliqueHypergraph V k) e = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro Q hQ heQ
  exact he (cliqueHypergraph_vertex hQ heQ)

/-- A common-neighbour count reduces to counting blocks containing the union of two pairs. -/
lemma cliqueHypergraph_codegree {V : Finset α} {k : ℕ} (hk : 2 ≤ k)
    {e f : Finset α} (he : e ∈ V.powersetCard 2) (hf : f ∈ V.powersetCard 2)
    (hef : (e ∪ f).card ≤ k) :
    Pseudorandom.codegree (cliqueHypergraph V k) e f =
      (V.card - (e ∪ f).card).choose (k - (e ∪ f).card) := by
  unfold Pseudorandom.codegree
  rw [cliqueHypergraph_filter_card V hk]
  have hfilter :
      (V.powersetCard k).filter (fun b => e ∈ b.powersetCard 2 ∧ f ∈ b.powersetCard 2) =
      (V.powersetCard k).filter (e ∪ f ⊆ ·) := by
    ext b
    simp [(mem_powersetCard.mp he).2, (mem_powersetCard.mp hf).2, union_subset_iff]
  rw [hfilter, card_filter_powersetCard_subset _ V k
    (union_subset (mem_powersetCard.mp he).1 (mem_powersetCard.mp hf).1) hef]

/-- Distinct pairs have codegree at most the number of cliques containing a fixed triple. -/
lemma cliqueHypergraph_codegree_le (V : Finset α) {k : ℕ} (hk : 3 ≤ k)
    {e f : Finset α} (hne : e ≠ f) :
    Pseudorandom.codegree (cliqueHypergraph V k) e f ≤
      (V.card - 3).choose (k - 3) := by
  by_cases he : e ∈ V.powersetCard 2
  · by_cases hf : f ∈ V.powersetCard 2
    · have hecard := (mem_powersetCard.mp he).2
      have hfcard := (mem_powersetCard.mp hf).2
      have hthree : 3 ≤ (e ∪ f).card := by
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
      rw [cliqueHypergraph_filter_card V (by omega)]
      calc
        _ ≤ ((V.powersetCard k).filter (t ⊆ ·)).card := by
          apply card_le_card
          intro b hb
          obtain ⟨hb, heb, hfb⟩ := mem_filter.mp hb
          exact mem_filter.mpr ⟨hb, ht.trans
            (union_subset (mem_powersetCard.mp heb).1 (mem_powersetCard.mp hfb).1)⟩
        _ = _ := by
          rw [card_filter_powersetCard_subset t V k htV (by omega), htcard]
    · have hz : Pseudorandom.codegree (cliqueHypergraph V k) e f = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        rintro Q hQ ⟨_, hfQ⟩
        exact hf (cliqueHypergraph_vertex hQ hfQ)
      rw [hz]
      exact Nat.zero_le _
  · have hz : Pseudorandom.codegree (cliqueHypergraph V k) e f = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      rintro Q hQ ⟨heQ, _⟩
      exact he (cliqueHypergraph_vertex hQ heQ)
    rw [hz]
    exact Nat.zero_le _

/-- Decode an auxiliary matching into a decomposition of the pairs it covers. -/
theorem cliqueHypergraph_matching_decomposition {V : Finset α} {k : ℕ}
    {M : Finset (Finset (Finset α))} (hM : M ⊆ cliqueHypergraph V k)
    (hmatch : Pseudorandom.IsMatching M) :
    ∃ B, B ⊆ V.powersetCard k ∧ IsPairDecomposition k (M.biUnion id) B := by
  let B := (V.powersetCard k).filter (fun b => b.powersetCard 2 ∈ M)
  have himage : B.image (fun b => b.powersetCard 2) = M := by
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

end ExistenceOfSteinerSystems
