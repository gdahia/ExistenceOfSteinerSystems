/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import ExistenceOfSteinerSystems.Hypergraph.SteinerSystem
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite pair decompositions

The matching library represents hypergraphs by finite sets of finite sets. This module
connects that representation to the project's `Hypergraph.IsSteinerSystem`: the auxiliary
vertices are pairs, and a block is represented by its set of pairs.

## Main definitions

* `IsPairDecomposition`: blocks of size `k` whose pair sets partition `E`.
* `blockHypergraph`: a finite block family as a hypergraph on all ambient vertices.

## Main statements

* `IsPairDecomposition.isSteinerSystem`: a decomposition of all pairs is a Steiner system.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- Blocks of size `k` whose pair sets partition `E`. -/
@[expose] def IsPairDecomposition (k : ℕ) (E B : Finset (Finset α)) : Prop :=
  Pseudorandom.IsUniform B k ∧
    Pseudorandom.IsMatching (B.image (fun b => b.powersetCard 2)) ∧
    B.biUnion (fun b => b.powersetCard 2) = E

/-- Every edge of a pair decomposition has size two. -/
lemma IsPairDecomposition.uniform_pairs {k : ℕ} {E B : Finset (Finset α)}
    (h : IsPairDecomposition k E B) : Pseudorandom.IsUniform E 2 := by
  intro e he
  obtain ⟨b, _, heb⟩ := mem_biUnion.mp (h.2.2.symm ▸ he)
  exact (mem_powersetCard.mp heb).2

/-- A family of uniform blocks is a decomposition when every target pair is
covered uniquely and no block contains pairs outside the target. -/
lemma IsPairDecomposition.of_unique_cover {k : ℕ} {E B : Finset (Finset α)}
    (hE : Pseudorandom.IsUniform E 2) (hB : Pseudorandom.IsUniform B k)
    (hsub : ∀ b ∈ B, b.powersetCard 2 ⊆ E)
    (hcover : ∀ e ∈ E, ∃! b, b ∈ B ∧ e ⊆ b) : IsPairDecomposition k E B := by
  refine ⟨hB, ?_, ?_⟩
  · rintro Q hQ T hT hQT
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hT
    apply disjoint_left.mpr
    intro e heb hec
    obtain ⟨d, _, hd⟩ := hcover e (hsub b hb heb)
    have hbd := hd b ⟨hb, (mem_powersetCard.mp heb).1⟩
    have hcd := hd c ⟨hc, (mem_powersetCard.mp hec).1⟩
    exact hQT (congrArg (powersetCard 2) (hbd.trans hcd.symm))
  · ext e
    constructor
    · intro he
      obtain ⟨b, hb, heb⟩ := mem_biUnion.mp he
      exact hsub b hb heb
    · intro he
      obtain ⟨b, ⟨hb, heb⟩, _⟩ := hcover e he
      exact mem_biUnion.mpr ⟨b, hb, mem_powersetCard.mpr ⟨heb, hE e he⟩⟩

/-- Every pair represented by a block belongs to the decomposed edge set. -/
lemma IsPairDecomposition.pairs_subset {k : ℕ} {E B : Finset (Finset α)}
    (h : IsPairDecomposition k E B) {b : Finset α} (hb : b ∈ B) :
    b.powersetCard 2 ⊆ E := by
  rw [← h.2.2]
  exact subset_biUnion_of_mem (fun b => b.powersetCard 2) hb

/-- A decomposed pair lies in exactly one block. -/
lemma IsPairDecomposition.existsUnique_block {k : ℕ} {E B : Finset (Finset α)}
    (h : IsPairDecomposition k E B) (hk : 2 ≤ k) {e : Finset α} (he : e ∈ E) :
    ∃! b, b ∈ B ∧ e ⊆ b := by
  obtain ⟨b, hb, heb⟩ := mem_biUnion.mp (h.2.2.symm ▸ he)
  refine ⟨b, ⟨hb, (mem_powersetCard.mp heb).1⟩, ?_⟩
  rintro b' ⟨hb', heb'⟩
  apply Finset.eq_of_powersetCard_eq (r := 2) ((h.1 b' hb').trans (h.1 b hb).symm)
    (by decide) (by rw [h.1 b' hb']; exact hk)
  by_contra hne
  have hd := h.2.1 _ (mem_image_of_mem _ hb') _ (mem_image_of_mem _ hb) hne
  exact disjoint_left.mp hd (mem_powersetCard.mpr
    ⟨heb', (mem_powersetCard.mp heb).2⟩) heb

/-- Removing one block removes exactly its pairs from a decomposition. -/
lemma IsPairDecomposition.erase_block {k : ℕ} {E B : Finset (Finset α)}
    (h : IsPairDecomposition k E B) (hk : 2 ≤ k) {b : Finset α} (hb : b ∈ B) :
    IsPairDecomposition k (E \ b.powersetCard 2) (B.erase b) := by
  refine ⟨fun c hc => h.1 c (mem_of_mem_erase hc), ?_, ?_⟩
  · intro Q hQ T hT hQT
    exact h.2.1 Q (image_subset_image (erase_subset b B) hQ)
      T (image_subset_image (erase_subset b B) hT) hQT
  · ext e
    constructor
    · intro he
      obtain ⟨c, hc, hec⟩ := mem_biUnion.mp he
      have hcB := mem_of_mem_erase hc
      have heE := h.pairs_subset hcB hec
      refine mem_sdiff.mpr ⟨heE, ?_⟩
      intro heb
      obtain ⟨d, _, hd⟩ := h.existsUnique_block hk heE
      have hcd := hd c ⟨hcB, (mem_powersetCard.mp hec).1⟩
      have hbd := hd b ⟨hb, (mem_powersetCard.mp heb).1⟩
      exact (mem_erase.mp hc).1 (hcd.trans hbd.symm)
    · intro he
      obtain ⟨heE, heb⟩ := mem_sdiff.mp he
      obtain ⟨c, hc, hec⟩ := mem_biUnion.mp (h.2.2.symm ▸ heE)
      have hcb : c ≠ b := fun hcb => heb (hcb ▸ hec)
      exact mem_biUnion.mpr ⟨c, mem_erase.mpr ⟨hcb, hc⟩, hec⟩

/-- Disjoint edge sets can be decomposed separately and their block families united. -/
lemma IsPairDecomposition.union {k : ℕ} {E F B C : Finset (Finset α)}
    (hB : IsPairDecomposition k E B) (hC : IsPairDecomposition k F C)
    (hEF : Disjoint E F) : IsPairDecomposition k (E ∪ F) (B ∪ C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases mem_union.mp hb with hb | hb
    · exact hB.1 b hb
    · exact hC.1 b hb
  · intro e he f hf hne
    rw [image_union] at he hf
    have cross : ∀ e ∈ B.image (fun b => b.powersetCard 2),
        ∀ f ∈ C.image (fun b => b.powersetCard 2), Disjoint e f := by
      rintro e he f hf
      obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hf
      exact hEF.mono (hB.pairs_subset hb) (hC.pairs_subset hc)
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hB.2.1 e he f hf hne
    · exact cross e he f hf
    · exact (cross f hf e he).symm
    · exact hC.2.1 e he f hf hne
  · rw [union_biUnion, hB.2.2, hC.2.2]

/-- A finite block family as a Mathlib hypergraph, with all ambient vertices present. -/
@[expose] def blockHypergraph (B : Finset (Finset α)) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := (fun b : Finset α => (b : Set α)) '' (B : Set (Finset α))
  subset_vertexSet_of_mem_edgeSet' := by intros; exact Set.subset_univ _

/-- An exact decomposition of all pairs is a Steiner system in the project's vocabulary. -/
theorem IsPairDecomposition.isSteinerSystem [Fintype α] {k : ℕ} {B : Finset (Finset α)}
    (h : IsPairDecomposition k (univ.powersetCard 2) B) (hk : 2 ≤ k) :
    (blockHypergraph B).IsSteinerSystem k := by
  constructor
  · rintro e ⟨b, hb, rfl⟩
    simpa using h.1 b hb
  · intro x _ y _ hxy
    have hpair : ({x, y} : Finset α) ∈ univ.powersetCard 2 := by simp [hxy]
    obtain ⟨b, ⟨hb, hsub⟩, hu⟩ := h.existsUnique_block hk hpair
    refine ⟨(b : Set α), ⟨⟨b, hb, rfl⟩, hsub (by simp), hsub (by simp)⟩, ?_⟩
    rintro e ⟨⟨c, hc, rfl⟩, hx, hy⟩
    apply congrArg (fun b : Finset α => (b : Set α))
    exact hu c ⟨hc, by
      simpa only [insert_subset_iff, singleton_subset_iff, Finset.mem_coe] using And.intro hx hy⟩

/-- Every pair is itself a block of size two. -/
private theorem pairs_decompose [Fintype α] :
    IsPairDecomposition 2 (univ.powersetCard 2) (univ.powersetCard 2 : Finset (Finset α)) := by
  have hp : ∀ b ∈ (univ.powersetCard 2 : Finset (Finset α)), b.powersetCard 2 = {b} := by
    intro b hb
    rw [← (mem_powersetCard.mp hb).2, powersetCard_self]
  refine ⟨fun b hb => (mem_powersetCard.mp hb).2, ?_, ?_⟩
  · rintro e he f hf hne
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hf
    rw [hp b hb, hp c hc] at hne ⊢
    simpa using hne
  · ext e
    simp only [mem_biUnion]
    constructor
    · rintro ⟨b, hb, he⟩
      rw [hp b hb, mem_singleton] at he
      simpa [he] using hb
    · intro he
      exact ⟨e, he, by rw [hp e he]; simp⟩

end ExistenceOfSteinerSystems
