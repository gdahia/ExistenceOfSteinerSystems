/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.PairDecomposition

/-! # Decompositions into complete uniform hypergraphs

Blocks of size `k` partition a finite family of `r`-edges. The uniqueness
and block-removal lemmas apply when `0 < r ≤ k`.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- Blocks of size `k` whose sets of r vertices partition `E`. -/
def IsDecomposition (r k : ℕ) (E B : Finset (Finset α)) : Prop :=
  Pseudorandom.IsUniform B k ∧
    Pseudorandom.IsMatching (B.image (fun b => b.powersetCard r)) ∧
    B.biUnion (fun b => b.powersetCard r) = E

/-- Every edge of a decomposition has the specified uniformity. -/
lemma IsDecomposition.uniform_edges {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) : Pseudorandom.IsUniform E r := by
  intro e he
  obtain ⟨b, _, heb⟩ := mem_biUnion.mp (h.2.2.symm ▸ he)
  exact (mem_powersetCard.mp heb).2

/-- A family of uniform blocks is a decomposition when every target edge is
covered uniquely and no block contains edges outside the target. -/
lemma IsDecomposition.of_unique_cover {r k : ℕ} {E B : Finset (Finset α)}
    (hE : Pseudorandom.IsUniform E r) (hB : Pseudorandom.IsUniform B k)
    (hsub : ∀ b ∈ B, b.powersetCard r ⊆ E)
    (hcover : ∀ e ∈ E, ∃! b, b ∈ B ∧ e ⊆ b) : IsDecomposition r k E B := by
  refine ⟨hB, ?_, ?_⟩
  · rintro Q hQ T hT hQT
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hT
    apply disjoint_left.mpr
    intro e heb hec
    obtain ⟨d, _, hd⟩ := hcover e (hsub b hb heb)
    have hbd := hd b ⟨hb, (mem_powersetCard.mp heb).1⟩
    have hcd := hd c ⟨hc, (mem_powersetCard.mp hec).1⟩
    exact hQT (congrArg (powersetCard r) (hbd.trans hcd.symm))
  · ext e
    constructor
    · intro he
      obtain ⟨b, hb, heb⟩ := mem_biUnion.mp he
      exact hsub b hb heb
    · intro he
      obtain ⟨b, ⟨hb, heb⟩, _⟩ := hcover e he
      exact mem_biUnion.mpr ⟨b, hb, mem_powersetCard.mpr ⟨heb, hE e he⟩⟩

/-- Every edge represented by a block belongs to the decomposed edge set. -/
lemma IsDecomposition.edges_subset {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) {b : Finset α} (hb : b ∈ B) :
    b.powersetCard r ⊆ E := by
  rw [← h.2.2]
  exact subset_biUnion_of_mem (fun b => b.powersetCard r) hb

/-- A decomposed edge lies in exactly one block. -/
lemma IsDecomposition.existsUnique_block {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) (hr : 0 < r) (hk : r ≤ k) {e : Finset α} (he : e ∈ E) :
    ∃! b, b ∈ B ∧ e ⊆ b := by
  obtain ⟨b, hb, heb⟩ := mem_biUnion.mp (h.2.2.symm ▸ he)
  refine ⟨b, ⟨hb, (mem_powersetCard.mp heb).1⟩, ?_⟩
  rintro b' ⟨hb', heb'⟩
  apply Finset.eq_of_powersetCard_eq (r := r) ((h.1 b' hb').trans (h.1 b hb).symm)
    (Nat.ne_of_gt hr) (by rw [h.1 b' hb']; exact hk)
  by_contra hne
  have hd := h.2.1 _ (mem_image_of_mem _ hb') _ (mem_image_of_mem _ hb) hne
  exact disjoint_left.mp hd (mem_powersetCard.mpr
    ⟨heb', (mem_powersetCard.mp heb).2⟩) heb

/-- Removing one block removes exactly its edges from a decomposition. -/
lemma IsDecomposition.erase_block {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) (hr : 0 < r) (hk : r ≤ k) {b : Finset α} (hb : b ∈ B) :
    IsDecomposition r k (E \ b.powersetCard r) (B.erase b) := by
  refine ⟨fun c hc => h.1 c (mem_of_mem_erase hc), ?_, ?_⟩
  · intro Q hQ T hT hQT
    exact h.2.1 Q (image_subset_image (erase_subset b B) hQ)
      T (image_subset_image (erase_subset b B) hT) hQT
  · ext e
    constructor
    · intro he
      obtain ⟨c, hc, hec⟩ := mem_biUnion.mp he
      have hcB := mem_of_mem_erase hc
      have heE := h.edges_subset hcB hec
      refine mem_sdiff.mpr ⟨heE, ?_⟩
      intro heb
      obtain ⟨d, _, hd⟩ := h.existsUnique_block hr hk heE
      have hcd := hd c ⟨hcB, (mem_powersetCard.mp hec).1⟩
      have hbd := hd b ⟨hb, (mem_powersetCard.mp heb).1⟩
      exact (mem_erase.mp hc).1 (hcd.trans hbd.symm)
    · intro he
      obtain ⟨heE, heb⟩ := mem_sdiff.mp he
      obtain ⟨c, hc, hec⟩ := mem_biUnion.mp (h.2.2.symm ▸ heE)
      have hcb : c ≠ b := fun hcb => heb (hcb ▸ hec)
      exact mem_biUnion.mpr ⟨c, mem_erase.mpr ⟨hcb, hc⟩, hec⟩

/-- Disjoint edge sets can be decomposed separately and their block families united. -/
lemma IsDecomposition.union {r k : ℕ} {E F B C : Finset (Finset α)}
    (hB : IsDecomposition r k E B) (hC : IsDecomposition r k F C)
    (hEF : Disjoint E F) : IsDecomposition r k (E ∪ F) (B ∪ C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases mem_union.mp hb with hb | hb
    · exact hB.1 b hb
    · exact hC.1 b hb
  · intro e he f hf hne
    rw [image_union] at he hf
    have cross : ∀ e ∈ B.image (fun b => b.powersetCard r),
        ∀ f ∈ C.image (fun b => b.powersetCard r), Disjoint e f := by
      rintro e he f hf
      obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hf
      exact hEF.mono (hB.edges_subset hb) (hC.edges_subset hc)
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hB.2.1 e he f hf hne
    · exact cross e he f hf
    · exact (cross f hf e he).symm
    · exact hC.2.1 e he f hf hne
  · rw [union_biUnion, hB.2.2, hC.2.2]

/-- When block size equals uniformity, each edge is its own block. -/
lemma IsDecomposition.self {r : ℕ} {E : Finset (Finset α)}
    (hE : Pseudorandom.IsUniform E r) : IsDecomposition r r E E := by
  apply IsDecomposition.of_unique_cover hE hE
  · intro b hb e he
    have heq : e = b := eq_of_subset_of_card_le (mem_powersetCard.mp he).1
      (by rw [(mem_powersetCard.mp he).2, hE b hb])
    simpa only [heq] using hb
  · intro e he
    refine ⟨e, ⟨he, Subset.rfl⟩, ?_⟩
    rintro b ⟨hb, heb⟩
    exact (eq_of_subset_of_card_le heb (by rw [hE b hb, hE e he])).symm

lemma IsDecomposition.empty (r k : ℕ) :
    IsDecomposition r k (∅ : Finset (Finset α)) ∅ := by
  constructor
  · simp [Pseudorandom.IsUniform]
  · simp [Pseudorandom.IsMatching]

variable {β : Type*} [DecidableEq β]

/-- Relabel every vertex of a decomposition by an injection. -/
lemma IsDecomposition.map {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) (f : α ↪ β) :
    IsDecomposition r k (E.map (mapEmbedding f).toEmbedding)
      (B.map (mapEmbedding f).toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using h.1 b hbB
  · intro Q hQ T hT hne
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
    obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hT
    obtain ⟨c, hcB, rfl⟩ := mem_map.mp hc
    change Disjoint ((b.map f).powersetCard r) ((c.map f).powersetCard r)
    rw [powersetCard_map, powersetCard_map, disjoint_map]
    apply h.2.1 _ (mem_image_of_mem _ hbB) _ (mem_image_of_mem _ hcB)
    intro heq
    apply hne
    change (b.map f).powersetCard r = (c.map f).powersetCard r
    rw [powersetCard_map, powersetCard_map, heq]
  · rw [← h.2.2]
    ext e
    constructor
    · intro he
      obtain ⟨b, hb, heb⟩ := mem_biUnion.mp he
      obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
      change e ∈ (b.map f).powersetCard r at heb
      rw [powersetCard_map] at heb
      obtain ⟨e, heB, rfl⟩ := mem_map.mp heb
      exact mem_map.mpr ⟨e, mem_biUnion.mpr ⟨b, hbB, heB⟩, rfl⟩
    · intro he
      obtain ⟨e, heE, rfl⟩ := mem_map.mp he
      obtain ⟨b, hb, heb⟩ := mem_biUnion.mp heE
      refine mem_biUnion.mpr ⟨b.map f, mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
      rw [powersetCard_map]
      exact mem_map.mpr ⟨e, heb, rfl⟩

end ExistenceOfDesigns.Uniform
