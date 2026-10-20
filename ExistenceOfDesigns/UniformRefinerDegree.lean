/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerMultigraph

/-! # Counting subset degrees in finite labeled families -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

/-- A uniform bound on the number of labels with any one support. -/
def HasSupportMultiplicity (p : ι → Finset α) (E : Finset ι) (M : ℕ) : Prop :=
  ∀ e, (E.filter (p · = e)).card ≤ M

lemma HasSupportMultiplicity.union {p : ι → Finset α} {E F : Finset ι} {M N : ℕ}
    (hE : HasSupportMultiplicity p E M) (hF : HasSupportMultiplicity p F N) :
    HasSupportMultiplicity p (E ∪ F) (M + N) := by
  intro e
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (hE e) (hF e))

omit [DecidableEq ι] [DecidableEq κ] in
lemma HasSupportMultiplicity.map_labels {p : ι → Finset α} {E : Finset ι} {M : ℕ}
    (h : HasSupportMultiplicity p E M) (q : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, q (f i) = p i) :
    HasSupportMultiplicity q (E.map f) M := by
  intro e
  rw [filter_map, card_map]
  simpa only [Function.comp_apply, hf] using h e

omit [DecidableEq ι] in
lemma HasSupportMultiplicity.mono_bound {p : ι → Finset α} {E : Finset ι} {M N : ℕ}
    (h : HasSupportMultiplicity p E M) (hMN : M ≤ N) :
    HasSupportMultiplicity p E N := fun e => (h e).trans hMN

/-- Incidence of a vertex subset with the supports of refinement pieces. -/
def refinementSubsetDegree (p : ι → Finset α) (H : Finset (Finset ι))
    (s : Finset α) : ℕ :=
  (H.filter (fun Q => s ⊆ Q.biUnion p)).card

lemma refinementSubsetDegree_union_le (p : ι → Finset α)
    (H J : Finset (Finset ι)) (s : Finset α) :
    refinementSubsetDegree p (H ∪ J) s ≤
      refinementSubsetDegree p H s + refinementSubsetDegree p J s := by
  unfold refinementSubsetDegree
  rw [filter_union]
  exact card_union_le _ _

omit [DecidableEq ι] [DecidableEq κ] in
lemma refinementSubsetDegree_map_labels (p : ι → Finset α) (q : κ → Finset α)
    (f : ι ↪ κ) (hf : ∀ i, q (f i) = p i) (H : Finset (Finset ι))
    (s : Finset α) :
    refinementSubsetDegree q (H.map (mapEmbedding f).toEmbedding) s =
      refinementSubsetDegree p H s := by
  unfold refinementSubsetDegree
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro Q _
  have heq : (Q.map f).biUnion q = Q.biUnion p := by
    ext v
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨i, ⟨j, hj, rfl⟩, hv⟩
      exact ⟨j, hj, by simpa only [hf] using hv⟩
    · rintro ⟨i, hi, hv⟩
      exact ⟨f i, ⟨i, hi, rfl⟩, by simpa only [hf] using hv⟩
  change (s ⊆ (Q.map f).biUnion q) ↔ s ⊆ Q.biUnion p
  rw [heq]

omit [DecidableEq ι] in
lemma labeledSubsetDegree_mono (p : ι → Finset α) {E F : Finset ι}
    (hEF : E ⊆ F) (s : Finset α) : labeledSubsetDegree p E s ≤ labeledSubsetDegree p F s :=
  card_le_card (filter_subset_filter _ hEF)

omit [DecidableEq κ] in
lemma labeledSubsetDegree_biUnion_le (p : ι → Finset α) (I : Finset κ)
    (E : κ → Finset ι) (s : Finset α) :
    labeledSubsetDegree p (I.biUnion E) s ≤ ∑ i ∈ I, labeledSubsetDegree p (E i) s := by
  unfold labeledSubsetDegree
  rw [filter_biUnion]
  exact card_biUnion_le

omit [DecidableEq κ] in
lemma labeledSubsetDegree_biUnion_root_bound (p : ι → Finset α) (I : Finset κ)
    (E : κ → Finset ι) (root : κ → Finset α) (C : ℕ)
    (hcard : ∀ i ∈ I, (E i).card ≤ C)
    (hsupport : ∀ i ∈ I, ∀ a ∈ E i, p a ⊆ root i) (s : Finset α) :
    labeledSubsetDegree p (I.biUnion E) s ≤ C * (I.filter (s ⊆ root ·)).card := by
  apply (labeledSubsetDegree_biUnion_le p I E s).trans
  calc
    (∑ i ∈ I, labeledSubsetDegree p (E i) s) ≤
        ∑ i ∈ I, if s ⊆ root i then C else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases hsi : s ⊆ root i
      · rw [ite_eq_left hsi]
        exact (card_filter_le _ _).trans (hcard i hi)
      · rw [ite_eq_right hsi]
        apply Nat.le_zero.mpr
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro a ha hsa
        exact hsi (hsa.trans (hsupport i hi a ha))
    _ = _ := by rw [← sum_filter]; simp [Nat.mul_comm]

end ExistenceOfDesigns.Uniform
