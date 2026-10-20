/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerColoring
public import ExistenceOfDesigns.UniformRefinerSimpleReduction

/-! # Minimal piece roots and the groups used in colored replacement -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- The original piece vertices together with fresh vertices of its reserve labels. -/
def replacementPieceRoot (p fresh : ι → Finset α) (R Q : Finset ι) : Finset α :=
  Q.biUnion p ∪ (Q ∩ R).biUnion fresh

lemma replacementPieceRoot_card_le {r N C : ℕ}
    (p fresh : ι → Finset α) (R Q : Finset ι)
    (hp : ∀ i ∈ Q, (p i).card ≤ r)
    (hf : ∀ i ∈ Q ∩ R, (fresh i).card ≤ N) (hQ : Q.card ≤ C) :
    (replacementPieceRoot p fresh R Q).card ≤ C * (r + N) := by
  have h1 : (Q.biUnion p).card ≤ Q.card * r :=
    card_biUnion_le.trans (by simpa using sum_le_sum hp)
  have h2 : ((Q ∩ R).biUnion fresh).card ≤ (Q ∩ R).card * N :=
    card_biUnion_le.trans (by simpa using sum_le_sum hf)
  have hi : (Q ∩ R).card ≤ Q.card := card_le_card inter_subset_left
  have hh := card_union_le (Q.biUnion p) ((Q ∩ R).biUnion fresh)
  change _ ≤ _ at hh
  unfold replacementPieceRoot
  nlinarith [Nat.mul_le_mul_right r hQ, Nat.mul_le_mul_right N (hi.trans hQ)]

lemma replacementPieceRoot_subset {p fresh : ι → Finset α} {R Q : Finset ι} {W : Finset α}
    (hp : ∀ i ∈ Q, p i ⊆ W) (hf : ∀ i ∈ Q, i ∈ R → fresh i ⊆ W) :
    replacementPieceRoot p fresh R Q ⊆ W :=
  union_subset (biUnion_subset.mpr hp)
    (biUnion_subset.mpr (fun i hi => hf i (mem_inter.mp hi).1 (mem_inter.mp hi).2))

omit [DecidableEq ι] in
lemma original_piece_root_card_le {r C : ℕ} (p : ι → Finset α) (Q : Finset ι)
    (hp : ∀ i ∈ Q, (p i).card = r) (hQ : Q.card ≤ C) :
    (Q.biUnion p).card ≤ C * r := by
  apply card_biUnion_le.trans
  calc
    ∑ i ∈ Q, (p i).card = Q.card * r := by simp [sum_congr rfl (fun i hi => hp i hi)]
    _ ≤ _ := Nat.mul_le_mul_right r hQ

omit [DecidableEq ι] in
lemma original_piece_root_card_ge {r : ℕ} (p : ι → Finset α) (Q : Finset ι)
    (hp : ∀ i ∈ Q, (p i).card = r) (hQ : Q.Nonempty) :
    r ≤ (Q.biUnion p).card := by
  obtain ⟨i, hi⟩ := hQ
  rw [← hp i hi]
  exact card_le_card (subset_biUnion_of_mem p hi)

lemma same_color_piece_groups_disjoint {q : ℕ} (R : Finset ι) (H : Finset (Finset ι))
    (color : ι → Fin q)
    (hc : ∀ Q ∈ H, ∀ a, (R.filter (fun i => i ∈ Q ∧ color i = a)).card ≤ 1)
    {i j : ι} (hi : i ∈ R) (hj : j ∈ R) (hij : i ≠ j) (hcolor : color i = color j) :
    Disjoint (H.filter (i ∈ ·)) (H.filter (j ∈ ·)) := by
  apply disjoint_left.mpr
  intro Q hQi hQj
  obtain ⟨hQH, hiQ⟩ := mem_filter.mp hQi
  have hjQ := (mem_filter.mp hQj).2
  have hcard := hc Q hQH (color i)
  have hi' : i ∈ R.filter (fun l => l ∈ Q ∧ color l = color i) :=
    mem_filter.mpr ⟨hi, hiQ, rfl⟩
  have hj' : j ∈ R.filter (fun l => l ∈ Q ∧ color l = color i) :=
    mem_filter.mpr ⟨hj, hjQ, hcolor.symm⟩
  exact hij ((card_le_one.mp hcard) i hi' j hj')

omit [DecidableEq ι] in
lemma subsetDegree_image_le_labeled (p : ι → Finset α) (X : Finset ι) (s : Finset α) :
    subsetDegree (X.image p) s ≤ labeledSubsetDegree p X s := by
  unfold subsetDegree labeledSubsetDegree
  rw [filter_image]
  exact card_image_le

/-- Empty pieces cannot contain a positive-rank test set. Thus discarding them
before placement loses no top-codegree information when `r ≥ 2`. -/
lemma replacement_root_degree_le {r D : ℕ} (hr : 2 ≤ r)
    (p fresh : ι → Finset α) (R : Finset ι) (H : Finset (Finset ι))
    (W : Finset ι → Finset α)
    (hp : ∀ Q ∈ H.erase ∅, ∀ i ∈ Q, p i ⊆ W Q)
    (hf : ∀ Q ∈ H.erase ∅, ∀ i ∈ Q, i ∈ R → fresh i ⊆ W Q)
    (hD : ∀ s, s.card = r - 1 →
      ((H.erase ∅).filter (fun Q => s ⊆ W Q)).card ≤ D) :
    ∀ s, s.card = r - 1 →
      (H.filter (fun Q => s ⊆ replacementPieceRoot p fresh R Q)).card ≤ D := by
  intro s hs
  apply (card_le_card (show H.filter (fun Q => s ⊆ replacementPieceRoot p fresh R Q) ⊆
      (H.erase ∅).filter (fun Q => s ⊆ W Q) from ?_)).trans (hD s hs)
  intro Q hQ
  obtain ⟨hQH, hsQ⟩ := mem_filter.mp hQ
  have hne : Q ≠ ∅ := by
    intro hzero
    subst Q
    have hs0 : s ⊆ ∅ := by simpa [replacementPieceRoot] using hsQ
    have := card_le_card hs0
    simp only [card_empty] at this
    omega
  have hQ' : Q ∈ H.erase ∅ := mem_erase.mpr ⟨hne, hQH⟩
  exact mem_filter.mpr ⟨hQ', hsQ.trans (replacementPieceRoot_subset (hp Q hQ') (hf Q hQ'))⟩

end ExistenceOfDesigns.Uniform
