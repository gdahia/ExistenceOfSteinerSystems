/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module
public import ExistenceOfDesigns.UniformMultiplicityPackingCounts
public import ExistenceOfDesigns.UniformSparsity

/-! # Sequential packing layers with pairwise distinct blocks -/
@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma exists_disjoint_layer_packings (r k C : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (I : Finset ι) (E Z : Finset (Finset α)) (F : ι → Finset (Finset α))
    (δ : ι → ℝ)
    (hZ : ∀ e, e.card = r → subsetDegree Z e ≤ C)
    (oracle : ∀ i ∈ I, ∀ Z' : Finset (Finset α),
      (∀ e, e.card = r → subsetDegree Z' e ≤ C + I.card) →
      ∃ P B, P ⊆ E \ F i ∧ IsDecomposition r k P B ∧ Disjoint B Z' ∧
        HasCodegreeBound r ((E \ F i) \ P) (δ i)) :
    ∃ P B : ι → Finset (Finset α),
      (∀ i ∈ I, P i ⊆ E \ F i ∧ IsDecomposition r k (P i) (B i) ∧
        Disjoint (B i) Z ∧ HasCodegreeBound r ((E \ F i) \ P i) (δ i)) ∧
      (I : Set ι).PairwiseDisjoint B := by
  classical
  have aux : ∀ J : Finset ι, J ⊆ I →
      ∃ P B : ι → Finset (Finset α),
        (∀ i ∈ J, P i ⊆ E \ F i ∧ IsDecomposition r k (P i) (B i) ∧
          Disjoint (B i) Z ∧ HasCodegreeBound r ((E \ F i) \ P i) (δ i)) ∧
        (J : Set ι).PairwiseDisjoint B := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ∅, fun _ => ∅, by simp, by simp⟩
    | @insert j J hj ih =>
      intro hJI
      obtain ⟨P, B, hPB, hdis⟩ := ih ((subset_insert j J).trans hJI)
      let Z' := Z ∪ J.biUnion B
      have hZj : ∀ e, e.card = r → subsetDegree Z' e ≤ C + I.card := by
        intro e he
        apply (subsetDegree_union_le _ _ e).trans
        rw [subsetDegree_biUnion_eq J B hdis e]
        have hsum : (∑ i ∈ J, subsetDegree (B i) e) ≤ J.card := by
          calc
            _ ≤ ∑ i ∈ J, 1 := sum_le_sum (fun i hi =>
              ((hPB i hi).2.1).block_degree_le_one hr hrk e he)
            _ = _ := by simp
        exact Nat.add_le_add (hZ e he) (hsum.trans (card_le_card ((subset_insert j J).trans hJI)))
      obtain ⟨Pj, Bj, hPj, hdecj, hBj, herrj⟩ := oracle j (hJI (mem_insert_self _ _)) Z' hZj
      let P' := Function.update P j Pj
      let B' := Function.update B j Bj
      have hPold (i : ι) (hi : i ∈ J) : P' i = P i := Function.update_of_ne
        (ne_of_mem_of_not_mem hi hj) _ _
      have hBold (i : ι) (hi : i ∈ J) : B' i = B i := Function.update_of_ne
        (ne_of_mem_of_not_mem hi hj) _ _
      have hPnew : P' j = Pj := Function.update_self _ _ _
      have hBnew : B' j = Bj := Function.update_self _ _ _
      refine ⟨P', B', ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rw [hPnew, hBnew]
          exact ⟨hPj, hdecj, (disjoint_union_right.mp hBj).1, herrj⟩
        · rw [hPold i hi, hBold i hi]
          exact hPB i hi
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        constructor
        · intro a ha b hb hab
          change Disjoint (B' a) (B' b)
          rw [hBold a ha, hBold b hb]
          exact hdis ha hb hab
        · intro i hi _
          rw [hBnew, hBold i hi]
          exact ((disjoint_union_right.mp hBj).2).mono_right (subset_biUnion_of_mem B hi)
  exact aux I Subset.rfl

omit [DecidableEq ι] in
lemma layered_packing_union_properties {r k : ℕ}
    (I : Finset ι) (E Z : Finset (Finset α)) (F P B : ι → Finset (Finset α))
    (hPB : ∀ i ∈ I, P i ⊆ E \ F i ∧ IsDecomposition r k (P i) (B i) ∧ Disjoint (B i) Z) :
    Pseudorandom.IsUniform (I.biUnion B) k ∧ Disjoint (I.biUnion B) Z := by
  constructor
  · intro b hb
    obtain ⟨i, hi, hb⟩ := mem_biUnion.mp hb
    exact (hPB i hi).2.1.1 b hb
  · apply disjoint_left.mpr
    intro b hb hbZ
    obtain ⟨i, hi, hb⟩ := mem_biUnion.mp hb
    exact disjoint_left.mp (hPB i hi).2.2 hb hbZ

omit [DecidableEq ι] in
lemma layered_packing_local_deficit_le {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (I : Finset ι) (E : Finset (Finset α)) (F P B : ι → Finset (Finset α)) (δ : ι → ℝ)
    (hE : Pseudorandom.IsUniform E r)
    (hsub : ∀ i ∈ I, P i ⊆ E \ F i)
    (hdec : ∀ i ∈ I, IsDecomposition r k (P i) (B i))
    (hdis : (I : Set ι).PairwiseDisjoint B)
    (herr : ∀ i ∈ I, HasCodegreeBound r ((E \ F i) \ P i) (δ i)) :
    ∀ s, s.card = r - 1 → (localPackingDeficit E (layerCapacity I F) (I.biUnion B) s : ℝ) ≤ ∑ i
      ∈ I, δ i := by
  classical
  intro s hs
  rw [layered_packing_local_deficit hr hrk I E F P B hE hsub hdec hdis s]
  push_cast
  exact sum_le_sum (fun i hi => herr i hi s hs)

end ExistenceOfDesigns.Uniform
