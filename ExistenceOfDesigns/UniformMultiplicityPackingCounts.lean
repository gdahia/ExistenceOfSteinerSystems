/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module
public import ExistenceOfDesigns.UniformDecomposition
public import ExistenceOfDesigns.UniformSparsity
public import ExistenceOfDesigns.UniformRefinerMultigraph

/-! # Edge capacities and local deficits of unions of distinct packing layers -/
@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- The number of layers in which an edge is available. -/
def layerCapacity (I : Finset ι) (F : ι → Finset (Finset α)) (e : Finset α) : ℕ :=
  (I.filter (fun i => e ∉ F i)).card

/-- The unused edge multiplicity incident to a fixed test set. -/
def localPackingDeficit (E : Finset (Finset α)) (m : Finset α → ℕ)
    (B : Finset (Finset α)) (s : Finset α) : ℕ :=
  ∑ e ∈ E.filter (s ⊆ ·), (m e - subsetDegree B e)

lemma IsDecomposition.block_degree {r k : ℕ} {P B : Finset (Finset α)}
    (h : IsDecomposition r k P B) (hr : 0 < r) (hrk : r ≤ k)
    (e : Finset α) (he : e.card = r) :
    subsetDegree B e = if e ∈ P then 1 else 0 := by
  classical
  by_cases hep : e ∈ P
  · rw [if_pos hep]
    obtain ⟨b, ⟨hb, heb⟩, hunique⟩ := h.existsUnique_block hr hrk hep
    apply card_eq_one.mpr
    refine ⟨b, ?_⟩
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨mem_filter.mpr ⟨hb, heb⟩, fun c hc => hunique c (mem_filter.mp hc)⟩
  · rw [if_neg hep]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro b hb heb
    exact hep (h.edges_subset hb (mem_powersetCard.mpr ⟨heb, he⟩))

lemma IsDecomposition.block_degree_le_one {r k : ℕ} {P B : Finset (Finset α)}
    (h : IsDecomposition r k P B) (hr : 0 < r) (hrk : r ≤ k)
    (e : Finset α) (he : e.card = r) : subsetDegree B e ≤ 1 := by
  rw [h.block_degree hr hrk e he]
  split_ifs <;> omega

omit [DecidableEq ι] in
lemma layered_packing_edge_usage {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (I : Finset ι) (P B : ι → Finset (Finset α))
    (hdec : ∀ i ∈ I, IsDecomposition r k (P i) (B i))
    (hdis : (I : Set ι).PairwiseDisjoint B) (e : Finset α) (he : e.card = r) :
    subsetDegree (I.biUnion B) e = (I.filter (fun i => e ∈ P i)).card := by
  classical
  rw [subsetDegree_biUnion_eq I B hdis e]
  calc
    _ = ∑ i ∈ I, if e ∈ P i then 1 else 0 :=
      sum_congr rfl (fun i hi => (hdec i hi).block_degree hr hrk e he)
    _ = _ := by simp

omit [DecidableEq ι] in
lemma layered_packing_usage_le_capacity {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (I : Finset ι) (E : Finset (Finset α)) (F P B : ι → Finset (Finset α))
    (hsub : ∀ i ∈ I, P i ⊆ E \ F i)
    (hdec : ∀ i ∈ I, IsDecomposition r k (P i) (B i))
    (hdis : (I : Set ι).PairwiseDisjoint B) (e : Finset α) (he : e.card = r) :
    subsetDegree (I.biUnion B) e ≤ layerCapacity I F e := by
  rw [layered_packing_edge_usage hr hrk I P B hdec hdis e he]
  apply card_le_card
  intro i hi
  obtain ⟨hi, hep⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, (mem_sdiff.mp (hsub i hi hep)).2⟩

lemma layered_packing_edge_deficit {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (I : Finset ι) (E : Finset (Finset α)) (F P B : ι → Finset (Finset α))
    (hsub : ∀ i ∈ I, P i ⊆ E \ F i)
    (hdec : ∀ i ∈ I, IsDecomposition r k (P i) (B i))
    (hdis : (I : Set ι).PairwiseDisjoint B) (e : Finset α) (he : e.card = r) (heE : e ∈ E) :
    layerCapacity I F e - subsetDegree (I.biUnion B) e = 
      (I.filter (fun i => e ∈ (E \ F i) \ P i)).card := by
  classical
  rw [layered_packing_edge_usage hr hrk I P B hdec hdis e he]
  have hsub' : I.filter (fun i => e ∈ P i) ⊆ I.filter (fun i => e ∉ F i) := by
    intro i hi
    obtain ⟨hi, hep⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, (mem_sdiff.mp (hsub i hi hep)).2⟩
  have heq : (I.filter (fun i => e ∉ F i)) \ (I.filter (fun i => e ∈ P i)) = 
      I.filter (fun i => e ∈ (E \ F i) \ P i) := by
    ext i
    simp only [mem_sdiff, mem_filter, heE, true_and]
    tauto
  rw [← heq, card_sdiff_of_subset hsub']
  rfl

lemma layered_packing_local_deficit {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (I : Finset ι) (E : Finset (Finset α)) (F P B : ι → Finset (Finset α))
    (hE : Pseudorandom.IsUniform E r)
    (hsub : ∀ i ∈ I, P i ⊆ E \ F i)
    (hdec : ∀ i ∈ I, IsDecomposition r k (P i) (B i))
    (hdis : (I : Set ι).PairwiseDisjoint B) (s : Finset α) :
    localPackingDeficit E (layerCapacity I F) (I.biUnion B) s = 
      ∑ i ∈ I, subsetDegree ((E \ F i) \ P i) s := by
  classical
  unfold localPackingDeficit
  calc
    _ = ∑ e ∈ E.filter (s ⊆ ·), (I.filter (fun i => e ∈ (E \ F i) \ P i)).card := by
      apply sum_congr rfl
      intro e he
      exact layered_packing_edge_deficit hr hrk I E F P B hsub hdec hdis e
        (hE e (mem_filter.mp he).1) (mem_filter.mp he).1
    _ = ∑ e ∈ E.filter (s ⊆ ·), ∑ i ∈ I, if e ∈ (E \ F i) \ P i then 1 else 0 := by simp
    _ = ∑ i ∈ I, ∑ e ∈ E.filter (s ⊆ ·), if e ∈ (E \ F i) \ P i then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [sum_boole]
      unfold subsetDegree
      apply congrArg Finset.card
      ext e
      simp only [mem_filter, mem_sdiff]
      tauto

end ExistenceOfDesigns.Uniform
