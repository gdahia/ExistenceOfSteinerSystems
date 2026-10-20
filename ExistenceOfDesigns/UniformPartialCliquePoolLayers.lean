/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliquePoolExistence
public import ExistenceOfDesigns.UniformRootLayering

/-! # Combining sparse layers of partial clique embeddings -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma layered_partialClique_incidence {r q : ℕ} (I : Finset ι) (root : ι → Finset α)
    (color : ι → Fin q) (fresh : Fin q → ι → Finset α)
    (hdisj : ∀ a, ((I.filter (color · = a)) : Set ι).Pairwise (fun i j =>
      Disjoint (partialClique r (root i) (fresh a i)) (partialClique r (root j) (fresh a j))))
    (e : Finset α) :
    (I.filter (fun i => e ∈ partialClique r (root i) (fresh (color i) i))).card ≤ q := by
  let J := I.filter (fun i => e ∈ partialClique r (root i) (fresh (color i) i))
  have hinj : Set.InjOn color J := by
    intro i hi j hj hij
    by_contra hne
    obtain ⟨hi, hei⟩ := mem_filter.mp hi
    obtain ⟨hj, hej⟩ := mem_filter.mp hj
    have hd := hdisj (color i) (mem_filter.mpr ⟨hi, rfl⟩)
      (mem_filter.mpr ⟨hj, hij.symm⟩) hne
    rw [← hij] at hej
    exact disjoint_left.mp hd hei hej
  calc
    _ = (J.image color).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin q) := card_le_univ _
    _ = q := Fintype.card_fin q

omit [DecidableEq ι] in
lemma layered_partialClique_degree {r q T : ℕ} (I : Finset ι) (root : ι → Finset α)
    (color : ι → Fin q) (fresh : Fin q → ι → Finset α)
    (hdegree : ∀ a s, s.card = r - 1 →
      subsetDegree ((I.filter (color · = a)).biUnion
        (fun i => partialClique r (root i) (fresh a i))) s ≤ T)
    (s : Finset α) (hs : s.card = r - 1) :
    subsetDegree (I.biUnion (fun i => partialClique r (root i) (fresh (color i) i))) s ≤ q*T := by
  have hsub : I.biUnion (fun i => partialClique r (root i) (fresh (color i) i)) ⊆
      univ.biUnion (fun a : Fin q => (I.filter (color · = a)).biUnion
        (fun i => partialClique r (root i) (fresh a i))) := by
    intro e he
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨color i, mem_univ _, mem_biUnion.mpr
      ⟨i, mem_filter.mpr ⟨hi, rfl⟩, he⟩⟩
  calc
    _ ≤ _ := subsetDegree_mono hsub s
    _ ≤ ∑ a : Fin q, subsetDegree ((I.filter (color · = a)).biUnion
      (fun i => partialClique r (root i) (fresh a i))) s := subsetDegree_biUnion_le _ _ _
    _ ≤ ∑ _a : Fin q, T := sum_le_sum (fun a _ => hdegree a s hs)
    _ = _ := by simp

end ExistenceOfDesigns.Uniform
