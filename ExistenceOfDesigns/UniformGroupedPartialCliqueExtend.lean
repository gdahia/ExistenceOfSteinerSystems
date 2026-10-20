/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformGroupedPartialCliqueFamily
public import ExistenceOfDesigns.UniformGroupedPartialCliqueLoad

/-! # Extending a grouped partial-clique embedding -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]
namespace GroupedPartialCliqueEmbedding
variable {r N T C : ℕ} {I : Finset τ} {group : τ → Finset ι}
  {root : τ → Finset α} {roots : ι → Finset α} {Y : Finset α} {F : Finset (Finset α)}

/-- Insert one request and its disjoint group of incident pieces. -/
def insert (E : GroupedPartialCliqueEmbedding r N (T + C) I group root roots Y F)
    (j : τ) (hj : j ∉ I) (S : Finset α)
    (hgroup : Disjoint (I.biUnion group) (group j)) (hC : (group j).card ≤ C)
    (hS : S ⊆ Y \ (group j).biUnion roots) (hSN : S.card = N)
    (havoid : Disjoint (partialClique r (root j) S)
      (F ∪ I.biUnion (fun l => partialClique r (root l) (E.fresh l))))
    (hdegree : ∀ J, J.card = r - 1 →
      (((insert j I).biUnion group).filter (fun i => J ⊆ roots i)).card ≤ T + C)
    (hcapacity : ∀ i ∈ group j, ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
      U.Nonempty → J ⊆ roots i → U ⊆ S → mixedDegree (I.biUnion group) roots E.pieceFresh J U < T) :
    GroupedPartialCliqueEmbedding r N (T + C) (insert j I) group root roots Y F := by
  let fresh' := Function.update E.fresh j S
  let pieceFresh' := sharedFresh (group j) E.pieceFresh S
  have hnew : fresh' j = S := by simp [fresh']
  have hold (l : τ) (hl : l ∈ I) : fresh' l = E.fresh l := by
    have hlj : l ≠ j := fun h => hj (h ▸ hl)
    simp [fresh', hlj]
  have hpold (i : ι) (hi : i ∈ I.biUnion group) : pieceFresh' i = E.pieceFresh i := by
    exact ite_eq_right (fun hi' => disjoint_left.mp hgroup hi hi')
  refine ⟨fresh', pieceFresh', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · simpa only [hnew] using hS
    · simpa only [hold l hl] using E.fresh_subset l hl
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hnew ▸ hSN
    · simpa only [hold l hl] using E.fresh_card l hl
  · intro l hl i hi
    rcases mem_insert.mp hl with rfl | hl
    · simp only [pieceFresh', sharedFresh, hi, ite_eq_left, hnew]
    · rw [hpold i (mem_biUnion.mpr ⟨l, hl, hi⟩), hold l hl]
      exact E.shared l hl i hi
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · rw [hnew]
      exact (disjoint_union_right.mp havoid).1
    · rw [hold l hl]
      exact E.avoids l hl
  · intro l hl m hm hlm
    by_cases hlj : l = j
    · subst l
      have hmI := (mem_insert.mp hm).resolve_left (Ne.symm hlm)
      rw [hnew, hold m hmI]
      exact ((disjoint_union_right.mp havoid).2).mono_right
        (subset_biUnion_of_mem (fun l => partialClique r (root l) (E.fresh l)) hmI)
    · have hlI := (mem_insert.mp hl).resolve_left hlj
      by_cases hmj : m = j
      · subst m
        rw [hold l hlI, hnew]
        exact (((disjoint_union_right.mp havoid).2).mono_right
          (subset_biUnion_of_mem (fun l => partialClique r (root l) (E.fresh l)) hlI)).symm
      · have hmI := (mem_insert.mp hm).resolve_left hmj
        rw [hold l hlI, hold m hmI]
        exact E.disjoint hlI hmI hlm
  · have hdeg : ∀ J, J.card = r - 1 →
        ((I.biUnion group ∪ group j).filter (fun i => J ⊆ roots i)).card ≤ T + C := by
      intro J hJ
      simpa only [biUnion_insert, union_comm] using hdegree J hJ
    have hmix := E.mixed.shared_group S hgroup hC hdeg hcapacity
    simpa only [biUnion_insert, union_comm] using hmix

omit [DecidableEq τ] in
lemma used_subset (E : GroupedPartialCliqueEmbedding r N T I group root roots Y F)
    (V : Finset α) (hY : Y ⊆ V) (hroot : ∀ j ∈ I, root j ⊆ V) :
    I.biUnion (fun j => partialClique r (root j) (E.fresh j)) ⊆ V.powersetCard r := by
  intro e he
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp he
  obtain ⟨heV, hecard⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
  exact mem_powersetCard.mpr ⟨heV.trans (union_subset (hroot j hj)
    ((E.fresh_subset j hj).trans (sdiff_subset.trans hY))), hecard⟩

end GroupedPartialCliqueEmbedding
end ExistenceOfDesigns.Uniform
