/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformGroupedPartialCliqueRoots

/-! # Partial-clique placements with enlarged supporting roots -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

/-- Fresh sets and working roots for a bounded colored partial-clique placement. -/
structure ColoredPartialCliquePlacement (r N h D : ℕ)
    (V : Finset α) (I : Finset τ) (J : Finset ι)
    (group : τ → Finset ι) (root : τ → Finset α) (roots : ι → Finset α)
    (F : Finset (Finset α)) where
  /-- The fresh vertex set assigned to each component. -/
  fresh : τ → Finset α
  /-- The working root set assigned to each piece. -/
  workingRoots : ι → Finset α
  fresh_subset : ∀ j ∈ I, fresh j ⊆ V
  fresh_card : ∀ j ∈ I, (fresh j).card = N
  root_disjoint : ∀ j ∈ I, Disjoint (root j) (fresh j)
  avoids : ∀ j ∈ I, Disjoint (partialClique r (root j) (fresh j)) F
  disjoint : (I : Set τ).PairwiseDisjoint (fun j => partialClique r (root j) (fresh j))
  degree : ∀ s, s.card = r - 1 →
    subsetDegree (I.biUnion (fun j => partialClique r (root j) (fresh j))) s ≤ D
  roots_subset : ∀ i ∈ J, roots i ⊆ workingRoots i
  shared : ∀ j ∈ I, ∀ i ∈ group j, fresh j ⊆ workingRoots i
  working_subset : ∀ i ∈ J, workingRoots i ⊆ V
  working_card : ∀ i ∈ J, (workingRoots i).card ≤ h
  working_degree : ∀ s, s.card = r - 1 → (J.filter (fun i => s ⊆ workingRoots i)).card ≤ D

namespace ColoredPartialCliquePlacement
variable {r N h D : ℕ} {V : Finset α} {I : Finset τ} {J : Finset ι}
  {group : τ → Finset ι} {root : τ → Finset α} {roots : ι → Finset α}
  {F : Finset (Finset α)}

omit [DecidableEq ι] [DecidableEq τ] in
lemma used_subset (E : ColoredPartialCliquePlacement r N h D V I J group root roots F)
    (hroot : ∀ j ∈ I, root j ⊆ V) :
    I.biUnion (fun j => partialClique r (root j) (E.fresh j)) ⊆ V.powersetCard r := by
  intro e he
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp he
  obtain ⟨hev, hec⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
  exact mem_powersetCard.mpr ⟨hev.trans (union_subset (hroot j hj) (E.fresh_subset j hj)), hec⟩

/-- Combine an old placement with one new color class. -/
def extend (E : ColoredPartialCliquePlacement r N h D V I J group root roots F)
    (A : Finset τ) (T : ℕ) (hIA : Disjoint I A)
    (G : GroupedPartialCliqueEmbedding r N T A group root E.workingRoots V
      (F ∪ I.biUnion (fun j => partialClique r (root j) (E.fresh j))))
    (hgroups : ∀ j ∈ A, (group j).Nonempty ∧ group j ⊆ J)
    (hroot : ∀ j ∈ A, ∀ i ∈ group j, root j ⊆ E.workingRoots i)
    (hr : 0 < r) (B : ℕ)
    (hB : D + (2 ^ (r - 1) * T) * (h + N + 1) ≤ B) :
    ColoredPartialCliquePlacement r N (h + N) B V (I∪A) J group root roots F := by
  let fresh' : τ → Finset α := fun j => if j ∈ A then G.fresh j else E.fresh j
  have hnew (j : τ) (hj : j ∈ A) : fresh' j = G.fresh j := ite_eq_left hj
  have hold (j : τ) (hj : j ∈ I) : fresh' j = E.fresh j :=
    ite_eq_right (fun hjA => disjoint_left.mp hIA hj hjA)
  have hused : (I∪A).biUnion (fun j => partialClique r (root j) (fresh' j)) =
      I.biUnion (fun j => partialClique r (root j) (E.fresh j)) ∪
      A.biUnion (fun j => partialClique r (root j) (G.fresh j)) := by
    rw [union_biUnion]
    congr 1 <;> apply biUnion_congr rfl
    · intro j hj
      rw [hold j hj]
    · intro j hj
      rw [hnew j hj]
  have hgroupJ : A.biUnion group ⊆ J := by
    intro i hi
    obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hi
    exact (hgroups j hj).2 hi
  have hdegreeB : D + (2 ^ (r - 1) * T) * (h + N) ≤ B := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : h + N ≤ h + N + 1)) D).trans hB
  have hrootB : D + 2 ^ (r - 1) * T ≤ B := by
    apply le_trans _ hB
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) D
  refine ⟨fresh', G.enlargedRoots, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · rw [hold j hj]; exact E.fresh_subset j hj
    · rw [hnew j hj]; exact (G.fresh_subset j hj).trans sdiff_subset
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · rw [hold j hj]; exact E.fresh_card j hj
    · rw [hnew j hj]; exact G.fresh_card j hj
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · rw [hold j hj]; exact E.root_disjoint j hj
    · rw [hnew j hj]
      obtain ⟨i, hi⟩ := (hgroups j hj).1
      exact (G.root_disjoint_fresh j hj i hi).mono_left (hroot j hj i hi)
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · rw [hold j hj]; exact E.avoids j hj
    · rw [hnew j hj]; exact (disjoint_union_right.mp (G.avoids j hj)).1
  · intro j hj l hl hjl
    change Disjoint (partialClique r (root j) (fresh' j)) (partialClique r (root l) (fresh' l))
    rcases mem_union.mp hj with hj | hj <;> rcases mem_union.mp hl with hl | hl
    · rw [hold j hj, hold l hl]; exact E.disjoint hj hl hjl
    · rw [hold j hj, hnew l hl]
      exact (((disjoint_union_right.mp (G.avoids l hl)).2).mono_right
        (subset_biUnion_of_mem (fun j => partialClique r (root j) (E.fresh j)) hj)).symm
    · rw [hnew j hj, hold l hl]
      exact ((disjoint_union_right.mp (G.avoids j hj)).2).mono_right
        (subset_biUnion_of_mem (fun j => partialClique r (root j) (E.fresh j)) hl)
    · rw [hnew j hj, hnew l hl]; exact G.disjoint hj hl hjl
  · intro s hs
    rw [hused]
    exact (subsetDegree_union_le _ _ s).trans ((Nat.add_le_add (E.degree s hs)
      (G.partial_degree_le hr h (fun j hj => (hgroups j hj).1) hroot
        (fun i hi => E.working_card i (hgroupJ hi)) s hs)).trans hdegreeB)
  · intro i hi
    exact (E.roots_subset i hi).trans (G.roots_subset_enlarged i)
  · intro j hj i hi
    rcases mem_union.mp hj with hj | hj
    · rw [hold j hj]
      exact (E.shared j hj i hi).trans (G.roots_subset_enlarged i)
    · rw [hnew j hj]
      exact G.fresh_subset_enlarged j hj i hi
  · intro i hi
    exact G.enlarged_subset V Subset.rfl i (E.working_subset i hi)
  · intro i hi
    exact (G.enlarged_card i).trans (Nat.add_le_add_right (E.working_card i hi) N)
  · intro s hs
    exact (G.enlarged_degree_le J D E.working_degree s hs).trans hrootB

end ColoredPartialCliquePlacement
end ExistenceOfDesigns.Uniform
