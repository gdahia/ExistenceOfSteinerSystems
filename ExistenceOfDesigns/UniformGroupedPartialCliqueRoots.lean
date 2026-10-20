/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformGroupedPartialCliqueFamily

/-! # Bounds on all piece roots after one grouped embedding round -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]
namespace GroupedPartialCliqueEmbedding
variable {r N T : ℕ} {I : Finset τ} {group : τ → Finset ι}
  {root : τ → Finset α} {roots : ι → Finset α} {Y : Finset α} {F : Finset (Finset α)}
  (E : GroupedPartialCliqueEmbedding r N T I group root roots Y F)

/-- Enlarge each selected root by the fresh vertices assigned to its piece. -/
def enlargedRoots (i : ι) : Finset α :=
  roots i ∪ if i ∈ I.biUnion group then E.pieceFresh i else ∅

omit [DecidableEq τ] in
lemma roots_subset_enlarged (i : ι) : roots i ⊆ E.enlargedRoots i := subset_union_left

omit [DecidableEq τ] in
lemma fresh_subset_enlarged (j : τ) (hj : j ∈ I) (i : ι) (hi : i ∈ group j) :
    E.fresh j ⊆ E.enlargedRoots i := by
  have hi' : i ∈ I.biUnion group := mem_biUnion.mpr ⟨j, hj, hi⟩
  simp only [enlargedRoots, hi', ite_eq_left, E.shared j hj i hi]
  exact subset_union_right

omit [DecidableEq τ] in
lemma enlarged_subset (V : Finset α) (hY : Y ⊆ V) (i : ι) (hi : roots i ⊆ V) :
    E.enlargedRoots i ⊆ V := by
  apply union_subset hi
  split_ifs with h
  · exact E.pieceFresh_subset V hY i h
  · exact empty_subset _

omit [DecidableEq τ] in
lemma enlarged_card (i : ι) : (E.enlargedRoots i).card ≤ (roots i).card + N := by
  unfold enlargedRoots
  split_ifs with h
  · exact (card_union_le _ _).trans (by rw [E.pieceFresh_card i h])
  · simp

omit [DecidableEq τ] in
lemma enlarged_degree_le (J : Finset ι) (D : ℕ)
    (hD : ∀ s, s.card = r - 1 → (J.filter (fun i => s ⊆ roots i)).card ≤ D)
    (s : Finset α) (hs : s.card = r - 1) :
    (J.filter (fun i => s ⊆ E.enlargedRoots i)).card ≤ D + 2 ^ (r - 1) * T := by
  have hsub : J.filter (fun i => s ⊆ E.enlargedRoots i) ⊆ J.filter (fun i => s ⊆ roots i) ∪
      (I.biUnion group).filter (fun i => s ⊆ roots i ∪ E.pieceFresh i) := by
    intro i hi
    obtain ⟨hiJ, hsi⟩ := mem_filter.mp hi
    by_cases hi' : i ∈ I.biUnion group
    · exact mem_union_right _ (mem_filter.mpr ⟨hi', by
        simpa only [enlargedRoots, hi', ite_eq_left] using hsi⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hiJ, by
        simpa [enlargedRoots, hi'] using hsi⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hD s hs) (E.mixed.support_degree_le s hs)))

omit [DecidableEq τ] in
/-- Exact expression of the enlarged root in terms of incident requests. -/
lemma enlarged_eq (i : ι)
    (hgroups : (I : Set τ).Pairwise (fun j l => Disjoint (group j) (group l))) :
    E.enlargedRoots i = roots i ∪ (I.filter (fun j => i ∈ group j)).biUnion E.fresh := by
  classical
  by_cases hi : i ∈ I.biUnion group
  · obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    have hsingle : I.filter (fun l => i ∈ group l) = {j} := by
      ext l
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hl, hil⟩
        by_contra hlj
        exact disjoint_left.mp (hgroups hl hj hlj) hil hij
      · rintro rfl
        exact ⟨hj, hij⟩
    have hi' : i ∈ I.biUnion group := mem_biUnion.mpr ⟨j, hj, hij⟩
    simp [enlargedRoots, hi', hsingle, E.shared j hj i hij]
  · have hempty : I.filter (fun j => i ∈ group j) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro j hj hij
      exact hi (mem_biUnion.mpr ⟨j, hj, hij⟩)
    simp [enlargedRoots, hi, hempty]

end GroupedPartialCliqueEmbedding
end ExistenceOfDesigns.Uniform
