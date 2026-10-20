/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialClique

/-! # Mixed-load invariants under a shared-fresh-set update -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Replace the fresh sets of the selected indices by one shared set. -/
def sharedFresh (A : Finset ι) (fresh : ι → Finset α) (S : Finset α) (i : ι) : Finset α :=
  if i ∈ A then S else fresh i

omit [DecidableEq ι] in
lemma mixedDegree_congr_fresh (I : Finset ι) (roots fresh fresh' : ι → Finset α)
    (h : ∀ i ∈ I, fresh' i = fresh i) (J U : Finset α) :
    mixedDegree I roots fresh' J U = mixedDegree I roots fresh J U := by
  unfold mixedDegree
  congr 1
  apply filter_congr
  intro i hi
  rw [h i hi]

lemma mixedDegree_union_le (I A : Finset ι) (roots fresh : ι → Finset α) (J U : Finset α) :
    mixedDegree (I ∪ A) roots fresh J U ≤ mixedDegree I roots fresh J U + mixedDegree A roots
        fresh J U := by
  unfold mixedDegree
  rw [filter_union]
  exact card_union_le _ _

lemma mixedDegree_sharedFresh_old (I A : Finset ι) (roots fresh : ι → Finset α)
    (S : Finset α) (hIA : Disjoint I A) (J U : Finset α) :
    mixedDegree I roots (sharedFresh A fresh S) J U = mixedDegree I roots fresh J U := by
  apply mixedDegree_congr_fresh
  intro i hi
  exact ite_eq_right (fun hiA => disjoint_left.mp hIA hi hiA)

lemma mixedDegree_sharedFresh_new (A : Finset ι) (roots fresh : ι → Finset α)
    (S J U : Finset α) :
    mixedDegree A roots (sharedFresh A fresh S) J U =
      (A.filter (fun i => J ⊆ roots i ∧ U ⊆ S)).card := by
  unfold mixedDegree
  congr 1
  apply filter_congr
  intro i hi
  simp only [sharedFresh, hi, ite_eq_left]

/-- Avoiding capacity `T` at each root permits an insertion of at most `C`
pieces while preserving capacity `T+C`. -/
theorem HasMixedDegreeBound.shared_group {r T C : ℕ} {I A : Finset ι}
    {roots fresh : ι → Finset α} (S : Finset α)
    (h : HasMixedDegreeBound r I roots fresh (T + C))
    (hIA : Disjoint I A) (hA : A.card ≤ C)
    (hrootdegree : ∀ J, J.card = r - 1 →
      ((I ∪ A).filter (fun i => J ⊆ roots i)).card ≤ T + C)
    (havoid : ∀ i ∈ A, ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
      U.Nonempty → J ⊆ roots i → U ⊆ S → mixedDegree I roots fresh J U < T) :
    HasMixedDegreeBound r (I ∪ A) roots (sharedFresh A fresh S) (T + C) := by
  intro J U hJU hcard
  by_cases hU : U = ∅
  · subst U
    simpa only [mixedDegree, empty_subset, and_true] using hrootdegree J (by simpa using hcard)
  · have hUne := nonempty_iff_ne_empty.mpr hU
    have hsum := mixedDegree_union_le I A roots (sharedFresh A fresh S) J U
    rw [mixedDegree_sharedFresh_old I A roots fresh S hIA,
      mixedDegree_sharedFresh_new] at hsum
    by_cases hex : ∃ i ∈ A, J ⊆ roots i ∧ U ⊆ S
    · obtain ⟨i, hi, hJi, hUS⟩ := hex
      have hprev := havoid i hi J U hJU hcard hUne hJi hUS
      have hnew := (card_le_card (filter_subset (fun i => J ⊆ roots i ∧ U ⊆ S) A)).trans hA
      omega
    · have hempty : A.filter (fun i => J ⊆ roots i ∧ U ⊆ S) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hex ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
      rw [hempty, card_empty, add_zero] at hsum
      exact hsum.trans (h J U hJU hcard)

end ExistenceOfDesigns.Uniform
