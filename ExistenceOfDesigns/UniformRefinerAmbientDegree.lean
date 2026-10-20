/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module
public import ExistenceOfDesigns.UniformRefinerCliqueBounds
public import ExistenceOfDesigns.UniformRefinerDegree

/-! # Extending incidence estimates from the ambient vertex set -/
@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma labeledSubsetDegree_eq_zero_of_not_subset (p : ι → Finset α) (E : Finset ι)
    (V s : Finset α) (hV : ∀ e ∈ E, p e ⊆ V) (hs : ¬s ⊆ V) :
    labeledSubsetDegree p E s = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro e he hse
  exact hs (hse.trans (hV e he))

omit [DecidableEq ι] in
lemma refinementSubsetDegree_eq_zero_of_not_subset (p : ι → Finset α)
    (H : Finset (Finset ι)) (V s : Finset α)
    (hV : ∀ Q ∈ H, ∀ e ∈ Q, p e ⊆ V) (hs : ¬s ⊆ V) :
    refinementSubsetDegree p H s = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro Q hQ hsQ
  apply hs
  exact hsQ.trans (biUnion_subset.mpr (hV Q hQ))

omit [DecidableEq ι] in
lemma supportMultiplicity_of_real_rank_bound {r : ℕ} (p : ι → Finset α) (E : Finset ι)
    (B : ℝ) (hu : ∀ e ∈ E, (p e).card = r)
    (hB : ∀ s, s.card = r → (labeledSubsetDegree p E s : ℝ) ≤ B) :
    HasSupportMultiplicity p E ⌈B⌉₊ := by
  classical
  intro s
  by_cases hs : s.card = r
  · rw [← labeledSubsetDegree_eq_multiplicity p E hu s hs]
    exact_mod_cast (hB s hs).trans (Nat.le_ceil B)
  · have hz : E.filter (p · = s) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hes
      exact hs (hes ▸ hu e he)
    simp only [hz, card_empty, Nat.zero_le]

end ExistenceOfDesigns.Uniform
