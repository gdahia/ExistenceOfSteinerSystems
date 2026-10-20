/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDivisibility

/-! # Bounds on degrees of codimension-one subsets -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- Every set of `r-1` vertices belongs to at most `D` edges. -/
def HasCodegreeBound (r : ℕ) (E : Finset (Finset α)) (D : ℝ) : Prop :=
  ∀ s : Finset α, s.card = r-1 → (subsetDegree E s : ℝ) ≤ D

lemma subsetDegree_mono {E F : Finset (Finset α)} (h : E ⊆ F) (s : Finset α) :
    subsetDegree E s ≤ subsetDegree F s :=
  card_le_card (filter_subset_filter _ h)

lemma subsetDegree_union_le (E F : Finset (Finset α)) (s : Finset α) :
    subsetDegree (E ∪ F) s ≤ subsetDegree E s + subsetDegree F s := by
  unfold subsetDegree
  rw [filter_union]
  exact card_union_le _ _

lemma HasCodegreeBound.mono {r : ℕ} {E F : Finset (Finset α)} {D : ℝ}
    (h : HasCodegreeBound r F D) (hEF : E ⊆ F) : HasCodegreeBound r E D := by
  intro s hs
  exact (Nat.cast_le.mpr (subsetDegree_mono hEF s)).trans (h s hs)

lemma HasCodegreeBound.mono_bound {r : ℕ} {E : Finset (Finset α)} {D C : ℝ}
    (h : HasCodegreeBound r E D) (hDC : D ≤ C) : HasCodegreeBound r E C :=
  fun s hs => (h s hs).trans hDC

lemma HasCodegreeBound.union {r : ℕ} {E F : Finset (Finset α)} {D C : ℝ}
    (hE : HasCodegreeBound r E D) (hF : HasCodegreeBound r F C) :
    HasCodegreeBound r (E ∪ F) (D+C) := by
  intro s hs
  have h := Nat.cast_le (α := ℝ).mpr (subsetDegree_union_le E F s)
  rw [Nat.cast_add] at h
  exact h.trans (add_le_add (hE s hs) (hF s hs))

end ExistenceOfDesigns.Uniform
