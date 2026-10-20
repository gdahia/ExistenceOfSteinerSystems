/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformSparsity
public import ExistenceOfDesigns.UniformMultiplicityPackingCounts
public import Mathlib.Data.Fintype.Fin

/-! # Threshold layers for a bounded edge-multiplicity function -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- The total assigned multiplicity of the edges containing `s`. -/
def multiplicityDegree (r : ℕ) (V : Finset α) (m : Finset α → ℕ) (s : Finset α) : ℕ :=
  ∑ e ∈ (V.powersetCard r).filter (s ⊆ ·), m e

/-- Missing multiplicity on an arbitrary ambient edge family. -/
def localMultiplicityDefect (E : Finset (Finset α)) (ℓ : ℕ)
    (m : Finset α → ℕ) (s : Finset α) : ℕ :=
  ∑ e ∈ E.filter (s ⊆ ·), (ℓ - m e)

/-- Layer `i` forbids precisely the edges with multiplicity at most `i`. -/
def multiplicityThresholdLayer (r : ℕ) (V : Finset α) (m : Finset α → ℕ)
    {ℓ : ℕ} (i : Fin ℓ) : Finset (Finset α) :=
  (V.powersetCard r).filter (fun e => m e ≤ i.val)

omit [DecidableEq α] in
lemma multiplicityThresholdLayer_subset (r : ℕ) (V : Finset α) (m : Finset α → ℕ)
    {ℓ : ℕ} (i : Fin ℓ) : multiplicityThresholdLayer r V m i ⊆ V.powersetCard r :=
  filter_subset _ _

/-- An edge is available in exactly its assigned number of layers. -/
lemma card_allowed_multiplicityThresholdLayers (r : ℕ) (V : Finset α)
    (m : Finset α → ℕ) {ℓ : ℕ} {e : Finset α}
    (he : e ∈ V.powersetCard r) (hm : m e ≤ ℓ) :
    ((univ : Finset (Fin ℓ)).filter (fun i => e ∉ multiplicityThresholdLayer r V m i)).card =
      m e := by
  simp only [multiplicityThresholdLayer, mem_filter, he, true_and, not_le]
  exact Fin.card_filter_val_lt.trans (min_eq_right hm)

lemma layerCapacity_multiplicityThresholdLayer (r : ℕ) (V : Finset α)
    (m : Finset α → ℕ) {ℓ : ℕ} {e : Finset α}
    (he : e ∈ V.powersetCard r) (hm : m e ≤ ℓ) :
    layerCapacity univ (multiplicityThresholdLayer r V m (ℓ := ℓ)) e = m e :=
  card_allowed_multiplicityThresholdLayers r V m he hm

/-- The number of forbidden layers equals the missing multiplicity. -/
lemma card_forbidden_multiplicityThresholdLayers (r : ℕ) (V : Finset α)
    (m : Finset α → ℕ) {ℓ : ℕ} {e : Finset α}
    (he : e ∈ V.powersetCard r) (hm : m e ≤ ℓ) :
    ((univ : Finset (Fin ℓ)).filter (fun i => e ∈ multiplicityThresholdLayer r V m i)).card =
      ℓ - m e := by
  have hsum := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin ℓ))) (fun i => e ∈ multiplicityThresholdLayer r V m i)
  rw [card_allowed_multiplicityThresholdLayers r V m he hm, card_univ, Fintype.card_fin] at hsum
  omega

/-- Every forbidden edge consumes at least one unit of multiplicity deficit. -/
lemma subsetDegree_multiplicityThresholdLayer_le (r : ℕ) (V : Finset α)
    (m : Finset α → ℕ) {ℓ : ℕ} (i : Fin ℓ) (s : Finset α) :
    subsetDegree (multiplicityThresholdLayer r V m i) s ≤
      multiplicityDegree r V (fun e => ℓ - m e) s := by
  let E := (multiplicityThresholdLayer r V m i).filter (s ⊆ ·)
  have hE : E ⊆ (V.powersetCard r).filter (s ⊆ ·) := by
    intro e he
    obtain ⟨he, hs⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(multiplicityThresholdLayer_subset r V m i) he, hs⟩
  change E.card ≤ _
  calc
    _ = ∑ _e ∈ E, (1 : ℕ) := card_eq_sum_ones _
    _ ≤ ∑ e ∈ E, (ℓ - m e) := by
      apply sum_le_sum
      intro e he
      have hm : m e ≤ i.val := (mem_filter.mp (mem_filter.mp he).1).2
      have hi := i.isLt
      omega
    _ ≤ ∑ e ∈ (V.powersetCard r).filter (s ⊆ ·), (ℓ - m e) :=
      sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Nat.zero_le _)

/-- A local multiplicity-deficit bound controls every threshold layer. -/
lemma hasCodegreeBound_multiplicityThresholdLayer (r : ℕ) (V : Finset α)
    (m : Finset α → ℕ) {ℓ : ℕ} {D : ℝ}
    (hdeficit : ∀ s, s.card = r - 1 →
      (multiplicityDegree r V (fun e => ℓ - m e) s : ℝ) ≤ D)
    (i : Fin ℓ) : HasCodegreeBound r (multiplicityThresholdLayer r V m i) D := by
  intro s hs
  exact (Nat.cast_le.mpr (subsetDegree_multiplicityThresholdLayer_le r V m i s)).trans
    (hdeficit s hs)

lemma thresholdLayer_codegree_of_localMultiplicityDefect (r : ℕ) (V : Finset α)
    (m : Finset α → ℕ) {ℓ : ℕ} {D : ℝ}
    (hdeficit : ∀ s, s.card = r - 1 →
      (localMultiplicityDefect (V.powersetCard r) ℓ m s : ℝ) ≤ D)
    (i : Fin ℓ) : HasCodegreeBound r (multiplicityThresholdLayer r V m i) D :=
  hasCodegreeBound_multiplicityThresholdLayer r V m hdeficit i

end ExistenceOfDesigns.Uniform
