/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementPartition
public import ExistenceOfDesigns.UniformRefinerPlacementCounting
public import ExistenceOfDesigns.UniformRefinerPlacementMean

/-! # Expected placement load below the maximum old-vertex overlap -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

omit [DecidableEq κ] in
lemma placement_subcritical_mean_le (V Y Z s : Finset α)
    (I : Finset (Finset α)) (E : Finset α → Finset κ)
    (t : Finset α → κ → Finset α) (r i k D : ℕ) (c : ℝ)
    (hi : i < r) (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hsV : s ⊆ V)
    (hs : s.card = r - 1) (hj : (s \ Z).card ≤ i)
    (ha : (s ∩ Y).card < r - i)
    (hI : I ⊆ V.powersetCard i) (hIZ : ∀ S ∈ I, Disjoint S Z)
    (htZ : ∀ S ∈ I, ∀ q ∈ E S, t S q ⊆ Z)
    (htsize : ∀ S ∈ I, ∀ q ∈ E S, r - i - 1 ≤ (t S q).card)
    (hD : ∀ S ∈ I, ∀ U ⊆ V, U.card = r - i - 1 →
      ((E S).filter (fun q => U ⊆ t S q)).card ≤ D)
    (hn : 0 < V.card) (hc : 0 < c) (hW : c * V.card ≤ ((Z \ Y).card : ℝ)) :
    (∑ S ∈ I, (((E S).filter (fun q => s \ (Z \ Y) ⊆ S ∪ t S q)).card : ℝ) *
      (2 * (k : ℝ) / (Z \ Y).card) ^ (s.subtype (· ∈ Z \ Y)).card) ≤
      D * (2 * (k : ℝ) / c) ^ (s.subtype (· ∈ Z \ Y)).card := by
  classical
  let A := s ∩ Y
  let J := s \ Z
  let P := fun S => ((E S).filter (fun q => s \ (Z \ Y) ⊆ S ∪ t S q)).card
  have hexp : r - i - 1 - A.card + (i - J.card) =
      (s.subtype (· ∈ Z \ Y)).card := by
    have := placement_parts_card s Y Z hYZ
    dsimp [A, J]
    omega
  have hcount : ((I.filter (J ⊆ ·)).card : ℝ) ≤ 1 * (V.card : ℝ) ^ (i - J.card) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr
      (placement_center_count_le V I i hI J (sdiff_subset.trans hsV) hj)
  have hpiece (S : Finset α) (hS : S ∈ I.filter (J ⊆ ·)) :
      (P S : ℝ) ≤ (D : ℝ) * (V.card : ℝ) ^ (r - i - 1 - A.card) := by
    have hSI := (mem_filter.mp hS).1
    have hAS : Disjoint A S := (hIZ S hSI).symm.mono_left (inter_subset_right.trans hYZ)
    have hp := placement_compatible_piece_count_le V S A J (E S) (t S)
      (r - i - 1) D (fun q hq => (htZ S hSI q hq).trans hZV)
      (htsize S hSI) (hD S hSI) hAS
      (inter_subset_left.trans hsV) (by dsimp [A]; omega)
    rw [← placement_fixed_part s Y Z] at hp
    exact_mod_cast (hp.trans_eq (Nat.mul_comm _ _))
  have hz (S : Finset α) (hSI : S ∈ I) (hS : S ∉ I.filter (J ⊆ ·)) : P S = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    apply hS
    exact mem_filter.mpr ⟨hSI, placement_center_compatible s Y Z S (E S) (t S)
      (htZ S hSI) ⟨q, hq⟩⟩
  have h := placement_mean_finset_le_scaled_counts I (I.filter (J ⊆ ·))
    (filter_subset _ _) P (V.card : ℝ) (Z \ Y).card c (2 * k) 1 D
    (r - i - 1 - A.card) (i - J.card) (by exact_mod_cast hn) hc (by positivity)
    (by positivity) (by positivity) hW hcount hpiece hz
  simpa only [hexp, one_mul, P] using h

end ExistenceOfDesigns.Uniform
