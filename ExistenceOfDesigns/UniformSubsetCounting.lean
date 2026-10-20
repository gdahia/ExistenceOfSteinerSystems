/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformSparsity

/-! # Lower subset degrees from a bound at one fixed rank

The statements allow repeated supports by indexing them with distinct labels.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma labeled_subset_degree_cover (V : Finset α) (I : Finset ι)
    (root : ι → Finset α) (d : ℕ) (hroot : ∀ i ∈ I, root i ⊆ V)
    (hsize : ∀ i ∈ I, d ≤ (root i).card) (s : Finset α) (hs : s.card ≤ d) :
    I.filter (fun i => s ⊆ root i) ⊆ ((V.powersetCard d).filter (s ⊆ ·)).biUnion
        (fun t => I.filter (fun i => t ⊆ root i)) := by
  intro i hi
  obtain ⟨hi, hsi⟩ := mem_filter.mp hi
  obtain ⟨t, hst, hti, htd⟩ := exists_subsuperset_card_eq hsi hs (hsize i hi)
  exact mem_biUnion.mpr ⟨t,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hti.trans (hroot i hi), htd⟩, hst⟩,
    mem_filter.mpr ⟨hi, hti⟩⟩

omit [DecidableEq ι] in
/-- A lower-rank degree is bounded by the number of extensions times the top-rank bound. -/
lemma labeled_subset_degree_le (V : Finset α) (I : Finset ι)
    (root : ι → Finset α) (d D : ℕ) (hroot : ∀ i ∈ I, root i ⊆ V)
    (hsize : ∀ i ∈ I, d ≤ (root i).card)
    (hD : ∀ t ⊆ V, t.card = d → (I.filter (fun i => t ⊆ root i)).card ≤ D)
    (s : Finset α) (hsV : s ⊆ V) (hs : s.card ≤ d) :
    (I.filter (fun i => s ⊆ root i)).card ≤ (V.card - s.card).choose (d - s.card) * D := by
  classical
  calc
    _ ≤ (((V.powersetCard d).filter (s ⊆ ·)).biUnion
        (fun t => I.filter (fun i => t ⊆ root i))).card :=
      card_le_card (labeled_subset_degree_cover V I root d hroot hsize s hs)
    _ ≤ ∑ t ∈ (V.powersetCard d).filter (s ⊆ ·),
        (I.filter (fun i => t ⊆ root i)).card := card_biUnion_le
    _ ≤ ∑ _t ∈ (V.powersetCard d).filter (s ⊆ ·), D := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_powersetCard.mp (mem_filter.mp ht).1
      exact hD t ht'.1 ht'.2
    _ = _ := by
      rw [sum_const, smul_eq_mul, card_filter_powersetCard_subset s V d hsV hs]

omit [DecidableEq ι] in
lemma labeled_subset_degree_le_real (V : Finset α) (I : Finset ι)
    (root : ι → Finset α) (d : ℕ) (D : ℝ) (hroot : ∀ i ∈ I, root i ⊆ V)
    (hsize : ∀ i ∈ I, d ≤ (root i).card)
    (hD : ∀ t ⊆ V, t.card = d → ((I.filter (fun i => t ⊆ root i)).card : ℝ) ≤ D)
    (s : Finset α) (hsV : s ⊆ V) (hs : s.card ≤ d) :
    ((I.filter (fun i => s ⊆ root i)).card : ℝ) ≤ ((V.card - s.card).choose (d - s.card) : ℝ) *
        D := by
  classical
  have hle := (card_le_card (labeled_subset_degree_cover V I root d hroot hsize s hs)).trans
    card_biUnion_le
  calc
    _ ≤ ∑ t ∈ (V.powersetCard d).filter (s ⊆ ·),
        ((I.filter (fun i => t ⊆ root i)).card : ℝ) := by exact_mod_cast hle
    _ ≤ ∑ _t ∈ (V.powersetCard d).filter (s ⊆ ·), D := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_powersetCard.mp (mem_filter.mp ht).1
      exact hD t ht'.1 ht'.2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_filter_powersetCard_subset s V d hsV hs]

omit [DecidableEq ι] in
/-- A deliberately coarse power bound useful in overlap estimates. -/
lemma labeled_subset_degree_le_pow (V : Finset α) (I : Finset ι)
    (root : ι → Finset α) (d D : ℕ) (hroot : ∀ i ∈ I, root i ⊆ V)
    (hsize : ∀ i ∈ I, d ≤ (root i).card)
    (hD : ∀ t ⊆ V, t.card = d → (I.filter (fun i => t ⊆ root i)).card ≤ D)
    (s : Finset α) (hsV : s ⊆ V) (hs : s.card ≤ d) :
    (I.filter (fun i => s ⊆ root i)).card ≤ V.card ^ (d - s.card) * D := by
  classical
  apply (labeled_subset_degree_le V I root d D hroot hsize hD s hsV hs).trans
  apply Nat.mul_le_mul_right
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

lemma HasCodegreeBound.subsetDegree_le [Fintype α] {r : ℕ} {E : Finset (Finset α)}
    {D : ℝ} (h : HasCodegreeBound r E D) (hE : Pseudorandom.IsUniform E r)
    (s : Finset α) (hs : s.card ≤ r - 1) :
    (subsetDegree E s : ℝ) ≤ ((Fintype.card α - s.card).choose (r - 1 - s.card) : ℝ) * D := by
  simpa only [subsetDegree, card_univ, id_eq] using
    labeled_subset_degree_le_real univ E id (r - 1) D (fun _ _ => subset_univ _)
      (fun e he => by simpa only [id_eq, hE e he] using Nat.sub_le r 1)
      (fun t _ ht => h t ht) s (subset_univ _) hs

end ExistenceOfDesigns.Uniform
