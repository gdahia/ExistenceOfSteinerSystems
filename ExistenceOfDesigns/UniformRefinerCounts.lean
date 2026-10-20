/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformSubsetCounting
public import ExistenceOfDesigns.UniformRefinerMultigraph

/-! # Finite counts from bounded edge multiplicity -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma labeled_full_degree_le_multiplicity (r μ : ℕ) (p : ι → Finset α)
    (X : Finset ι) (huni : ∀ i ∈ X, (p i).card = r)
    (hμ : ∀ e, (X.filter (p · = e)).card ≤ μ)
    (s : Finset α) (hs : s.card = r) : labeledSubsetDegree p X s ≤ μ := by
  have heq : X.filter (s ⊆ p ·) = X.filter (p · = s) := by
    apply filter_congr
    intro i hi
    constructor
    · intro hsi
      exact (eq_of_subset_of_card_le hsi (by rw [hs, huni i hi])).symm
    · intro his
      rw [his]
  rw [labeledSubsetDegree, heq]
  exact hμ s

omit [DecidableEq ι] in
lemma labeled_card_le_multiplicity (r μ : ℕ) (p : ι → Finset α)
    (X : Finset ι) (S : Finset α)
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard r)
    (hμ : ∀ e, (X.filter (p · = e)).card ≤ μ) :
    X.card ≤ S.card.choose r * μ := by
  classical
  have h := labeled_subset_degree_le S X p r μ
    (fun i hi => (mem_powersetCard.mp (hs i hi)).1)
    (fun i hi => (mem_powersetCard.mp (hs i hi)).2.ge)
    (fun t _ ht => labeled_full_degree_le_multiplicity r μ p X
      (fun i hi => (mem_powersetCard.mp (hs i hi)).2) hμ t ht)
    ∅ (empty_subset _) (by simp)
  simpa using h

omit [DecidableEq ι] in
lemma labeled_codegree_le_multiplicity (r μ : ℕ) (hr : 0 < r)
    (p : ι → Finset α) (X : Finset ι) (S : Finset α)
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard r)
    (hμ : ∀ e, (X.filter (p · = e)).card ≤ μ)
    (s : Finset α) (hsc : s.card = r - 1) :
    labeledSubsetDegree p X s ≤ S.card * μ := by
  classical
  by_cases hsS : s ⊆ S
  · have h := labeled_subset_degree_le S X p r μ
      (fun i hi => (mem_powersetCard.mp (hs i hi)).1)
      (fun i hi => (mem_powersetCard.mp (hs i hi)).2.ge)
      (fun t _ ht => labeled_full_degree_le_multiplicity r μ p X
        (fun i hi => (mem_powersetCard.mp (hs i hi)).2) hμ t ht)
      s hsS (by omega)
    have heq : r - s.card = 1 := by omega
    rw [heq, Nat.choose_one_right] at h
    exact h.trans (Nat.mul_le_mul_right μ (Nat.sub_le _ _))
  · have hz : X.filter (s ⊆ p ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi hsi
      exact hsS (hsi.trans (mem_powersetCard.mp (hs i hi)).1)
    simp only [labeledSubsetDegree, hz, card_empty, zero_le]

end ExistenceOfDesigns.Uniform
