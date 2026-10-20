/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementBounds
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop

/-! # Permuting a shared pool while fixing all old vertices -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

lemma subset_map_pool_permutation_iff (W s b : Finset α) (π : Equiv.Perm ↥W) :
    s ⊆ b.map (Equiv.Perm.ofSubtype π).toEmbedding ↔
      s \ W ⊆ b ∧
        s.subtype (· ∈ W) ⊆ (b.subtype (· ∈ W)).map π.toEmbedding := by
  have hsymm : (Equiv.Perm.ofSubtype π).symm = Equiv.Perm.ofSubtype π.symm := by
    change (Equiv.Perm.ofSubtype π)⁻¹ = Equiv.Perm.ofSubtype (π⁻¹)
    exact (map_inv Equiv.Perm.ofSubtype π).symm
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨hxs, hxW⟩ := mem_sdiff.mp hx
      have hx := mem_map_equiv.mp (h hxs)
      simpa only [hsymm, Equiv.Perm.ofSubtype_apply_of_not_mem π.symm hxW] using hx
    · intro x hx
      have hx' := mem_map_equiv.mp (h (mem_subtype.mp hx))
      rw [mem_map_equiv, mem_subtype]
      simpa only [hsymm, Equiv.Perm.ofSubtype_apply_coe] using hx'
  · rintro ⟨hleft, hright⟩ x hx
    rw [mem_map_equiv, hsymm]
    by_cases hxW : x ∈ W
    · have hx' := hright (show (⟨x, hxW⟩ : ↥W) ∈ s.subtype (· ∈ W) from
        mem_subtype.mpr hx)
      rw [mem_map_equiv, mem_subtype] at hx'
      simpa only [Equiv.Perm.ofSubtype_apply_of_mem π.symm hxW] using hx'
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem π.symm hxW]
      exact hleft (mem_sdiff.mpr ⟨hx, hxW⟩)

/-- Fresh-vertex patterns of those local pieces compatible with the old vertices. -/
def poolPlacementPatterns (W s : Finset α) (E : Finset κ) (root : κ → Finset α) :
    Finset (Finset ↥W) :=
  (E.filter (fun q => s \ W ⊆ root q)).image (fun q => (root q).subtype (· ∈ W))

omit [DecidableEq κ] in
lemma poolPlacementPatterns_card_le (W s : Finset α) (E : Finset κ)
    (root : κ → Finset α) :
    (poolPlacementPatterns W s E root).card ≤
      (E.filter (fun q => s \ W ⊆ root q)).card := card_image_le

omit [DecidableEq κ] in
lemma poolPlacementPatterns_size (W s : Finset α) (E : Finset κ)
    (root : κ → Finset α) (C : ℕ) (hC : ∀ q ∈ E, (root q).card ≤ C) :
    ∀ b ∈ poolPlacementPatterns W s E root, b.card ≤ C := by
  intro b hb
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
  rw [card_subtype]
  exact (card_filter_le _ _).trans (hC q (mem_filter.mp hq).1)

omit [DecidableEq κ] in
lemma poolPlacementPatterns_hit_iff (W s : Finset α) (E : Finset κ)
    (root : κ → Finset α) (π : Equiv.Perm ↥W) :
    (∃ q ∈ E, s ⊆ (root q).map (Equiv.Perm.ofSubtype π).toEmbedding) ↔
      ∃ b ∈ poolPlacementPatterns W s E root,
        s.subtype (· ∈ W) ⊆ b.map π.toEmbedding := by
  constructor
  · rintro ⟨q, hq, hsub⟩
    obtain ⟨hold, hfresh⟩ := (subset_map_pool_permutation_iff W s (root q) π).mp hsub
    exact ⟨(root q).subtype (· ∈ W),
      mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hold⟩, rfl⟩, hfresh⟩
  · rintro ⟨b, hb, hsub⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
    exact ⟨q, (mem_filter.mp hq).1,
      (subset_map_pool_permutation_iff W s (root q) π).mpr ⟨(mem_filter.mp hq).2, hsub⟩⟩

omit [DecidableEq κ] in
lemma pool_permutation_hit_probability_le (W s : Finset α) (E : Finset κ)
    (root : κ → Finset α) (C : ℕ) (hC : ∀ q ∈ E, (root q).card ≤ C)
    (hW : W.Nonempty) (hs : 2 * (s.subtype (· ∈ W)).card ≤ W.card) :
    (((univ : Finset (Equiv.Perm ↥W)).filter (fun π =>
      ∃ q ∈ E, s ⊆ (root q).map (Equiv.Perm.ofSubtype π).toEmbedding)).card : ℝ) /
        Fintype.card (Equiv.Perm ↥W) ≤
      ((E.filter (fun q => s \ W ⊆ root q)).card : ℝ) *
        (2 * (C : ℝ) / W.card) ^ (s.subtype (· ∈ W)).card := by
  classical
  have heq : (univ : Finset (Equiv.Perm ↥W)).filter (fun π =>
      ∃ q ∈ E, s ⊆ (root q).map (Equiv.Perm.ofSubtype π).toEmbedding) =
      univ.filter (fun π => ∃ b ∈ poolPlacementPatterns W s E root,
        s.subtype (· ∈ W) ⊆ b.map π.toEmbedding) := by
    ext π
    simp only [mem_filter, mem_univ, true_and, poolPlacementPatterns_hit_iff]
  rw [heq]
  have h := perm_pattern_probability_le_power (s.subtype (· ∈ W))
    (poolPlacementPatterns W s E root) C (poolPlacementPatterns_size W s E root C hC)
    (by simpa using card_pos.mpr hW) (by simpa using hs)
  simp only [Fintype.card_coe] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (poolPlacementPatterns_card_le W s E root)) (by positivity))

end ExistenceOfDesigns.Uniform
