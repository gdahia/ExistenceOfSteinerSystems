/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum -- shake: keep

/-! # Uniform images of subsets under finite random permutations -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] [Fintype α] in
lemma exists_perm_map_eq_of_card_eq [Finite α] (s t : Finset α) (hst : s.card = t.card) :
    ∃ π : Equiv.Perm α, s.map π.toEmbedding = t := by
  let := Fintype.ofFinite α
  classical
  let e : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simpa using hst)
  let π : Equiv.Perm α := e.extendSubtype
  refine ⟨π, eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact e.extendSubtype_mem x hx
  · rw [card_map, hst]

omit [Fintype α] [DecidableEq α] in
lemma map_perm_trans (s : Finset α) (σ π : Equiv.Perm α) :
    s.map (σ.trans π).toEmbedding = (s.map σ.toEmbedding).map π.toEmbedding := by
  rw [map_map]
  rfl

lemma perm_image_fiber_card_eq (s t t' : Finset α) (htt : t.card = t'.card) :
    ((univ : Finset (Equiv.Perm α)).filter (fun σ => s.map σ.toEmbedding = t)).card =
      ((univ : Finset (Equiv.Perm α)).filter (fun σ => s.map σ.toEmbedding = t')).card := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_map_eq_of_card_eq t t' htt
  have hπback : t'.map π.symm.toEmbedding = t := by
    rw [← hπ, map_map]
    simp
  apply card_bij (fun σ _ => σ.trans π)
  · intro σ hσ
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [map_perm_trans, (mem_filter.mp hσ).2, hπ]
  · intro σ hσ τ hτ hστ
    apply Equiv.ext
    intro x
    exact π.injective (Equiv.congr_fun hστ x)
  · intro τ hτ
    refine ⟨τ.trans π.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [map_perm_trans, (mem_filter.mp hτ).2, hπback]
    · ext x
      simp

/-- Every subset of the given size occurs equally often as a permutation image. -/
lemma perm_image_family_card (s : Finset α) (G : Finset (Finset α))
    (hG : G ⊆ univ.powersetCard s.card) :
    ((univ : Finset (Equiv.Perm α)).filter (fun σ => s.map σ.toEmbedding ∈ G)).card =
      G.card * ((univ : Finset (Equiv.Perm α)).filter
        (fun σ => s.map σ.toEmbedding = s)).card := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _t ∈ G, ((univ : Finset (Equiv.Perm α)).filter
        (fun σ => s.map σ.toEmbedding = s)).card := by
      apply sum_congr rfl
      intro t ht
      exact perm_image_fiber_card_eq s t s (mem_powersetCard.mp (hG ht)).2
    _ = _ := by simp

/-- The image of a fixed subset is uniform over subsets of the same size. -/
theorem perm_image_family_probability (s : Finset α) (G : Finset (Finset α))
    (hG : G ⊆ univ.powersetCard s.card) :
    (((univ : Finset (Equiv.Perm α)).filter
      (fun σ => s.map σ.toEmbedding ∈ G)).card : ℝ) / Fintype.card (Equiv.Perm α) =
        (G.card : ℝ) / (Fintype.card α).choose s.card := by
  classical
  let c := ((univ : Finset (Equiv.Perm α)).filter
    (fun σ => s.map σ.toEmbedding = s)).card
  have hfull : Fintype.card (Equiv.Perm α) = (Fintype.card α).choose s.card * c := by
    have h := perm_image_family_card s (univ.powersetCard s.card) subset_rfl
    have hfilter : (univ : Finset (Equiv.Perm α)).filter
        (fun σ => s.map σ.toEmbedding ∈ univ.powersetCard s.card) = univ := by
      apply filter_eq_self.mpr
      intro σ hσ
      exact mem_powersetCard.mpr ⟨subset_univ _, card_map _⟩
    simpa only [hfilter, card_univ, card_powersetCard] using h
  have hcpos : 0 < c := by
    apply card_pos.mpr
    refine ⟨Equiv.refl α, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
  rw [perm_image_family_card s G hG, hfull]
  push_cast
  exact mul_div_mul_right _ _ hc

lemma perm_preimage_family_probability (s : Finset α) (G : Finset (Finset α))
    (hG : G ⊆ univ.powersetCard s.card) :
    (((univ : Finset (Equiv.Perm α)).filter
      (fun σ => s.map σ.symm.toEmbedding ∈ G)).card : ℝ) /
        Fintype.card (Equiv.Perm α) = (G.card : ℝ) / (Fintype.card α).choose s.card := by
  classical
  have hcard : ((univ : Finset (Equiv.Perm α)).filter
      (fun σ => s.map σ.symm.toEmbedding ∈ G)).card =
      ((univ : Finset (Equiv.Perm α)).filter
        (fun σ => s.map σ.toEmbedding ∈ G)).card := by
    apply card_bij (fun σ _ => σ.symm)
    · intro σ hσ
      simpa only [mem_filter, mem_univ, true_and] using hσ
    · intro σ hσ π hπ heq
      simpa using congrArg Equiv.symm heq
    · intro σ hσ
      exact ⟨σ.symm, by simpa using hσ, by simp⟩
  rw [hcard]
  exact perm_image_family_probability s G hG

omit [Fintype α] [DecidableEq α] in
lemma perm_preimage_subset_iff (s b : Finset α) (σ : Equiv.Perm α) :
    s.map σ.symm.toEmbedding ⊆ b ↔ s ⊆ b.map σ.toEmbedding := by
  classical
  constructor
  · intro h x hx
    have hb := h (mem_map.mpr ⟨x, hx, rfl⟩)
    exact mem_map.mpr ⟨σ.symm x, hb, σ.apply_symm_apply x⟩
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := mem_map.mp (h hy)
    simpa [← hzy] using hz

/-- A fixed set lands inside one of a bounded collection of small patterns
with probability at most the number of candidate subsets divided by all subsets. -/
theorem perm_pattern_probability_le (s : Finset α) (H : Finset (Finset α))
    (C : ℕ) (hC : ∀ b ∈ H, b.card ≤ C) :
    (((univ : Finset (Equiv.Perm α)).filter
      (fun σ => ∃ b ∈ H, s ⊆ b.map σ.toEmbedding)).card : ℝ) /
        Fintype.card (Equiv.Perm α) ≤
      ((H.card * C.choose s.card : ℕ) : ℝ) / (Fintype.card α).choose s.card := by
  classical
  let G := H.biUnion (fun b => b.powersetCard s.card)
  have hG : G ⊆ univ.powersetCard s.card := by
    intro t ht
    obtain ⟨b, hb, ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp ht).2⟩
  have heq : (univ : Finset (Equiv.Perm α)).filter
      (fun σ => ∃ b ∈ H, s ⊆ b.map σ.toEmbedding) =
      univ.filter (fun σ => s.map σ.symm.toEmbedding ∈ G) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, G, mem_biUnion, mem_powersetCard,
      card_map, and_true, perm_preimage_subset_iff]
  rw [heq, perm_preimage_family_probability s G hG]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  calc
    G.card ≤ ∑ b ∈ H, (b.powersetCard s.card).card := card_biUnion_le
    _ ≤ ∑ _b ∈ H, C.choose s.card := by
      apply sum_le_sum
      intro b hb
      rw [card_powersetCard]
      exact Nat.choose_le_choose s.card (hC b hb)
    _ = _ := by simp

end ExistenceOfDesigns.Uniform
