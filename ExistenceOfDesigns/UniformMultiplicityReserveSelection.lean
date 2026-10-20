/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformMultiplicityReserveChoices

/-! # Distinct blocks and exact usage from disjoint reserve resources -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma disjoint_resource_count (f : ι → Finset α)
    (hdisj : ∀ a b, a ≠ b → Disjoint (f a) (f b)) (v : α) :
    (univ.filter (fun a => v ∈ f a)).card = if v ∈ univ.biUnion f then 1 else 0 := by
  classical
  by_cases hv : v ∈ univ.biUnion f
  · rw [ite_eq_left hv]
    obtain ⟨a, _, hva⟩ := mem_biUnion.mp hv
    apply card_eq_one.mpr
    refine ⟨a, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_univ _, hva⟩, ?_⟩⟩
    intro b hb
    by_contra hba
    exact disjoint_left.mp (hdisj b a hba) (mem_filter.mp hb).2 hva
  · rw [ite_eq_right hv]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro a _ hva
    exact hv (mem_biUnion.mpr ⟨a, mem_univ _, hva⟩)

omit [DecidableEq ι] in
/-- Disjoint resources force distinct blocks when each block has at least three
`r`-edges. The roots themselves may repeat or lie in the reserve. -/
theorem reserve_selection_exact_usage (V : Finset α) (r k : ℕ)
    (hchoose : 3 ≤ k.choose r) (R Z : Finset (Finset α))
    (p : ι → Finset α) (f : ι → Finset (Finset α))
    (hf : ∀ a, f a ∈ avoidingReserveChoices V r k R Z (p a))
    (hdisj : ∀ a b, a ≠ b → Disjoint (f a) (f b)) :
    ∃ U B : Finset (Finset α), U ⊆ R ∧ B ⊆ V.powersetCard k ∧ Disjoint B Z ∧
      ∀ e, e.card = r → subsetDegree B e =
        (univ.filter (fun a => p a = e)).card + if e ∈ U then 1 else 0 := by
  classical
  have hf' (a : ι) : f a ∈ cliqueReserveChoices V r k R (p a) := (mem_filter.mp (hf a)).1
  have hbex (a : ι) : ∃ b ∈ V.powersetCard k, b.powersetCard r = insert (p a) (f a) :=
    mem_image.mp (cliqueReserveChoices_insert (hf' a))
  choose b hb hbeq using hbex
  have hnot (a : ι) : p a ∉ f a := cliqueReserveChoices_root_not_mem (hf' a)
  have hsize (a : ι) : (f a).card = k.choose r - 1 := cliqueReserveChoices_size (hf' a)
  have hbcard (a : ι) : (b a).card = k := (mem_powersetCard.mp (hb a)).2
  have hinj : Function.Injective b := by
    intro a c hac
    by_contra hne
    have hsub : f a ∪ f c ⊆ (b a).powersetCard r := by
      apply union_subset
      · rw [hbeq a]
        exact subset_insert _ _
      · rw [hac, hbeq c]
        exact subset_insert _ _
    have hc := card_le_card hsub
    rw [card_union_of_disjoint (hdisj a c hne), hsize a, hsize c,
      card_powersetCard, hbcard a] at hc
    omega
  let U := univ.biUnion f
  let B := univ.image b
  refine ⟨U, B, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, he⟩ := mem_biUnion.mp he
    exact cliqueReserveChoices_subset (hf' a) he
  · intro t ht
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    exact hb a
  · apply disjoint_left.mpr
    intro t ht htZ
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp (hf a)).2 (mem_image.mpr ⟨b a, htZ, hbeq a⟩)
  · intro e he
    have hinc (a : ι) : e ⊆ b a ↔ p a = e ∨ e ∈ f a := by
      have hh : e ⊆ b a ↔ e ∈ (b a).powersetCard r := by simp only [mem_powersetCard, he, and_true]
      rw [hh, hbeq a, mem_insert]
      exact or_congr eq_comm Iff.rfl
    have hfilter : (univ.filter (fun a => e ⊆ b a)) =
        (univ.filter (fun a => p a = e)) ∪ (univ.filter (fun a => e ∈ f a)) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_union, hinc]
    have hfiltersdisj : Disjoint (univ.filter (fun a => p a = e))
        (univ.filter (fun a => e ∈ f a)) := by
      apply disjoint_left.mpr
      intro a ha ha'
      exact hnot a ((mem_filter.mp ha).2.symm ▸ (mem_filter.mp ha').2)
    change (B.filter (e ⊆ ·)).card = _
    dsimp only [B]
    rw [filter_image, card_image_of_injective _ hinj, hfilter,
      card_union_of_disjoint hfiltersdisj, disjoint_resource_count f hdisj e]

end ExistenceOfDesigns.Uniform
