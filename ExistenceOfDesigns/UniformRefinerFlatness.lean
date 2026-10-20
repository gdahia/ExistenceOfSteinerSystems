/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLink

/-! # Flatness and the disjoint link inputs in a refinement phase -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Every edge has at most `i` vertices outside the specified pool. -/
def IsFlat (p : ι → Finset α) (X : Finset ι) (Y : Finset α) (i : ℕ) : Prop :=
  ∀ e ∈ X, (p e \ Y).card ≤ i

omit [DecidableEq ι] in
lemma IsFlat.mono_pool {p : ι → Finset α} {X : Finset ι} {Y Z : Finset α}
    {i : ℕ} (h : IsFlat p X Y i) (hYZ : Y ⊆ Z) : IsFlat p X Z i := by
  intro e he
  exact (card_le_card (by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun hvY => (mem_sdiff.mp hv).2 (hYZ hvY)⟩ : p e \
      Z ⊆ p e \ Y)).trans (h e he)

omit [DecidableEq ι] in
lemma flat_link_outside_eq {p : ι → Finset α} {X : Finset ι} {Y S : Finset α}
    {i : ℕ} (h : IsFlat p X Y i) (hS : S.card = i) (hSY : Disjoint S Y)
    {e : ι} (he : e ∈ labeledLinkEdges p X S) : p e \ Y = S := by
  obtain ⟨heX, hSe⟩ := mem_filter.mp he
  have hsub : S ⊆ p e \ Y := by
    intro v hv
    exact mem_sdiff.mpr ⟨hSe hv, fun hvY => disjoint_left.mp hSY hv hvY⟩
  exact (eq_of_subset_of_card_le hsub (by rw [hS]; exact h e heX)).symm

omit [DecidableEq ι] in
lemma flat_links_disjoint {p : ι → Finset α} {X : Finset ι} {Y S T : Finset α}
    {i : ℕ} (h : IsFlat p X Y i) (hS : S.card = i) (hT : T.card = i)
    (hSY : Disjoint S Y) (hTY : Disjoint T Y) (hne : S ≠ T) :
    Disjoint (labeledLinkEdges p X S) (labeledLinkEdges p X T) := by
  apply disjoint_left.mpr
  intro e heS heT
  exact hne ((flat_link_outside_eq h hS hSY heS).symm.trans
    (flat_link_outside_eq h hT hTY heT))

/-- Removing the complete center makes an edge strictly flatter. -/
lemma flatness_decreases_of_missing_center {e S Z : Finset α} {i : ℕ}
    (hi : 0 < i) (hS : S.card = i) (he : e ⊆ S ∪ Z)
    (hmissing : ¬ S ⊆ e) : (e \ Z).card ≤ i - 1 := by
  have hsub : e \ Z ⊆ S := by
    intro v hv
    obtain ⟨hve, hvZ⟩ := mem_sdiff.mp hv
    exact (mem_union.mp (he hve)).resolve_right hvZ
  have hproper : e \ Z ≠ S := by
    intro heq
    apply hmissing
    rw [← heq]
    exact sdiff_subset
  have hlt : (e \ Z).card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
    hproper⟩)
  omega

omit [DecidableEq ι] in
/-- The links with a full outside center cover precisely the edges that are
not already flatter. -/
lemma flat_links_cover {p : ι → Finset α} {X : Finset ι} {V Y : Finset α}
    {i : ℕ} (h : IsFlat p X Y i) (hp : ∀ e ∈ X, p e ⊆ V)
    {e : ι} (he : e ∈ X) (hlarge : i ≤ (p e \ Y).card) :
    ∃ S ∈ (V \ Y).powersetCard i, e ∈ labeledLinkEdges p X S := by
  refine ⟨p e \ Y, mem_powersetCard.mpr ⟨by
    intro v hv
    exact mem_sdiff.mpr ⟨hp e he (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩, ?_⟩, ?_⟩
  · exact Nat.le_antisymm (h e he) hlarge
  · exact mem_filter.mpr ⟨he, sdiff_subset⟩

end ExistenceOfDesigns.Uniform
