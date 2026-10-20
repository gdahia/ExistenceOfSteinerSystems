/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformHinge
public import ExistenceOfSteinerSystems.UniformBoosterBase

/-! # Extracting hinges from orthogonal boosters -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- Every root edge of an orthogonal booster determines a hinge. -/
theorem IsOrthogonalBooster.exists_hinge {r k : ℕ} {s e : Finset α}
    {A : Finset (Finset α)} (h : IsOrthogonalBooster r k s A)
    (hr : 0 < r) (hrk : r ≤ k) (he : e ∈ s.powersetCard r) :
    ∃ t, IsCliqueHinge r k s t e (A \ t.powersetCard r) := by
  obtain ⟨B, hB, horth⟩ := h.on
  obtain ⟨t, ⟨htB, het⟩, _⟩ :=
    hB.existsUnique_block hr hrk (mem_union_right A he)
  have het' : e ∈ t.powersetCard r :=
    mem_powersetCard.mpr ⟨het, (mem_powersetCard.mp he).2⟩
  have hinter : s.powersetCard r ∩ t.powersetCard r = {e} := by
    apply subset_antisymm
    · intro f hf
      obtain ⟨hfs, hft⟩ := mem_inter.mp hf
      apply mem_singleton.mpr
      exact card_le_one.mp (horth t htB) f (mem_inter.mpr ⟨hft, hfs⟩)
        e (mem_inter.mpr ⟨het', he⟩)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨he, het'⟩)
  have hcommon : ∀ f, f ∈ s.powersetCard r ∧ f ∈ t.powersetCard r ↔ f = e := by
    intro f
    rw [← mem_inter, hinter, mem_singleton]
  have htA : ∀ f ∈ t.powersetCard r, f ≠ e → f ∈ A := by
    intro f hf hfe
    rcases mem_union.mp (hB.edges_subset htB hf) with hfA | hfs
    · exact hfA
    · exact False.elim (hfe ((hcommon f).mp ⟨hfs, hf⟩))
  have heA : e ∉ A := fun heA => disjoint_left.mp h.disjoint heA he
  refine ⟨t, h.root_card, hB.1 t htB, hinter, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro f hf hf'
    obtain ⟨hfA, hft⟩ := mem_sdiff.mp hf
    rcases mem_union.mp hf' with hfs | hft'
    · exact disjoint_left.mp h.disjoint hfA hfs
    · exact hft hft'
  · have heq : (A \ t.powersetCard r) ∪ (s.powersetCard r).erase e =
        (A ∪ s.powersetCard r) \ t.powersetCard r := by
      ext f
      have hc := hcommon f
      simp only [mem_union, mem_sdiff, mem_erase]
      tauto
    rw [heq]
    exact ⟨B.erase t, hB.erase_block hr hrk htB⟩
  · have heq : (A \ t.powersetCard r) ∪ (t.powersetCard r).erase e = A := by
      ext f
      have ht := htA f
      have hne : f ∈ A → f ≠ e := by
        rintro hf rfl
        exact heA hf
      simp only [mem_union, mem_sdiff, mem_erase]
      tauto
    obtain ⟨C, hC⟩ := h.off
    rw [heq]
    exact ⟨C, hC⟩


end SteinerSystems.Uniform
