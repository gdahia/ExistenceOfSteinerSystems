/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Booster.Basic
import ExistenceOfSteinerSystems.PairDecomposition.Map
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Clique hinges

A hinge switches between two cliques sharing one pair. Removing the block
through a root pair in an orthogonal booster's on decomposition gives a hinge.
Two hinges can be joined through an intermediate clique, excluding their
shared pair.

These are the switching steps in Delcourt, Kelly, and Postle's absorber
construction (arXiv:2412.09710, Section 2).

## Main definitions

* `IsCliqueHinge`: a graph that decomposes after adding either of two cliques minus their common
  pair.

## Main statements

* `IsCliqueHinge.join`: two edge-disjoint hinges join through their middle clique.
* `IsOrthogonalBooster.exists_hinge`: every root pair of an orthogonal booster gives a hinge.
* `IsCliqueHinge.map`: an injective vertex map preserves clique hinges.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- A graph that decomposes after adding either of two cliques minus their
common pair. -/
structure IsCliqueHinge (k : ℕ) (s t e : Finset α)
    (H : Finset (Finset α)) : Prop where
  left_card : s.card = k
  right_card : t.card = k
  intersection : s.powersetCard 2 ∩ t.powersetCard 2 = {e}
  disjoint : Disjoint H (s.powersetCard 2 ∪ t.powersetCard 2)
  left : ∃ B, IsPairDecomposition k (H ∪ (s.powersetCard 2).erase e) B
  right : ∃ B, IsPairDecomposition k (H ∪ (t.powersetCard 2).erase e) B

lemma IsCliqueHinge.uniform_pairs {k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge k s t e H) : Pseudorandom.IsUniform H 2 := by
  obtain ⟨B, hB⟩ := h.left
  exact fun f hf => hB.uniform_pairs f (mem_union_left _ hf)

lemma IsCliqueHinge.symm {k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge k s t e H) : IsCliqueHinge k t s e H := by
  refine ⟨h.right_card, h.left_card, ?_, ?_, h.right, h.left⟩
  · simpa only [inter_comm] using h.intersection
  · simpa only [union_comm] using h.disjoint

/-- For pair cliques, sharing exactly one pair means sharing exactly its vertices. -/
lemma IsCliqueHinge.vertex_intersection {k : ℕ} {s t e : Finset α}
    {H : Finset (Finset α)} (h : IsCliqueHinge k s t e H) : s ∩ t = e := by
  have he : e ∈ s.powersetCard 2 ∩ t.powersetCard 2 := by
    rw [h.intersection]
    exact mem_singleton_self _
  obtain ⟨hes, het⟩ := mem_inter.mp he
  have hsub : e ⊆ s ∩ t :=
    subset_inter (mem_powersetCard.mp hes).1 (mem_powersetCard.mp het).1
  have hcard : 2 ≤ (s ∩ t).card := by
    rw [← (mem_powersetCard.mp hes).2]
    exact card_le_card hsub
  calc
    s ∩ t = ((s ∩ t).powersetCard 2).biUnion id :=
      (powersetCard_biUnion (by decide) hcard).symm
    _ = ({e} : Finset (Finset α)).biUnion id := by
      rw [powersetCard_inter, h.intersection]
    _ = e := by simp

private lemma IsCliqueHinge.disjoint_left_erase {k : ℕ} {s t e : Finset α}
    {H : Finset (Finset α)} (h : IsCliqueHinge k s t e H) :
    Disjoint ((s.powersetCard 2).erase e) (t.powersetCard 2) := by
  apply disjoint_left.mpr
  intro f hfs hft
  have hf := mem_inter.mpr ⟨mem_of_mem_erase hfs, hft⟩
  rw [h.intersection, mem_singleton] at hf
  exact (mem_erase.mp hfs).1 hf

/-- Join two edge-disjoint hinges through their middle clique, retaining all
of that clique's pairs except the shared pair. -/
theorem IsCliqueHinge.join {k : ℕ} {s t u e : Finset α}
    {H₁ H₂ : Finset (Finset α)}
    (h₁ : IsCliqueHinge k s t e H₁) (h₂ : IsCliqueHinge k t u e H₂)
    (hsu : s.powersetCard 2 ∩ u.powersetCard 2 = {e})
    (hH : Disjoint H₁ H₂)
    (h₁u : Disjoint H₁ (u.powersetCard 2))
    (h₂s : Disjoint H₂ (s.powersetCard 2)) :
    IsCliqueHinge k s u e (H₁ ∪ H₂ ∪ (t.powersetCard 2).erase e) := by
  have h₁s : Disjoint H₁ (s.powersetCard 2) :=
    h₁.disjoint.mono_right subset_union_left
  have h₁t : Disjoint H₁ (t.powersetCard 2) :=
    h₁.disjoint.mono_right subset_union_right
  have h₂t : Disjoint H₂ (t.powersetCard 2) :=
    h₂.disjoint.mono_right subset_union_left
  have h₂u : Disjoint H₂ (u.powersetCard 2) :=
    h₂.disjoint.mono_right subset_union_right
  refine ⟨h₁.left_card, h₂.right_card, hsu, ?_, ?_, ?_⟩
  · simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨⟨h₁s, h₂s⟩, h₁.symm.disjoint_left_erase⟩,
      ⟨h₁u, h₂u⟩, h₂.disjoint_left_erase⟩
  · obtain ⟨B, hB⟩ := h₁.left
    obtain ⟨C, hC⟩ := h₂.left
    have hd : Disjoint (H₁ ∪ (s.powersetCard 2).erase e)
        (H₂ ∪ (t.powersetCard 2).erase e) := by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hH, h₂s.symm.mono_left (erase_subset _ _)⟩,
        h₁t.mono_right (erase_subset _ _),
        h₁.disjoint_left_erase.mono_right (erase_subset _ _)⟩
    refine ⟨B ∪ C, ?_⟩
    convert hB.union hC hd using 1
    ext f
    simp only [mem_union]
    tauto
  · obtain ⟨B, hB⟩ := h₁.right
    obtain ⟨C, hC⟩ := h₂.right
    have hd : Disjoint (H₁ ∪ (t.powersetCard 2).erase e)
        (H₂ ∪ (u.powersetCard 2).erase e) := by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hH, h₂t.symm.mono_left (erase_subset _ _)⟩,
        h₁u.mono_right (erase_subset _ _),
        h₂.disjoint_left_erase.mono_right (erase_subset _ _)⟩
    refine ⟨B ∪ C, ?_⟩
    convert hB.union hC hd using 1
    ext f
    simp only [mem_union]
    tauto

/-- Every root pair of an orthogonal booster determines a hinge. -/
theorem IsOrthogonalBooster.exists_hinge {k : ℕ} {s e : Finset α}
    {A : Finset (Finset α)} (h : IsOrthogonalBooster k s A)
    (hk : 2 ≤ k) (he : e ∈ s.powersetCard 2) :
    ∃ t, IsCliqueHinge k s t e (A \ t.powersetCard 2) := by
  obtain ⟨B, hB, horth⟩ := h.on
  obtain ⟨t, ⟨htB, het⟩, _⟩ :=
    hB.existsUnique_block hk (mem_union_right A he)
  have het' : e ∈ t.powersetCard 2 :=
    mem_powersetCard.mpr ⟨het, (mem_powersetCard.mp he).2⟩
  have hinter : s.powersetCard 2 ∩ t.powersetCard 2 = {e} := by
    apply subset_antisymm
    · intro f hf
      obtain ⟨hfs, hft⟩ := mem_inter.mp hf
      apply mem_singleton.mpr
      exact card_le_one.mp (horth t htB) f (mem_inter.mpr ⟨hft, hfs⟩)
        e (mem_inter.mpr ⟨het', he⟩)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨he, het'⟩)
  have hcommon : ∀ f, f ∈ s.powersetCard 2 ∧ f ∈ t.powersetCard 2 ↔ f = e := by
    intro f
    rw [← mem_inter, hinter, mem_singleton]
  have htA : ∀ f ∈ t.powersetCard 2, f ≠ e → f ∈ A := by
    intro f hf hfe
    rcases mem_union.mp (hB.pairs_subset htB hf) with hfA | hfs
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
  · have heq : (A \ t.powersetCard 2) ∪ (s.powersetCard 2).erase e =
        (A ∪ s.powersetCard 2) \ t.powersetCard 2 := by
      ext f
      have hc := hcommon f
      simp only [mem_union, mem_sdiff, mem_erase]
      tauto
    rw [heq]
    exact ⟨B.erase t, hB.erase_block hk htB⟩
  · have heq : (A \ t.powersetCard 2) ∪ (t.powersetCard 2).erase e = A := by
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

end ExistenceOfSteinerSystems

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- An injective vertex map preserves clique hinges. -/
lemma IsCliqueHinge.map {k : ℕ} {s t e : Finset α}
    {H : Finset (Finset α)} (h : IsCliqueHinge k s t e H) (f : α ↪ β) :
    IsCliqueHinge k (s.map f) (t.map f) (e.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  refine ⟨by simpa using h.left_card, by simpa using h.right_card, ?_, ?_, ?_, ?_⟩
  · rw [powersetCard_map, powersetCard_map, ← map_inter, h.intersection, map_singleton]
    rfl
  · rw [powersetCard_map, powersetCard_map, ← map_union, disjoint_map]
    exact h.disjoint
  · obtain ⟨B, hB⟩ := h.left
    exact ⟨_, by simpa only [map_union, map_erase, powersetCard_map,
      RelEmbedding.coe_toEmbedding, mapEmbedding_apply] using hB.map f⟩
  · obtain ⟨B, hB⟩ := h.right
    exact ⟨_, by simpa only [map_union, map_erase, powersetCard_map,
      RelEmbedding.coe_toEmbedding, mapEmbedding_apply] using hB.map f⟩

end ExistenceOfSteinerSystems
