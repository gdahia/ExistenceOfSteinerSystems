/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDecomposition

/-!
# Clique hinges

A hinge switches between two cliques sharing one edge.
Two hinges can be joined through an intermediate clique, excluding their
shared edge.

These are the switching steps in Delcourt, Kelly, and Postle's absorber
construction (arXiv:2412.09710, Section 2).
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α : Type*} [DecidableEq α]

/-- A hypergraph that decomposes after adding either of two cliques minus their
common edge. -/
structure IsCliqueHinge (r k : ℕ) (s t e : Finset α)
    (H : Finset (Finset α)) : Prop where
  left_card : s.card = k
  right_card : t.card = k
  intersection : s.powersetCard r ∩ t.powersetCard r = {e}
  disjoint : Disjoint H (s.powersetCard r ∪ t.powersetCard r)
  left : ∃ B, IsDecomposition r k (H ∪ (s.powersetCard r).erase e) B
  right : ∃ B, IsDecomposition r k (H ∪ (t.powersetCard r).erase e) B

lemma IsCliqueHinge.uniform_edges {r k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge r k s t e H) : Pseudorandom.IsUniform H r := by
  obtain ⟨B, hB⟩ := h.left
  exact fun f hf => hB.uniform_edges f (mem_union_left _ hf)

lemma IsCliqueHinge.symm {r k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge r k s t e H) : IsCliqueHinge r k t s e H := by
  refine ⟨h.right_card, h.left_card, ?_, ?_, h.right, h.left⟩
  · simpa only [inter_comm] using h.intersection
  · simpa only [union_comm] using h.disjoint

/-- For positive uniformity, sharing exactly one edge means sharing exactly its vertices. -/
lemma IsCliqueHinge.vertex_intersection {r k : ℕ} {s t e : Finset α}
    {H : Finset (Finset α)} (h : IsCliqueHinge r k s t e H) (hr : 0 < r) : s ∩ t = e := by
  have he : e ∈ s.powersetCard r ∩ t.powersetCard r := by
    rw [h.intersection]
    exact mem_singleton_self _
  obtain ⟨hes, het⟩ := mem_inter.mp he
  have hsub : e ⊆ s ∩ t :=
    subset_inter (mem_powersetCard.mp hes).1 (mem_powersetCard.mp het).1
  have hcard : r ≤ (s ∩ t).card := by
    rw [← (mem_powersetCard.mp hes).2]
    exact card_le_card hsub
  calc
    s ∩ t = ((s ∩ t).powersetCard r).biUnion id :=
      (powersetCard_biUnion (Nat.ne_of_gt hr) hcard).symm
    _ = ({e} : Finset (Finset α)).biUnion id := by
      rw [powersetCard_inter, h.intersection]
    _ = e := by simp

lemma IsCliqueHinge.disjoint_left_erase {r k : ℕ} {s t e : Finset α}
    {H : Finset (Finset α)} (h : IsCliqueHinge r k s t e H) :
    Disjoint ((s.powersetCard r).erase e) (t.powersetCard r) := by
  apply disjoint_left.mpr
  intro f hfs hft
  have hf := mem_inter.mpr ⟨mem_of_mem_erase hfs, hft⟩
  rw [h.intersection, mem_singleton] at hf
  exact (mem_erase.mp hfs).1 hf

/-- Join two edge-disjoint hinges through their middle clique, retaining all
of that clique's edges except the shared edge. -/
theorem IsCliqueHinge.join {r k : ℕ} {s t u e : Finset α}
    {H₁ H₂ : Finset (Finset α)}
    (h₁ : IsCliqueHinge r k s t e H₁) (h₂ : IsCliqueHinge r k t u e H₂)
    (hsu : s.powersetCard r ∩ u.powersetCard r = {e})
    (hH : Disjoint H₁ H₂)
    (h₁u : Disjoint H₁ (u.powersetCard r))
    (h₂s : Disjoint H₂ (s.powersetCard r)) :
    IsCliqueHinge r k s u e (H₁ ∪ H₂ ∪ (t.powersetCard r).erase e) := by
  have h₁s : Disjoint H₁ (s.powersetCard r) :=
    h₁.disjoint.mono_right subset_union_left
  have h₁t : Disjoint H₁ (t.powersetCard r) :=
    h₁.disjoint.mono_right subset_union_right
  have h₂t : Disjoint H₂ (t.powersetCard r) :=
    h₂.disjoint.mono_right subset_union_left
  have h₂u : Disjoint H₂ (u.powersetCard r) :=
    h₂.disjoint.mono_right subset_union_right
  refine ⟨h₁.left_card, h₂.right_card, hsu, ?_, ?_, ?_⟩
  · simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨⟨h₁s, h₂s⟩, h₁.symm.disjoint_left_erase⟩,
      ⟨h₁u, h₂u⟩, h₂.disjoint_left_erase⟩
  · obtain ⟨B, hB⟩ := h₁.left
    obtain ⟨C, hC⟩ := h₂.left
    have hd : Disjoint (H₁ ∪ (s.powersetCard r).erase e)
        (H₂ ∪ (t.powersetCard r).erase e) := by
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
    have hd : Disjoint (H₁ ∪ (t.powersetCard r).erase e)
        (H₂ ∪ (u.powersetCard r).erase e) := by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hH, h₂t.symm.mono_left (erase_subset _ _)⟩,
        h₁u.mono_right (erase_subset _ _),
        h₂.disjoint_left_erase.mono_right (erase_subset _ _)⟩
    refine ⟨B ∪ C, ?_⟩
    convert hB.union hC hd using 1
    ext f
    simp only [mem_union]
    tauto

variable {β : Type*} [DecidableEq β]

lemma IsCliqueHinge.map {r k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge r k s t e H) (f : α ↪ β) :
    IsCliqueHinge r k (s.map f) (t.map f) (e.map f)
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

end ExistenceOfDesigns.Uniform
