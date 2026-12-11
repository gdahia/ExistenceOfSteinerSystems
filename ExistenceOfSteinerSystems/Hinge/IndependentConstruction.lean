/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hinge.Independent
import ExistenceOfSteinerSystems.Hinge.Rooted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.TypeStar

/-!
# Constructing independent hinges

Two rooted hinges are attached successively through an intermediate clique.
Their old-vertex support bounds prove that their edges are disjoint and that
the final roots remain independent.

## Main statements

* `exists_independent_hinge_with_middle`: an independent hinge through an intermediate clique
  meeting either endpoint in the shared pair.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- Construct an independent hinge through an intermediate clique whose
intersection with either endpoint is the shared pair. -/
theorem exists_independent_hinge_with_middle {k : ℕ} (hk : 3 ≤ k)
    {s m t e : Finset α} (hs : s.card = k) (hm : m.card = k) (ht : t.card = k)
    (he : e.card = 2) (hsm : s ∩ m = e) (hmt : m ∩ t = e) (hst : s ∩ t = e) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 2 * k ∧ q ≤ 2 * k ∧
      ∃ H : Finset (Finset ((α ⊕ (Fin k × ZMod p)) ⊕ (Fin k × ZMod q))),
        IsIndependentCliqueHinge k
          ((s.map Function.Embedding.inl).map Function.Embedding.inl)
          ((t.map Function.Embedding.inl).map Function.Embedding.inl)
          ((e.map Function.Embedding.inl).map Function.Embedding.inl) H ∧
        ∀ f ∈ H, ∀ a, Sum.inl (Sum.inl a) ∈ f → a ∈ s ∪ m ∪ t := by
  classical
  obtain ⟨p, hp, hpk, H₁, h₁, h₁V⟩ := exists_rooted_hinge hk hs hm he hsm
  let j : α ↪ α ⊕ (Fin k × ZMod p) := Function.Embedding.inl
  obtain ⟨q, hq, hqk, H₂, h₂, h₂V⟩ :=
    exists_rooted_hinge hk (s := m.map j) (t := t.map j) (e := e.map j)
      (by simpa using hm) (by simpa using ht) (by simpa using he)
      (by rw [← map_inter, hmt])
  let l : (α ⊕ (Fin k × ZMod p)) ↪
      ((α ⊕ (Fin k × ZMod p)) ⊕ (Fin k × ZMod q)) := Function.Embedding.inl
  have hes : e ⊆ s := hsm ▸ inter_subset_left
  have hem : e ⊆ m := hsm ▸ inter_subset_right
  have het : e ⊆ t := hmt ▸ inter_subset_right
  have hms : m ∩ s = e := by rw [inter_comm, hsm]
  have htm : t ∩ m = e := by rw [inter_comm, hmt]
  have hts : t ∩ s = e := by rw [inter_comm, hst]
  have h₁I : Disjoint H₁ (((s ∪ t).map j).powersetCard 2) :=
    h₁.disjoint_old_pairs h₁V (intersection_union_subset_left htm hes)
  have h₁M : Disjoint H₁ (((m ∪ t).map j).powersetCard 2) :=
    h₁.symm.disjoint_old_pairs (by simpa only [union_comm] using h₁V)
      (intersection_union_subset_left hts hem)
  have hH : Disjoint (H₁.map (mapEmbedding l).toEmbedding) H₂ :=
    disjoint_map_of_old_support (by simpa only [map_union] using h₁M)
      h₂.uniform_pairs h₂V
  have h₂I : Disjoint H₂ (((s.map j ∪ t.map j).map l).powersetCard 2) := by
    apply h₂.symm.disjoint_old_pairs (by simpa only [union_comm] using h₂V)
    have hsm' : s.map j ∩ m.map j = e.map j := by rw [← map_inter, hsm]
    have het' : e.map j ⊆ t.map j := map_subset_map.mpr het
    simpa only [union_comm] using intersection_union_subset_left hsm' het'
  let H := H₁.map (mapEmbedding l).toEmbedding ∪ H₂ ∪
    (((m.map j).map l).powersetCard 2).erase ((e.map j).map l)
  refine ⟨p, q, hp, hq, hpk, hqk, H, ?_, ?_⟩
  · apply (h₁.map l).join_independent h₂
    · change (s.map j).map l ∩ (t.map j).map l = (e.map j).map l
      rw [← map_inter, ← map_inter, hst]
    · exact hH
    · have hd := (disjoint_map (mapEmbedding l).toEmbedding).mpr h₁I
      change Disjoint (H₁.map (mapEmbedding l).toEmbedding)
        (((s.map j).map l ∪ (t.map j).map l).powersetCard 2)
      rw [← map_union, ← map_union, powersetCard_map]
      exact hd
    · simpa only [map_union] using h₂I
  · intro f hf a ha
    rcases mem_union.mp hf with hf | hf
    · rcases mem_union.mp hf with hf | hf
      · obtain ⟨f, hfH, rfl⟩ := mem_map.mp hf
        have hfa : Sum.inl a ∈ f := by
          simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, l, mem_map,
            Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right] using ha
        exact mem_union_left _ (h₁V f hfH a hfa)
      · have hv := h₂V f hf (Sum.inl a) ha
        have hav : a ∈ m ∪ t := by
          simpa only [← map_union, j, mem_map, Function.Embedding.inl_apply,
            Sum.inl.injEq, exists_eq_right] using hv
        rcases mem_union.mp hav with ham | hat
        · exact mem_union_left _ (mem_union_right _ ham)
        · exact mem_union_right _ hat
    · have hv := (mem_powersetCard.mp (mem_of_mem_erase hf)).1 ha
      have ham : a ∈ m := by
        simpa only [j, l, mem_map, Function.Embedding.inl_apply,
          Sum.inl.injEq, exists_eq_right] using hv
      exact mem_union_left _ (mem_union_right _ ham)

end ExistenceOfSteinerSystems
