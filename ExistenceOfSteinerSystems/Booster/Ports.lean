/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Booster.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Ports of rooted orthogonal boosters

The block through a root pair in an on-decomposition meets the entire old
vertex set exactly in that pair. These blocks form distinct ports, to which
independent hinges can be attached.

## Main statements

* `IsOrthogonalBooster.exists_ports`: all ports can be chosen in one on-decomposition.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

private lemma on_block_old_intersection {k : ℕ} {s e : Finset α}
    {A B : Finset (Finset (α ⊕ β))}
    (hfresh : ∀ q ∈ A, ∃ v, Sum.inr v ∈ q)
    (hB : IsPairDecomposition k (A ∪ (s.map Function.Embedding.inl).powersetCard 2) B)
    (horth : ∀ b ∈ B,
      (b.powersetCard 2 ∩ (s.map Function.Embedding.inl).powersetCard 2).card ≤ 1)
    (he : e ∈ s.powersetCard 2) {C : Finset (α ⊕ β)} (hC : C ∈ B)
    (heC : e.map Function.Embedding.inl ⊆ C) :
    C ∩ univ.map Function.Embedding.inl = e.map Function.Embedding.inl := by
  let V : Finset (α ⊕ β) := univ.map Function.Embedding.inl
  have hsub : (C ∩ V).powersetCard 2 ⊆
      C.powersetCard 2 ∩ (s.map Function.Embedding.inl).powersetCard 2 := by
    intro f hf
    obtain ⟨hfsub, hfcard⟩ := mem_powersetCard.mp hf
    have hfC : f ∈ C.powersetCard 2 :=
      mem_powersetCard.mpr ⟨hfsub.trans inter_subset_left, hfcard⟩
    refine mem_inter.mpr ⟨hfC, ?_⟩
    rcases mem_union.mp (hB.pairs_subset hC hfC) with hfA | hfs
    · obtain ⟨v, hv⟩ := hfresh f hfA
      have hvV := (hfsub.trans inter_subset_right) hv
      obtain ⟨a, _, ha⟩ := mem_map.mp hvV
      cases ha
    · exact hfs
  have hchoose : (C ∩ V).card.choose 2 ≤ 1 := by
    rw [← card_powersetCard]
    exact (card_le_card hsub).trans (horth C hC)
  have hcard : (C ∩ V).card ≤ 2 := by
    by_contra hlarge
    have hthree := Nat.choose_le_choose 2 (show 3 ≤ (C ∩ V).card by omega)
    norm_num at hthree
    omega
  have heV : e.map Function.Embedding.inl ⊆ C ∩ V := by
    apply subset_inter heC
    exact map_subset_map.mpr (subset_univ e)
  apply (eq_of_subset_of_card_le heV ?_).symm
  simpa only [card_map, (mem_powersetCard.mp he).2] using hcard

/-- Choose all ports in one on-decomposition. Distinct root pairs give distinct
blocks, and each port meets the old vertices in precisely its root pair. -/
theorem IsOrthogonalBooster.exists_ports {k : ℕ} {s : Finset α}
    {A : Finset (Finset (α ⊕ β))}
    (h : IsOrthogonalBooster k (s.map Function.Embedding.inl) A)
    (hk : 2 ≤ k) (hfresh : ∀ q ∈ A, ∃ v, Sum.inr v ∈ q) :
    ∃ B : Finset (Finset (α ⊕ β)),
      IsPairDecomposition k (A ∪ (s.map Function.Embedding.inl).powersetCard 2) B ∧
      ∃ C : {e // e ∈ s.powersetCard 2} → Finset (α ⊕ β),
        (∀ e, C e ∈ B) ∧
        (∀ e, C e ∩ univ.map Function.Embedding.inl = e.val.map Function.Embedding.inl) ∧
        Function.Injective C := by
  classical
  obtain ⟨B, hB, horth⟩ := h.on
  have hcover : ∀ e : {e // e ∈ s.powersetCard 2},
      ∃ C, C ∈ B ∧ e.val.map Function.Embedding.inl ⊆ C := by
    intro e
    have he : e.val.map (Function.Embedding.inl : α ↪ α ⊕ β) ∈
        (s.map Function.Embedding.inl).powersetCard 2 := by
      rw [powersetCard_map]
      exact mem_map.mpr ⟨e.val, e.property, rfl⟩
    exact (hB.existsUnique_block hk (mem_union_right A he)).exists
  choose C hC using hcover
  have hinter : ∀ e, C e ∩ univ.map Function.Embedding.inl =
      e.val.map Function.Embedding.inl :=
    fun e => on_block_old_intersection hfresh hB horth e.property (hC e).1 (hC e).2
  refine ⟨B, hB, C, fun e => (hC e).1, hinter, ?_⟩
  intro e f hef
  apply Subtype.ext
  apply map_injective (Function.Embedding.inl : α ↪ α ⊕ β)
  rw [← hinter e, ← hinter f, hef]

end ExistenceOfSteinerSystems
