/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformBoosterRooted

/-!
# Ports of rooted orthogonal boosters

The block through a root edge in an on-decomposition meets the entire old
vertex set exactly in that edge. These blocks form distinct ports, to which
independent hinges can be attached.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

lemma on_block_old_intersection {r k : ℕ} (hr : 0 < r) {s e : Finset α}
    {A B : Finset (Finset (α ⊕ β))}
    (hfresh : ∀ q ∈ A, ∃ v, Sum.inr v ∈ q)
    (hB : IsDecomposition r k (A ∪ (s.map Function.Embedding.inl).powersetCard r) B)
    (horth : ∀ b ∈ B,
      (b.powersetCard r ∩ (s.map Function.Embedding.inl).powersetCard r).card ≤ 1)
    (he : e ∈ s.powersetCard r) {C : Finset (α ⊕ β)} (hC : C ∈ B)
    (heC : e.map Function.Embedding.inl ⊆ C) :
    C ∩ univ.map Function.Embedding.inl = e.map Function.Embedding.inl := by
  let V : Finset (α ⊕ β) := univ.map Function.Embedding.inl
  have hsub : (C ∩ V).powersetCard r ⊆
      C.powersetCard r ∩ (s.map Function.Embedding.inl).powersetCard r := by
    intro f hf
    obtain ⟨hfsub, hfcard⟩ := mem_powersetCard.mp hf
    have hfC : f ∈ C.powersetCard r :=
      mem_powersetCard.mpr ⟨hfsub.trans inter_subset_left, hfcard⟩
    refine mem_inter.mpr ⟨hfC, ?_⟩
    rcases mem_union.mp (hB.edges_subset hC hfC) with hfA | hfs
    · obtain ⟨v, hv⟩ := hfresh f hfA
      have hvV := (hfsub.trans inter_subset_right) hv
      obtain ⟨a, _, ha⟩ := mem_map.mp hvV
      cases ha
    · exact hfs
  have hchoose : (C ∩ V).card.choose r ≤ 1 := by
    rw [← card_powersetCard]
    exact (card_le_card hsub).trans (horth C hC)
  have hcard : (C ∩ V).card ≤ r := by
    by_contra hlarge
    have hlarge' := Nat.choose_le_choose r (show r + 1 ≤ (C ∩ V).card by omega)
    rw [Nat.choose_succ_self_right] at hlarge'
    omega
  have heV : e.map Function.Embedding.inl ⊆ C ∩ V := by
    apply subset_inter heC
    exact map_subset_map.mpr (subset_univ e)
  apply (eq_of_subset_of_card_le heV ?_).symm
  simpa only [card_map, (mem_powersetCard.mp he).2] using hcard

/-- Choose all ports in one on-decomposition. Distinct root edges give distinct
blocks, and each port meets the old vertices in precisely its root edge. -/
theorem IsOrthogonalBooster.exists_ports {r k : ℕ} {s : Finset α}
    {A : Finset (Finset (α ⊕ β))}
    (h : IsOrthogonalBooster r k (s.map Function.Embedding.inl) A)
    (hr : 0 < r) (hrk : r ≤ k) (hfresh : ∀ q ∈ A, ∃ v, Sum.inr v ∈ q) :
    ∃ B : Finset (Finset (α ⊕ β)),
      IsDecomposition r k (A ∪ (s.map Function.Embedding.inl).powersetCard r) B ∧
      ∃ C : {e // e ∈ s.powersetCard r} → Finset (α ⊕ β),
        (∀ e, C e ∈ B) ∧
        (∀ e, C e ∩ univ.map Function.Embedding.inl = e.val.map Function.Embedding.inl) ∧
        Function.Injective C := by
  classical
  obtain ⟨B, hB, horth⟩ := h.on
  have hcover : ∀ e : {e // e ∈ s.powersetCard r},
      ∃ C, C ∈ B ∧ e.val.map Function.Embedding.inl ⊆ C := by
    intro e
    have he : e.val.map (Function.Embedding.inl : α ↪ α ⊕ β) ∈
        (s.map Function.Embedding.inl).powersetCard r := by
      rw [powersetCard_map]
      exact mem_map.mpr ⟨e.val, e.property, rfl⟩
    exact (hB.existsUnique_block hr hrk (mem_union_right A he)).exists
  choose C hC using hcover
  have hinter : ∀ e, C e ∩ univ.map Function.Embedding.inl =
      e.val.map Function.Embedding.inl :=
    fun e => on_block_old_intersection hr hfresh hB horth e.property (hC e).1 (hC e).2
  refine ⟨B, hB, C, fun e => (hC e).1, hinter, ?_⟩
  intro e f hef
  apply Subtype.ext
  apply map_injective (Function.Embedding.inl : α ↪ α ⊕ β)
  rw [← hinter e, ← hinter f, hef]

end ExistenceOfDesigns.Uniform
