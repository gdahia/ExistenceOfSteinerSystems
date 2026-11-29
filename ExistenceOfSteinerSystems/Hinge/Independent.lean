/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hinge.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Independent clique hinges

Join two hinges through an intermediate clique on fresh vertices. Support
bounds make the hinges edge-disjoint and leave their final roots independent.

## Main definitions

* `IsIndependentCliqueHinge`: a hinge with no edge inside the union of its roots.

## Main statements

* `IsCliqueHinge.join_independent`: joining two hinges whose middle clique meets the final roots
  only in the shared pair gives an independent hinge.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A hinge with no edge entirely inside the union of its roots. -/
structure IsIndependentCliqueHinge (k : ℕ) (s t e : Finset α)
    (H : Finset (Finset α)) : Prop extends IsCliqueHinge k s t e H where
  independent : Disjoint H ((s ∪ t).powersetCard 2)

lemma IsIndependentCliqueHinge.map {k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsIndependentCliqueHinge k s t e H) (f : α ↪ β) :
    IsIndependentCliqueHinge k (s.map f) (t.map f) (e.map f)
      (H.map (mapEmbedding f).toEmbedding) := by
  refine ⟨h.toIsCliqueHinge.map f, ?_⟩
  rw [← map_union, powersetCard_map, disjoint_map]
  exact h.independent

/-- If an old vertex set meets the support of a hinge only inside one root,
it contains no hinge edge. -/
lemma IsCliqueHinge.disjoint_old_pairs {k : ℕ} {s t e W : Finset α}
    {H : Finset (Finset (α ⊕ β))}
    (h : IsCliqueHinge k (s.map Function.Embedding.inl)
      (t.map Function.Embedding.inl) (e.map Function.Embedding.inl) H)
    (hV : ∀ q ∈ H, ∀ a, Sum.inl a ∈ q → a ∈ s ∪ t)
    (hW : W ∩ (s ∪ t) ⊆ s) :
    Disjoint H ((W.map Function.Embedding.inl).powersetCard 2) := by
  apply disjoint_left.mpr
  intro q hq hqW
  have hqs : q ⊆ s.map Function.Embedding.inl := by
    intro x hx
    obtain ⟨a, haW, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hqW).1 hx)
    exact mem_map.mpr ⟨a, hW (mem_inter.mpr ⟨haW, hV q hq a hx⟩), rfl⟩
  exact disjoint_left.mp h.disjoint hq (mem_union_left _
    (mem_powersetCard.mpr ⟨hqs, h.uniform_pairs q hq⟩))

omit [DecidableEq α] [DecidableEq β] in
/-- A graph avoiding pairs of `W` is disjoint from a graph whose old vertices
all lie in `W`, after embedding the first graph in the old summand. -/
lemma disjoint_map_of_old_support {W : Finset α} {H : Finset (Finset α)}
    {K : Finset (Finset (α ⊕ β))}
    (hH : Disjoint H (W.powersetCard 2)) (hK : Pseudorandom.IsUniform K 2)
    (hV : ∀ q ∈ K, ∀ a, Sum.inl a ∈ q → a ∈ W) :
    Disjoint (H.map (mapEmbedding Function.Embedding.inl).toEmbedding) K := by
  apply disjoint_left.mpr
  intro q hqH hqK
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hqH
  have hsub : q ⊆ W := by
    intro a ha
    exact hV _ hqK a (mem_map.mpr ⟨a, ha, rfl⟩)
  have hc : q.card = 2 := by
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hK _ hqK
  exact disjoint_left.mp hH hq (mem_powersetCard.mpr ⟨hsub, hc⟩)

lemma intersection_union_subset_left {s t u e : Finset α}
    (htu : t ∩ u = e) (hes : e ⊆ s) :
    (s ∪ t) ∩ (s ∪ u) ⊆ s := by
  intro a ha
  obtain ⟨hst, hsu⟩ := mem_inter.mp ha
  rcases mem_union.mp hst with hs | ht
  · exact hs
  rcases mem_union.mp hsu with hs | hu
  · exact hs
  · exact hes (htu ▸ mem_inter.mpr ⟨ht, hu⟩)

private lemma disjoint_erased_pairs {s W e : Finset α}
    (hsW : s ∩ W = e) (he : e.card = 2) :
    Disjoint ((s.powersetCard 2).erase e) (W.powersetCard 2) := by
  apply disjoint_left.mpr
  intro q hqs hqW
  have hq : q ∈ (s ∩ W).powersetCard 2 := by
    rw [powersetCard_inter]
    exact mem_inter.mpr ⟨mem_of_mem_erase hqs, hqW⟩
  rw [hsW, ← he, powersetCard_self, mem_singleton] at hq
  exact (mem_erase.mp hqs).1 hq

/-- Independence in the final roots is preserved when joining two hinges
whose middle clique meets those roots only in the shared pair. -/
theorem IsCliqueHinge.join_independent {k : ℕ} {s t u e : Finset α}
    {H₁ H₂ : Finset (Finset α)}
    (h₁ : IsCliqueHinge k s t e H₁) (h₂ : IsCliqueHinge k t u e H₂)
    (hsu : s ∩ u = e) (hH : Disjoint H₁ H₂)
    (h₁I : Disjoint H₁ ((s ∪ u).powersetCard 2))
    (h₂I : Disjoint H₂ ((s ∪ u).powersetCard 2)) :
    IsIndependentCliqueHinge k s u e (H₁ ∪ H₂ ∪ (t.powersetCard 2).erase e) := by
  have he : e.card = 2 := by
    have hm : e ∈ s.powersetCard 2 ∩ t.powersetCard 2 := by
      rw [h₁.intersection]
      exact mem_singleton_self _
    exact (mem_powersetCard.mp (mem_inter.mp hm).1).2
  have hsu' : s.powersetCard 2 ∩ u.powersetCard 2 = {e} := by
    rw [← powersetCard_inter, hsu, ← he, powersetCard_self]
  have htW : t ∩ (s ∪ u) = e := by
    rw [inter_union_distrib_left, inter_comm t s, h₁.vertex_intersection,
      h₂.vertex_intersection, union_self]
  refine ⟨h₁.join h₂ hsu' hH
    (h₁I.mono_right (powersetCard_mono subset_union_right))
    (h₂I.mono_right (powersetCard_mono subset_union_left)), ?_⟩
  exact disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨h₁I, h₂I⟩, disjoint_erased_pairs htW he⟩

end ExistenceOfSteinerSystems
