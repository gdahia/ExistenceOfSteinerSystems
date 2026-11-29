/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Card
import ExistenceOfSteinerSystems.Booster.Rooted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relabeling two intersecting roots

Partition the union of two finite sets into their two differences and their
intersection. Equal sizes of these three parts give a relabeling preserving
both roots. Extend this relabeling by placing every other vertex in a fresh
summand.

## Main definitions

* `unionPartition`: the three disjoint parts of the union of two finite sets.

## Main statements

* `exists_two_root_embedding`: an injection identifying two pairs of roots with equal sizes and
  intersection sizes, keeping every other vertex fresh.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Three disjoint parts of the union of two finite sets. -/
def unionPartition (s t : Finset α) :
    (s ∪ t : Finset α) ≃ (s \ t : Finset α) ⊕
      ((s ∩ t : Finset α) ⊕ (t \ s : Finset α)) where
  toFun a :=
    if hs : a.val ∈ s then
      if ht : a.val ∈ t then Sum.inr (Sum.inl ⟨a.val, mem_inter.mpr ⟨hs, ht⟩⟩)
      else Sum.inl ⟨a.val, mem_sdiff.mpr ⟨hs, ht⟩⟩
    else Sum.inr (Sum.inr ⟨a.val, mem_sdiff.mpr
      ⟨(mem_union.mp a.property).resolve_left hs, hs⟩⟩)
  invFun a := match a with
    | Sum.inl a => ⟨a.val, mem_union_left _ (mem_sdiff.mp a.property).1⟩
    | Sum.inr (Sum.inl a) => ⟨a.val, mem_union_left _ (mem_inter.mp a.property).1⟩
    | Sum.inr (Sum.inr a) => ⟨a.val, mem_union_right _ (mem_sdiff.mp a.property).1⟩
  left_inv := by
    intro a
    by_cases hs : a.val ∈ s <;> by_cases ht : a.val ∈ t <;>
      simp [hs, ht]
  right_inv := by
    rintro (a | (a | a))
    · obtain ⟨hs, ht⟩ := mem_sdiff.mp a.property
      simp only [dite_eq_left hs, dite_eq_right ht]
    · obtain ⟨hs, ht⟩ := mem_inter.mp a.property
      simp only [dite_eq_left hs, dite_eq_left ht]
    · obtain ⟨ht, hs⟩ := mem_sdiff.mp a.property
      simp only [dite_eq_right hs]

@[simp] private lemma unionPartition_symm_inl (s t : Finset α) (a : (s \ t : Finset α)) :
    ((unionPartition s t).symm (Sum.inl a)).val = a.val := rfl

@[simp] private lemma unionPartition_symm_common (s t : Finset α) (a : (s ∩ t : Finset α)) :
    ((unionPartition s t).symm (Sum.inr (Sum.inl a))).val = a.val := rfl

@[simp] private lemma unionPartition_symm_right (s t : Finset α) (a : (t \ s : Finset α)) :
    ((unionPartition s t).symm (Sum.inr (Sum.inr a))).val = a.val := rfl

/-- Match two pairs of roots with the same individual and intersection sizes. -/
private theorem exists_union_equiv (s t : Finset α) (u v : Finset β)
    (hs : s.card = u.card) (ht : t.card = v.card)
    (hi : (s ∩ t).card = (u ∩ v).card) :
    ∃ f : (s ∪ t : Finset α) ≃ (u ∪ v : Finset β),
      (∀ a, (f a).val ∈ u ↔ a.val ∈ s) ∧
      (∀ a, (f a).val ∈ v ↔ a.val ∈ t) := by
  classical
  have hsd : (s \ t).card = (u \ v).card := by
    rw [card_sdiff, card_sdiff, hs, inter_comm t s, inter_comm v u, hi]
  have htd : (t \ s).card = (v \ u).card := by
    rw [card_sdiff, card_sdiff, ht, hi]
  let fs := Finset.equivOfCardEq hsd
  let fi := Finset.equivOfCardEq hi
  let ft := Finset.equivOfCardEq htd
  let f := (unionPartition s t).trans
    ((Equiv.sumCongr fs (Equiv.sumCongr fi ft)).trans (unionPartition u v).symm)
  refine ⟨f, ?_, ?_⟩
  · intro a
    obtain ⟨b, rfl⟩ := (unionPartition s t).symm.surjective a
    rcases b with b | (b | b)
    · have hb := (mem_sdiff.mp b.property).1
      have hfb := (mem_sdiff.mp (fs b).property).1
      simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inl, unionPartition_symm_inl] using (iff_of_true hfb hb)
    · have hb := (mem_inter.mp b.property).1
      have hfb := (mem_inter.mp (fi b).property).1
      simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.map_inl, unionPartition_symm_common] using (iff_of_true hfb hb)
    · have hb := (mem_sdiff.mp b.property).2
      have hfb := (mem_sdiff.mp (ft b).property).2
      simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inr, unionPartition_symm_right] using (iff_of_false hfb hb)
  · intro a
    obtain ⟨b, rfl⟩ := (unionPartition s t).symm.surjective a
    rcases b with b | (b | b)
    · have hb := (mem_sdiff.mp b.property).2
      have hfb := (mem_sdiff.mp (fs b).property).2
      simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inl, unionPartition_symm_inl] using (iff_of_false hfb hb)
    · have hb := (mem_inter.mp b.property).2
      have hfb := (mem_inter.mp (fi b).property).2
      simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Sum.map_inl, unionPartition_symm_common] using (iff_of_true hfb hb)
    · have hb := (mem_sdiff.mp b.property).1
      have hfb := (mem_sdiff.mp (ft b).property).1
      simpa only [f, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inr, unionPartition_symm_right] using (iff_of_true hfb hb)

omit [DecidableEq β] in
private lemma attachEmbedding_map_subset {S : Finset α} {T : Finset β} (f : S ≃ T)
    (s : Finset α) (t : Finset β) (hs : s ⊆ S) (ht : t ⊆ T)
    (hf : ∀ a, (f a).val ∈ t ↔ a.val ∈ s) :
    s.map (attachEmbedding S T f) = t.map Function.Embedding.inl := by
  apply subset_antisymm
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    refine mem_map.mpr ⟨(f ⟨a, hs ha⟩).val, (hf _).mpr ha, ?_⟩
    simp [attachEmbedding, hs ha]
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    let a := f.symm ⟨b, ht hb⟩
    have ha : a.val ∈ s := (hf a).mp (by simpa [a] using hb)
    refine mem_map.mpr ⟨a.val, ha, ?_⟩
    simp [attachEmbedding, a.property, a]

/-- The same injection identifies both roots and keeps every other source
vertex fresh. -/
theorem exists_two_root_embedding (s t : Finset α) (u v : Finset β)
    (hs : s.card = u.card) (ht : t.card = v.card)
    (hi : (s ∩ t).card = (u ∩ v).card) :
    ∃ f : α ↪ β ⊕ α,
      s.map f = u.map Function.Embedding.inl ∧
      t.map f = v.map Function.Embedding.inl ∧
      (∀ a, a ∉ s ∪ t → f a = Sum.inr a) ∧
      ∀ a b, f a = Sum.inl b → b ∈ u ∪ v := by
  obtain ⟨f, hfs, hft⟩ := exists_union_equiv s t u v hs ht hi
  refine ⟨attachEmbedding (s ∪ t) (u ∪ v) f, ?_, ?_, ?_, ?_⟩
  · exact attachEmbedding_map_subset f s u subset_union_left subset_union_left hfs
  · exact attachEmbedding_map_subset f t v subset_union_right subset_union_right hft
  · intro a ha
    exact attachEmbedding_of_notMem _ _ f ha
  · intro a b hab
    by_cases ha : a ∈ s ∪ t
    · have heq : (f ⟨a, ha⟩).val = b := by
        simpa only [attachEmbedding, Function.Embedding.coeFn_mk,
          dite_eq_left ha, Sum.inl.injEq] using hab
      exact heq ▸ (f ⟨a, ha⟩).property
    · rw [attachEmbedding_of_notMem _ _ f ha] at hab
      cases hab

end ExistenceOfSteinerSystems
