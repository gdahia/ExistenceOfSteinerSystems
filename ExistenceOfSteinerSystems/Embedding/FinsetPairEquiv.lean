/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relabeling two finite sets with a prescribed intersection

Two pairs of finite sets with matching sizes and intersection sizes admit a bijection
of their unions carrying each set to its counterpart.

## Main definitions

* `unionEquivSum`: the partition of a union into its left-only, common and right-only vertices.
* `pairEquiv`: the relabeling of each of the three parts of a pair of finite sets.

## Main statements

* `exists_equiv_union_mem_iff`: matching sizes and intersection sizes give a simultaneous
  relabeling.
-/

public section

namespace Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Partition a union into its left-only, common, and right-only vertices. -/
def unionEquivSum (s t : Finset α) : ↥(s ∪ t) ≃ ↥(s \ t) ⊕ (↥(s ∩ t) ⊕ ↥(t \ s)) where
  toFun := fun ⟨x, hx⟩ ↦
    if hs : x ∈ s then
      if ht : x ∈ t then Sum.inr (Sum.inl ⟨x, by simp [hs, ht]⟩)
      else Sum.inl ⟨x, by simp [hs, ht]⟩
    else Sum.inr (Sum.inr ⟨x, by grind⟩)
  invFun := fun
    | Sum.inl ⟨x, hx⟩ => ⟨x, by grind⟩
    | Sum.inr (Sum.inl ⟨x, hx⟩) => ⟨x, by grind⟩
    | Sum.inr (Sum.inr ⟨x, hx⟩) => ⟨x, by grind⟩
  left_inv := by
    rintro ⟨x, hx⟩
    grind
  right_inv := by
    rintro (⟨x, hx⟩ | (⟨x, hx⟩ | ⟨x, hx⟩)) <;> grind

/-- Relabel each of the three parts of a pair of finite sets. -/
def pairEquiv {s t : Finset α} {u v : Finset β}
    (el : ↥(s \ t) ≃ ↥(u \ v)) (ec : ↥(s ∩ t) ≃ ↥(u ∩ v))
    (er : ↥(t \ s) ≃ ↥(v \ u)) : ↥(s ∪ t) ≃ ↥(u ∪ v) :=
  (unionEquivSum s t).trans
    ((el.sumCongr (ec.sumCongr er)).trans (unionEquivSum u v).symm)

private lemma pairEquiv_mem_left_iff {s t : Finset α} {u v : Finset β}
    (el : ↥(s \ t) ≃ ↥(u \ v)) (ec : ↥(s ∩ t) ≃ ↥(u ∩ v))
    (er : ↥(t \ s) ≃ ↥(v \ u)) (x : ↥(s ∪ t)) :
    (pairEquiv el ec er x : β) ∈ u ↔ (x : α) ∈ s := by
  obtain ⟨z, rfl⟩ := (unionEquivSum s t).symm.surjective x
  rcases z with z | (z | z) <;>
    simp only [pairEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      unionEquivSum, Equiv.coe_fn_symm_mk]
  all_goals grind

private lemma pairEquiv_mem_right_iff {s t : Finset α} {u v : Finset β}
    (el : ↥(s \ t) ≃ ↥(u \ v)) (ec : ↥(s ∩ t) ≃ ↥(u ∩ v))
    (er : ↥(t \ s) ≃ ↥(v \ u)) (x : ↥(s ∪ t)) :
    (pairEquiv el ec er x : β) ∈ v ↔ (x : α) ∈ t := by
  obtain ⟨z, rfl⟩ := (unionEquivSum s t).symm.surjective x
  rcases z with z | (z | z) <;>
    simp only [pairEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      unionEquivSum, Equiv.coe_fn_symm_mk]
  all_goals grind

/-- Matching cardinalities and intersection cardinalities give a simultaneous relabeling. -/
lemma exists_equiv_union_mem_iff {s t : Finset α} {u v : Finset β}
    (hs : s.card = u.card) (ht : t.card = v.card) (hi : (s ∩ t).card = (u ∩ v).card) :
    ∃ e : ↥(s ∪ t) ≃ ↥(u ∪ v),
      (∀ x, (e x : β) ∈ u ↔ (x : α) ∈ s) ∧
      (∀ x, (e x : β) ∈ v ↔ (x : α) ∈ t) := by
  have hl : (s \ t).card = (u \ v).card := by
    simp [card_sdiff, inter_comm, hs, hi]
  have hr : (t \ s).card = (v \ u).card := by
    simp [card_sdiff, ht, hi]
  refine ⟨pairEquiv (equivOfCardEq hl) (equivOfCardEq hi) (equivOfCardEq hr), ?_, ?_⟩
  · exact pairEquiv_mem_left_iff _ _ _
  · exact pairEquiv_mem_right_iff _ _ _

end Finset
