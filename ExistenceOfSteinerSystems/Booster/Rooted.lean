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
# Attaching boosters to prescribed cliques

Identify the root of a finite gadget with a prescribed clique and place all
other vertices in a fresh summand. Every booster edge then contains a fresh
vertex, so the entire original vertex set remains independent.

## Main definitions

* `attachEmbedding`: glue a finite root to an equally sized target, keeping other vertices fresh.

## Main statements

* `IsOrthogonalBooster.attach`: attaching a booster along its root leaves the original vertices
  independent.
* `exists_rooted_orthogonal_booster`: a prescribed clique has a booster whose other vertices are
  fresh and indexed by `Fin k × ZMod p` for a prime `p ≤ 2 * k`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [DecidableEq α]

/-- Glue a finite root to an equally sized target, keeping other vertices fresh. -/
@[expose] def attachEmbedding (s : Finset α) (t : Finset β) (f : s ≃ t) : α ↪ β ⊕ α where
  toFun a := if ha : a ∈ s then Sum.inl (f ⟨a, ha⟩).val else Sum.inr a
  inj' := by
    intro a b hab
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · simp only [dite_eq_left ha, dite_eq_left hb, Sum.inl.injEq] at hab
      exact congrArg Subtype.val (f.injective (Subtype.ext hab))
    · simp only [dite_eq_left ha, dite_eq_right hb, Sum.inl_ne_inr] at hab
    · simp only [dite_eq_right ha, dite_eq_left hb, Sum.inr_ne_inl] at hab
    · simpa only [dite_eq_right ha, dite_eq_right hb, Sum.inr.injEq] using hab

lemma attachEmbedding_of_notMem (s : Finset α) (t : Finset β) (f : s ≃ t)
    {a : α} (ha : a ∉ s) : attachEmbedding s t f a = Sum.inr a := by
  simp [attachEmbedding, ha]

private lemma attachEmbedding_root (s : Finset α) (t : Finset β) (f : s ≃ t) :
    s.map (attachEmbedding s t f) = t.map Function.Embedding.inl := by
  apply subset_antisymm
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    refine mem_map.mpr ⟨(f ⟨a, ha⟩).val, (f ⟨a, ha⟩).property, ?_⟩
    simp [attachEmbedding, ha]
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    let a := f.symm ⟨b, hb⟩
    refine mem_map.mpr ⟨a.val, a.property, ?_⟩
    simp [attachEmbedding, a.property, a]

variable [DecidableEq β]

/-- Attaching a booster along its root leaves all original vertices independent. -/
theorem IsOrthogonalBooster.attach {k : ℕ} {s : Finset α} {A : Finset (Finset α)}
    (h : IsOrthogonalBooster k s A) (t : Finset β) (f : s ≃ t) :
    let g := attachEmbedding s t f
    IsOrthogonalBooster k (t.map Function.Embedding.inl)
        (A.map (mapEmbedding g).toEmbedding) ∧
      ∀ e ∈ A.map (mapEmbedding g).toEmbedding, ∃ v, Sum.inr v ∈ e := by
  intro g
  constructor
  · have hg := h.map g
    rw [attachEmbedding_root] at hg
    exact hg
  · intro e he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    have hnot : ¬e ⊆ s := by
      intro hes
      obtain ⟨B, hB⟩ := h.off
      exact disjoint_left.mp h.disjoint heA
        (mem_powersetCard.mpr ⟨hes, hB.uniform_pairs e heA⟩)
    obtain ⟨v, hve, hvs⟩ := not_subset.mp hnot
    refine ⟨v, mem_map.mpr ⟨v, hve, ?_⟩⟩
    exact attachEmbedding_of_notMem s t f hvs

/-- A prescribed clique has a finite booster using only fresh vertices outside
the clique. The ambient original type need not itself be finite. -/
theorem exists_rooted_orthogonal_booster (k : ℕ) (hk : 3 ≤ k)
    (t : Finset β) (ht : t.card = k) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * k ∧
      ∃ A : Finset (Finset (β ⊕ (Fin k × ZMod p))),
        IsOrthogonalBooster k (t.map Function.Embedding.inl) A ∧
          ∀ e ∈ A, ∃ v, Sum.inr v ∈ e := by
  classical
  obtain ⟨p, hp, hpk, s, A, hA⟩ := exists_orthogonal_booster k hk
  let f : s ≃ t := Finset.equivOfCardEq (hA.root_card.trans ht.symm)
  exact ⟨p, hp, hpk, _, hA.attach t f⟩

end ExistenceOfSteinerSystems
