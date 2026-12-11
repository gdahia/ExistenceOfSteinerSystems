/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Flattening finite extensions

A nested pair of finite extensions is a single finite extension, fixing the
original vertices. Graphs and block families can be transported along it.

## Main definitions

* `flattenExtension`: the equivalence flattening two extensions while fixing the old vertices.

## Main statements

* `flattenExtension_fresh`: flattening sends every new vertex to a new vertex.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable (α : Type*) (N M : ℕ)

/-- Flatten two extensions while fixing the old vertices. -/
@[expose] def flattenExtension : (α ⊕ Fin N) ⊕ Fin M ≃ α ⊕ Fin (N + M) :=
  (Equiv.sumAssoc α (Fin N) (Fin M)).trans (Equiv.sumCongr (Equiv.refl α) finSumFinEquiv)

variable {α} in
@[simp] private lemma flattenExtension_old (a : α) :
    flattenExtension α N M (Sum.inl (Sum.inl a)) = Sum.inl a := rfl

variable {α} in
lemma flattenExtension_map_old (s : Finset α) :
    ((s.map Function.Embedding.inl).map Function.Embedding.inl).map
      (flattenExtension α N M).toEmbedding = s.map Function.Embedding.inl := by
  rw [map_map, map_map]
  rfl

variable {α N M} in
lemma flattenExtension_fresh {x : (α ⊕ Fin N) ⊕ Fin M}
    (hx : ∀ a, x ≠ Sum.inl (Sum.inl a)) :
    ∃ v, flattenExtension α N M x = Sum.inr v := by
  rcases x with (a | b) | c
  · exact False.elim (hx a rfl)
  · exact ⟨finSumFinEquiv (Sum.inl b), rfl⟩
  · exact ⟨finSumFinEquiv (Sum.inr c), rfl⟩

end ExistenceOfSteinerSystems
