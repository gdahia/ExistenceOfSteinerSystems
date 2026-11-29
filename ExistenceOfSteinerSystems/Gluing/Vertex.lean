/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Gluing finite vertex sets along a specified subset

The vertices outside the shared subset are added as a disjoint summand.
The two embeddings identify exactly the specified vertices.

## Main definitions

* `Vertex`: the ambient vertices after attaching the second vertex set along `s`.
* `left`, `right`: the embeddings of the two vertex sets.

## Main statements

* `card_vertex`: gluing keeps the first vertices and the second vertices outside the root.
-/

public section

namespace SimpleGraph.VertexGluing

variable {α β : Type*} [DecidableEq β]

/-- The ambient vertices after attaching the second vertex set along `s`. -/
abbrev Vertex (α : Type*) (s : Finset β) := α ⊕ {b : β // b ∉ s}

/-- The first vertex set is retained as the left summand. -/
@[expose]
def left (s : Finset β) : α ↪ Vertex α s := Function.Embedding.inl

/-- Vertices of `s` are identified using `f`; all other vertices are new. -/
@[expose]
def right (s : Finset β) (f : s ↪ α) : β ↪ Vertex α s where
  toFun b := if hb : b ∈ s then Sum.inl (f ⟨b, hb⟩) else Sum.inr ⟨b, hb⟩
  inj' := by
    intro b c h
    have hf := f.injective
    grind

@[simp] lemma right_of_mem {s : Finset β} (f : s ↪ α) {b : β} (hb : b ∈ s) :
    right s f b = left s (f ⟨b, hb⟩) := by
  simp [right, left, hb]

lemma right_eq_left_iff {s : Finset β} (f : s ↪ α) (b : β) (a : α) :
    right s f b = left s a ↔ ∃ hb : b ∈ s, f ⟨b, hb⟩ = a := by
  simp only [right, left, Function.Embedding.coeFn_mk, Function.Embedding.inl_apply]
  grind

/-- Gluing retains all first vertices and exactly the second vertices outside the root. -/
lemma card_vertex [Fintype α] [Fintype β] (s : Finset β) :
    Fintype.card (Vertex α s) = Fintype.card α + (Fintype.card β - s.card) := by
  simp [Vertex, Fintype.card_subtype_compl]

end SimpleGraph.VertexGluing
