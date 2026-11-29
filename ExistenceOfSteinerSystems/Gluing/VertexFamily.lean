/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Simultaneous attachment of finite vertex sets

Each indexed copy receives its own fresh nonroot vertices. Different copies can meet only
in the old vertex set. This is the vertex construction for the finite absorber.

## Main definitions

* `Vertex`: old vertices and separately indexed fresh vertices for every attached copy.
* `left`, `right`: the embeddings of the old vertices and of each attached copy.

## Main statements

* `right_mem_range_left_iff`: an attached vertex is old exactly when it belongs to its root.
* `card_vertex`: each copy contributes precisely its nonroot vertices.
-/

public section

namespace SimpleGraph.VertexFamilyGluing

variable {α β ι : Type*} [DecidableEq β]

/-- Old vertices and separately indexed fresh vertices for every attached copy. -/
abbrev Vertex (α : Type*) (s : ι → Finset β) := α ⊕ Σ i, {b : β // b ∉ s i}

/-- The old vertices are retained as the left summand. -/
@[expose]
def left (s : ι → Finset β) : α ↪ Vertex α s := Function.Embedding.inl

/-- Attach the root of copy `i` using `f i` and give its other vertices the tag `i`. -/
@[expose]
def right (s : ι → Finset β) (f : ∀ i, s i ↪ α) (i : ι) : β ↪ Vertex α s where
  toFun b := if hb : b ∈ s i then Sum.inl (f i ⟨b, hb⟩) else Sum.inr ⟨i, b, hb⟩
  inj' := by
    intro b c h
    have hf := (f i).injective
    grind

@[simp] lemma right_of_mem {s : ι → Finset β} (f : ∀ i, s i ↪ α)
    (i : ι) {b : β} (hb : b ∈ s i) : right s f i b = left s (f i ⟨b, hb⟩) := by
  simp [right, left, hb]

private lemma right_eq_left_iff {s : ι → Finset β} (f : ∀ i, s i ↪ α) (i : ι) (b : β) (a : α) :
    right s f i b = left s a ↔ ∃ hb : b ∈ s i, f i ⟨b, hb⟩ = a := by
  simp only [right, left, Function.Embedding.coeFn_mk, Function.Embedding.inl_apply]
  grind

/-- Different attached copies intersect only at their identified root vertices. -/
lemma right_eq_right_iff_of_ne {s : ι → Finset β} (f : ∀ i, s i ↪ α)
    {i j : ι} (hij : i ≠ j) (b c : β) :
    right s f i b = right s f j c ↔
      ∃ (hb : b ∈ s i) (hc : c ∈ s j), f i ⟨b, hb⟩ = f j ⟨c, hc⟩ := by
  simp only [right, Function.Embedding.coeFn_mk]
  grind

/-- An attached vertex lies in the old vertex set exactly when it belongs to its root. -/
lemma right_mem_range_left_iff {s : ι → Finset β} (f : ∀ i, s i ↪ α) (i : ι) (b : β) :
    right s f i b ∈ Set.range (left s) ↔ b ∈ s i := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hb, _⟩ := (right_eq_left_iff f i b a).mp ha.symm
    exact hb
  · intro hb
    exact ⟨f i ⟨b, hb⟩, (right_of_mem f i hb).symm⟩

/-- The root of an attached copy is the prescribed finite set of old vertices. -/
lemma map_root_eq_map_left {s : ι → Finset β} (f : ∀ i, s i ↪ α)
    (i : ι) {t : Finset α} (ht : Set.range (f i) = (t : Set α)) :
    (s i).map (right s f i) = t.map (left s) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    rw [right_of_mem f i hb]
    apply Finset.mem_map.mpr
    refine ⟨f i ⟨b, hb⟩, ?_, rfl⟩
    change f i ⟨b, hb⟩ ∈ (t : Set α)
    rw [← ht]
    exact ⟨⟨b, hb⟩, rfl⟩
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
    change a ∈ (t : Set α) at ha
    rw [← ht] at ha
    obtain ⟨⟨b, hb⟩, rfl⟩ := ha
    exact Finset.mem_map.mpr ⟨b, hb, right_of_mem f i hb⟩

/-- Each copy contributes precisely its nonroot vertices. -/
lemma card_vertex [Fintype α] [Fintype β] [Fintype ι] (s : ι → Finset β) :
    Fintype.card (Vertex α s) = Fintype.card α + ∑ i, (Fintype.card β - (s i).card) := by
  simp [Vertex, Fintype.card_subtype_compl]

end SimpleGraph.VertexFamilyGluing
