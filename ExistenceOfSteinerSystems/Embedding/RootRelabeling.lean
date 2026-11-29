/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Gluing.Vertex
import ExistenceOfSteinerSystems.Embedding.FinsetPairEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Extending root relabelings to fresh vertices

A bijection of root sets extends to an embedding of all vertices by adjoining a fresh
copy of every nonroot vertex. Subsets of the roots are transported along the bijection.

## Main statements

* `map_right_eq_map_left_of_equiv`: a root bijection carries each specified subset to its
  counterpart after gluing.
* `exists_embedding_map_pair`: a simultaneous relabeling of two roots extends to an embedding with
  fresh other vertices.
-/

public section

namespace SimpleGraph.VertexGluing

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
/-- A root bijection carries each specified subset to its counterpart after gluing. -/
lemma map_right_eq_map_left_of_equiv {s r : Finset α} {t u : Finset β}
    (e : s ≃ t) (hr : r ⊆ s) (hu : u ⊆ t)
    (hmem : ∀ x : s, (e x : β) ∈ u ↔ (x : α) ∈ r) :
    r.map (right s (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ t)))) =
      u.map (left s) := by
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
    rw [right_of_mem _ (hr ha)]
    exact Finset.mem_map.mpr ⟨e ⟨a, hr ha⟩, (hmem ⟨a, hr ha⟩).mpr ha, rfl⟩
  · intro hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨⟨a, ha⟩, he⟩ := e.surjective ⟨b, hu hb⟩
    refine Finset.mem_map.mpr ⟨a, (hmem ⟨a, ha⟩).mp (by simpa [he] using hb), ?_⟩
    rw [right_of_mem _ ha]
    exact congrArg (left s) (congrArg Subtype.val he)

/-- A simultaneous relabeling of two roots extends to an embedding with fresh other vertices. -/
lemma exists_embedding_map_pair {s t : Finset α} {u v : Finset β}
    (hs : s.card = u.card) (ht : t.card = v.card) (hi : (s ∩ t).card = (u ∩ v).card) :
    ∃ f : α ↪ Vertex β (s ∪ t),
      s.map f = u.map (left (s ∪ t)) ∧ t.map f = v.map (left (s ∪ t)) ∧
      ∀ x a, f x = left (s ∪ t) a → a ∈ u ∪ v := by
  obtain ⟨e, he₁, he₂⟩ := Finset.exists_equiv_union_mem_iff hs ht hi
  refine ⟨right (s ∪ t) (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ u ∪ v))),
    ?_, ?_, ?_⟩
  · exact map_right_eq_map_left_of_equiv e Finset.subset_union_left Finset.subset_union_left he₁
  · exact map_right_eq_map_left_of_equiv e Finset.subset_union_right Finset.subset_union_right he₂
  · intro x a h
    obtain ⟨hx, he⟩ := (right_eq_left_iff _ x a).mp h
    rw [← he]
    exact (e ⟨x, hx⟩).property

end SimpleGraph.VertexGluing
