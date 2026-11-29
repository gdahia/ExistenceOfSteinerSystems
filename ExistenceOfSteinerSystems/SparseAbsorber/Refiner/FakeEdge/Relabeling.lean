/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multigraph
import ExistenceOfSteinerSystems.FiniteAbsorber.Size
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.FakeEdge.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relabeling positive fake edges

## Main statements

* `HasPairEdgeSignature.map`: pair residue signatures are preserved under injective relabeling.
* `exists_positive_fake_edge_signature`: the fixed two-root template in the signature interface
  used by refiners.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Pair residue signatures are preserved under injective relabeling. -/
lemma HasPairEdgeSignature.map {k : ℕ} {e : Finset α} {F : Finset (Finset α)}
    (h : HasPairEdgeSignature k e F) (f : α ↪ β) :
    HasPairEdgeSignature k (e.map f) (F.map (mapEmbedding f).toEmbedding) := by
  constructor
  · simpa only [card_map] using h.card
  · intro v
    by_cases hv : ∃ a, f a = v
    · obtain ⟨a, rfl⟩ := hv
      simpa only [degree_map_embedding, mem_map'] using h.degree a
    · have hnot : v ∉ e.map f := by
        intro hve
        obtain ⟨a, ha, hav⟩ := mem_map.mp hve
        exact hv ⟨a, hav⟩
      rw [degree_map_eq_zero_of_not_range F f v (fun a ha => hv ⟨a, ha⟩), ite_eq_right hnot]

/-- The fixed two-root template, in the signature interface used by refiners. It has at most
`k ^ 4` fresh vertices and at most `k ^ 5` edges. -/
theorem exists_positive_fake_edge_signature (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∃ F : Finset (Finset (Fin 2 ⊕ Fin N)),
      Pseudorandom.IsUniform F 2 ∧
      (∀ q ∈ F, ∃ v, Sum.inr v ∈ q) ∧
      HasPairEdgeSignature k ((univ : Finset (Fin 2)).map Function.Embedding.inl) F ∧
      N ≤ k ^ 4 ∧ F.card ≤ k ^ 5 := by
  obtain ⟨N, F, hF, hfresh, hcard, hdegree, hN, hFcard⟩ := exists_positive_fake_edge k hk
  refine ⟨N, F, hF, hfresh, ⟨hcard, ?_⟩, hN, hFcard⟩
  intro v
  simpa [mem_map] using hdegree v

end ExistenceOfSteinerSystems
