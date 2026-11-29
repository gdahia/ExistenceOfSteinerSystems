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
# Attaching positive fake edges to prescribed pairs

## Main statements

* `exists_positive_fake_edge_signature`: the fixed two-root template in the signature interface
  used by refiners.
* `exists_uniform_rooted_positive_fake_edges`: the same finite template attaches to any pair.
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

/-- The same fixed finite template can be attached to any prescribed pair.
The number of fresh vertices is determined by `k` alone. -/
theorem exists_uniform_rooted_positive_fake_edges (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∀ e : Finset α, e.card = 2 →
      ∃ F : Finset (Finset (α ⊕ Fin N)),
        Pseudorandom.IsUniform F 2 ∧
        (∀ q ∈ F, ∃ v, Sum.inr v ∈ q) ∧
        HasPairEdgeSignature k (e.map Function.Embedding.inl) F := by
  classical
  obtain ⟨N, G, hG, hfresh, hsig, -⟩ := exists_positive_fake_edge_signature k hk
  refine ⟨N, ?_⟩
  intro e he
  let f : Fin 2 ≃ e := (Fintype.equivOfCardEq (by simpa using he.symm))
  let old : Fin 2 ↪ α := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ e))
  let g : (Fin 2 ⊕ Fin N) ↪ (α ⊕ Fin N) :=
    Function.Embedding.sumMap old (Function.Embedding.refl _)
  have hroot : ((univ : Finset (Fin 2)).map Function.Embedding.inl).map g =
      e.map Function.Embedding.inl := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨old a, (f a).property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨Sum.inl (f.symm ⟨a, ha⟩), ⟨f.symm ⟨a, ha⟩, rfl⟩, ?_⟩
      simp [g, old]
  refine ⟨G.map (mapEmbedding g).toEmbedding, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q, hqG, rfl⟩ := mem_map.mp hq
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hG q hqG
  · intro q hq
    obtain ⟨q, hqG, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh q hqG
    exact ⟨v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · simpa only [hroot] using hsig.map g

end ExistenceOfSteinerSystems
