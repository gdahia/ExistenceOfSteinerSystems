/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformSteinerSystem
public import ExistenceOfDesigns.UniformAdmissibility
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact constructions at strength one and when strength equals block size -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- Product fibers partition the vertices into equally sized blocks. -/
lemma product_fiber_decomposition (k m : ℕ) :
    IsDecomposition 1 k ((univ : Finset (Fin k × Fin m)).powersetCard 1)
      (univ.image (fun j : Fin m => (univ : Finset (Fin k)).product {j})) := by
  classical
  apply IsDecomposition.of_unique_cover
  · intro e he
    exact (mem_powersetCard.mp he).2
  · intro b hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    simp
  · intro b hb e he
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
  · intro e he
    obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp he).2
    refine ⟨(univ : Finset (Fin k)).product {x.2}, ⟨?_, ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨x.2, mem_univ _, rfl⟩
    · simp
    · rintro b ⟨hb, hxb⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      have hj : x.2 = j := mem_singleton.mp (mem_product.mp (hxb (mem_singleton_self x))).2
      rw [hj]

/-- Divisibility is sufficient at strength one, at every order. -/
theorem exists_decomposition_one (k n : ℕ) (hkn : k ∣ n) :
    ∃ B : Finset (Finset (Fin n)), IsDecomposition 1 k (univ.powersetCard 1) B := by
  classical
  obtain ⟨m, rfl⟩ := hkn
  have h := (product_fiber_decomposition k m).map finProdFinEquiv.toEmbedding
  have heq : ((univ : Finset (Fin k × Fin m)).powersetCard 1).map
      (mapEmbedding finProdFinEquiv.toEmbedding).toEmbedding =
        (univ : Finset (Fin (k*m))).powersetCard 1 := by
    rw [← powersetCard_map]
    simp
  rw [heq] at h
  exact ⟨_, h⟩

end ExistenceOfDesigns.Uniform

namespace Hypergraph

/-- At strength one, partitioning the vertices is the whole existence problem. -/
theorem exists_isSteinerSystemOf_one (k n : ℕ) (hk : 0 < k)
    (hadm : ExistenceOfDesigns.Uniform.IsAdmissible 1 k n) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystemOf 1 k := by
  have hkn : k ∣ n := by simpa using hadm 0 (by decide)
  obtain ⟨B, hB⟩ := ExistenceOfDesigns.Uniform.exists_decomposition_one k n hkn
  exact ⟨ExistenceOfDesigns.blockHypergraph B, rfl, hB.isSteinerSystemOf (by decide) hk⟩

/-- When strength equals block size, all subsets are the required blocks. -/
theorem exists_isSteinerSystemOf_self (r n : ℕ) (hr : 0 < r) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystemOf r r := by
  let B := (Finset.univ : Finset (Fin n)).powersetCard r
  have hB : Pseudorandom.IsUniform B r := fun e he => (Finset.mem_powersetCard.mp he).2
  exact ⟨ExistenceOfDesigns.blockHypergraph B, rfl,
    (ExistenceOfDesigns.Uniform.IsDecomposition.self hB).isSteinerSystemOf hr le_rfl⟩

end Hypergraph
