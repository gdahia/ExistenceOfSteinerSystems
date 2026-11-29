/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Absorber
import ExistenceOfSteinerSystems.Reserve.Covering
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Reduction to an absorber and a packing outside it

Choose a reserve that covers all leftovers of maximum degree at most
`n / (32 * k ^ 4 * m ^ k ^ 2)`. An absorber for that reserve, together with a packing outside
both whose leftover has such a small maximum degree, then gives an exact Steiner system.

The existence of that absorber and that packing is not asserted here.

## Main statements

* `exists_absorption_reserve_of_divisible`: for `n ≥ (k * m) ^ (4 * k ^ 2)`, the reserve and
  Haxell's covering argument reduce existence to an absorber and a packing outside it and the
  reserve.
* `exists_absorption_reserve`: the same under the congruence hypothesis.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- The probabilistic reserve and Haxell covering arguments reduce exact existence on
`n ≥ (k * m) ^ (4 * k ^ 2)` vertices to constructing an absorber and a packing outside it and the
reserve whose leftover has maximum degree at most `n / (32 * k ^ 4 * m ^ k ^ 2)`. -/
theorem exists_absorption_reserve_of_divisible {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hn : (k * m) ^ (4 * k ^ 2) ≤ n) :
    ∃ R : Finset (Finset (Fin n)),
      R ⊆ univ.powersetCard 2 ∧
      (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
      ∀ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 →
        IsAbsorber k A R →
        ∀ P B, IsPairDecomposition k P B → P ⊆ univ.powersetCard 2 \ (A ∪ R) →
          (∀ v, (Pseudorandom.degree ((univ.powersetCard 2 \ (A ∪ R)) \ P) v : ℝ) ≤
            n / (32 * k ^ 4 * m ^ k ^ 2)) →
          IsPairDivisible k ((univ : Finset (Fin n)).powersetCard 2) →
          ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  obtain ⟨R, hR, hRdeg, hcover⟩ := exists_reserve_covering_all_sparse_leftovers hk hm hn
  refine ⟨R, hR, hRdeg, ?_⟩
  intro A hAE hA P B hP hPE hleave hdvd
  let E := (univ : Finset (Fin n)).powersetCard 2
  let L := (E \ (A ∪ R)) \ P
  have hLE : L ⊆ E := sdiff_subset.trans sdiff_subset
  have hLR : Disjoint L R := by
    apply disjoint_left.mpr
    intro e heL heR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp heL).1).2 (mem_union_right _ heR)
  obtain ⟨Q, C, hLQ, hQE, hQ⟩ := hcover L hLE hLR hleave
  have hRE : R ⊆ E \ A := by
    intro e heR
    exact mem_sdiff.mpr ⟨hR heR, fun heA => disjoint_left.mp hA.1 heA heR⟩
  obtain ⟨D, hD⟩ := hA.decompose_of_reserve_completion (by omega)
    hdvd hAE hRE hP hPE hQ hLQ hQE
  exact ⟨blockHypergraph D, rfl, hD.isSteinerSystem (by omega)⟩

/-- The reserve reduction under the stronger congruence hypothesis. -/
theorem exists_absorption_reserve {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hn : (k * m) ^ (4 * k ^ 2) ≤ n) :
    ∃ R : Finset (Finset (Fin n)),
      R ⊆ univ.powersetCard 2 ∧
      (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
      ∀ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 →
        IsAbsorber k A R →
        ∀ P B, IsPairDecomposition k P B → P ⊆ univ.powersetCard 2 \ (A ∪ R) →
          (∀ v, (Pseudorandom.degree ((univ.powersetCard 2 \ (A ∪ R)) \ P) v : ℝ) ≤
            n / (32 * k ^ 4 * m ^ k ^ 2)) →
          k * (k - 1) ∣ n - 1 →
          ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  obtain ⟨R, hR, hRdeg, hfinish⟩ := exists_absorption_reserve_of_divisible hk hm hn
  refine ⟨R, hR, hRdeg, ?_⟩
  intro A hAE hA P B hP hPE hleave hdvd
  exact hfinish A hAE hA P B hP hPE hleave (complete_isPairDivisible hdvd)

end ExistenceOfSteinerSystems
