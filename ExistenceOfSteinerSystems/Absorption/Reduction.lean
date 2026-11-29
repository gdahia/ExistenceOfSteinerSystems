/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Absorber
public import Mathlib.Order.Filter.AtTopBot.Defs
import ExistenceOfSteinerSystems.Reserve.Covering
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Reduction to an absorber and a packing outside it

Choose a reserve that covers all sufficiently sparse leftovers. An absorber
for that reserve, together with a packing outside both whose leftover has
small maximum degree, then gives an exact Steiner system.

The existence of that absorber and that packing is not asserted here.

## Main statements

* `eventually_exists_absorption_reserve_of_divisible`: the reserve and Haxell's covering argument
  reduce existence to an absorber and a packing outside it and the reserve.
* `eventually_exists_absorption_reserve`: the same under the congruence hypothesis.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Filter

/-- The probabilistic reserve and Haxell covering arguments reduce exact existence
to constructing an absorber and an appropriate packing outside it and the reserve. -/
theorem eventually_exists_absorption_reserve_of_divisible
    (k m : ℕ) (hk : 3 ≤ k) (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∃ R : Finset (Finset (Fin n)),
        R ⊆ univ.powersetCard 2 ∧
        (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
        ∀ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 →
          IsAbsorber k A R →
          ∀ P B, IsPairDecomposition k P B → P ⊆ univ.powersetCard 2 \ (A ∪ R) →
            (∀ v, (Pseudorandom.degree ((univ.powersetCard 2 \ (A ∪ R)) \ P) v : ℝ) ≤ η * n) →
            IsPairDivisible k ((univ : Finset (Fin n)).powersetCard 2) →
            ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  obtain ⟨η, hη, hreserve⟩ :=
    eventually_exists_reserve_covering_all_sparse_leftovers k m hk hm
  refine ⟨η, hη, ?_⟩
  filter_upwards [hreserve] with n hn
  obtain ⟨R, hR, hRdeg, hcover⟩ := hn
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

/-- The original reserve conclusion under the stronger congruence hypothesis. -/
theorem eventually_exists_absorption_reserve
    (k m : ℕ) (hk : 3 ≤ k) (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∃ R : Finset (Finset (Fin n)),
        R ⊆ univ.powersetCard 2 ∧
        (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
        ∀ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 →
          IsAbsorber k A R →
          ∀ P B, IsPairDecomposition k P B → P ⊆ univ.powersetCard 2 \ (A ∪ R) →
            (∀ v, (Pseudorandom.degree ((univ.powersetCard 2 \ (A ∪ R)) \ P) v : ℝ)
              ≤ η * n) →
            k * (k - 1) ∣ n - 1 →
            ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  obtain ⟨η,hη,hreserve⟩ := eventually_exists_absorption_reserve_of_divisible k m hk hm
  refine ⟨η,hη,?_⟩
  filter_upwards [hreserve] with n hn
  obtain ⟨R,hR,hRdeg,hfinish⟩ := hn
  refine ⟨R,hR,hRdeg,?_⟩
  intro A hAE hA P B hP hPE hleave hdvd
  exact hfinish A hAE hA P B hP hPE hleave (complete_isPairDivisible hdvd)

end ExistenceOfSteinerSystems
