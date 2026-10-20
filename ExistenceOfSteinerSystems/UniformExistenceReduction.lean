/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformProofObligations
public import ExistenceOfSteinerSystems.UniformAdmissibility
public import ExistenceOfSteinerSystems.UniformSteinerSystem

/-! # Assembly of the uniform existence proof

Reserve density is chosen after the absorber and packing tolerances, while
packing accuracy is chosen after the reserve. This order avoids circular
asymptotic parameter choices.
-/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter

/-- Sparse absorbers, reserves and robust packings imply existence at every
sufficiently large admissible order. -/
theorem eventually_exists_of_absorbers_reserves_packings
    (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (habs : HasSparseAbsorbers r k) (hres : HasSparseReserves r k)
    (hpack : HasRobustCliquePackings r k) :
    ∀ᶠ n : ℕ in atTop, IsAdmissible r k n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystemOf r k := by
  obtain ⟨ε, hε, hpack⟩ := hpack
  obtain ⟨ρ, hρ, habs⟩ := habs (ε/2) (half_pos hε)
  obtain ⟨η, hη, hres⟩ := hres (min ρ (ε/2)) (lt_min hρ (half_pos hε))
  filter_upwards [habs, hres, hpack η hη, eventually_ge_atTop r]
    with n hnabs hnres hnpack hnr
  intro hadm
  obtain ⟨R, hRE, hRdeg, hcomplete⟩ := hnres
  have hRρ : HasCodegreeBound r R (ρ*n) := hRdeg.mono_bound
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  have hRε : HasCodegreeBound r R ((ε/2)*n) := hRdeg.mono_bound
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  obtain ⟨A, hAE, hA, hAdeg⟩ := hnabs R hRE hRρ
  have hFdeg : HasCodegreeBound r (A ∪ R) (ε*n) := by
    convert hAdeg.union hRε using 1 <;> ring
  obtain ⟨P, B, hPE, hP, hleave⟩ := hnpack (A ∪ R) (union_subset hAE hRE) hFdeg
  let E := (univ : Finset (Fin n)).powersetCard r
  let L := (E \ (A ∪ R)) \ P
  have hLE : L ⊆ E := sdiff_subset.trans sdiff_subset
  have hLR : Disjoint L R := by
    apply disjoint_left.mpr
    intro e heL heR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp heL).1).2 (mem_union_right _ heR)
  obtain ⟨Q, C, hLQ, hQE, hQ⟩ := hcomplete L hLE hLR hleave
  have hRA : R ⊆ E \ A := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨hRE he, fun heA => disjoint_left.mp hA.1 heA he⟩
  have hdiv : IsDivisible r k E :=
    (isDivisible_complete_iff (α := Fin n) (by simpa using hnr)).mpr (by simpa using hadm)
  obtain ⟨D, hD⟩ := hA.decompose_of_reserve_completion hr hrk hdiv hAE hRA
    hP hPE hQ hLQ hQE
  exact ⟨blockHypergraph D, rfl, hD.isSteinerSystemOf hr hrk⟩

end SteinerSystems.Uniform
