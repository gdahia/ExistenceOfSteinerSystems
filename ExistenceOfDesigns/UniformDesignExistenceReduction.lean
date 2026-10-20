/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDesignAbsorption
public import ExistenceOfDesigns.UniformDesignPackingInput
public import ExistenceOfDesigns.UniformMultiplicityReserveInterface
public import ExistenceOfDesigns.UniformMultiplicityPackingReduction

/-! # Existence of designs from refined absorbers and multiplicity packings -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- The parameter order is absorber incidence, packing deletion tolerance,
absorber input tolerance, reserve leftover tolerance, then packing accuracy.
A single simple absorber handles the unused simple reserve at the end. -/
theorem eventually_exists_design_of_multiplicity_prerequisites
    (r k ℓ : ℕ) (hr : 0 < r) (hrk : r ≤ k) (hℓ : 1 ≤ ℓ)
    (habs : HasRefinedSparseAbsorbers r k)
    (hpack : ∀ C, HasRobustMultiplicityPackings r k ℓ C)
    (hres : ∀ C, HasMultiplicitySparseReserves r k ℓ C) :
    ∀ᶠ n : ℕ in atTop, IsMultiplicityAdmissible r k ℓ n →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsDesign r k ℓ := by
  classical
  obtain ⟨C, habs⟩ := habs
  obtain ⟨ε, hε, hpack⟩ := hpack C
  obtain ⟨ρ, hρ, habs⟩ := habs (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hres⟩ := hres (C + ℓ) (min ρ (ε / 2))
    (lt_min hρ (half_pos hε))
  filter_upwards [habs, hres, hpack η hη, eventually_ge_atTop r]
    with n hnabs hnres hnpack hnr
  intro hadm
  obtain ⟨R, hR, hRdeg, hfinish⟩ := hnres
  have hRρ : HasCodegreeBound r R (ρ * n) := hRdeg.mono_bound
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  have hRε : HasCodegreeBound r R ((ε / 2) * n) := hRdeg.mono_bound
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  obtain ⟨A, Z, hA, habs, hAdeg⟩ := hnabs R hR hRρ
  let m : Finset (Fin n) → ℕ := reservedMultiplicity ℓ (A ∪ R)
  have hm : ∀ e ∈ univ.powersetCard r, m e ≤ ℓ :=
    fun e _ => reservedMultiplicity_le ℓ (A ∪ R) e
  have hFdeg : HasCodegreeBound r (A ∪ R) (ε * n) := by
    convert hAdeg.union hRε using 1; ring
  have hmissing : ∀ s, s.card = r - 1 →
      (multiplicityDegree r univ (fun e => ℓ - m e) s : ℝ) ≤ ε * n :=
    reservedMultiplicity_defect_bound (by omega) (union_subset hA hR) hFdeg
  obtain ⟨P, hP, hPZ, hPusage, hleft⟩ := hnpack m hm hmissing Z habs.blocks_degree
  let l : Finset (Fin n) → ℕ := fun e => m e - subsetDegree P e
  have hl : ∀ e ∈ univ.powersetCard r, l e ≤ ℓ :=
    fun e he => (Nat.sub_le _ _).trans (hm e he)
  have hlmass : ∀ s, s.card = r - 1 → (multiplicityDegree r univ l s : ℝ) ≤ η * n :=
    hleft
  have hforbid : ∀ e : Finset (Fin n), e.card = r → subsetDegree (Z ∪ P) e ≤ C + ℓ := by
    intro e he
    have heE : e ∈ univ.powersetCard r := mem_powersetCard.mpr ⟨subset_univ _, he⟩
    exact (subsetDegree_union_le Z P e).trans
      (Nat.add_le_add (habs.blocks_degree e he) ((hPusage e heE).trans (hm e heE)))
  obtain ⟨U, Q, hU, hQ, hQavoid, hQusage⟩ := hfinish l hl hlmass (Z ∪ P) hforbid
  have hQZ : Disjoint Q Z := (disjoint_union_right.mp hQavoid).1
  have hPQ : Disjoint P Q := (disjoint_union_right.mp hQavoid).2.symm
  have hcomplete : IsMultiplicityDivisible r k (univ : Finset (Fin n)) (fun _ => ℓ) :=
    (isMultiplicityDivisible_complete_iff r k ℓ univ (by simpa using hnr)).mpr
      (by simpa using hadm)
  exact habs.complete_multiplicity hr hrk hℓ hA hR hcomplete U P Q hU hP hQ hPZ hQZ hPQ
    hPusage hQusage

end ExistenceOfDesigns.Uniform
