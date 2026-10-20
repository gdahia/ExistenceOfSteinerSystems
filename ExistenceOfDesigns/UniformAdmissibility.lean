/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDivisibility

/-! # Admissible orders for uniform Steiner systems -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- The necessary binomial divisibility conditions for an `S(r,k,n)`. -/
def IsAdmissible (r k n : ℕ) : Prop :=
  ∀ i < r, (k-i).choose (r-i) ∣ (n-i).choose (r-i)

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Admissibility is precisely divisibility of the complete uniform hypergraph. -/
theorem isDivisible_complete_iff {r k : ℕ} (hrn : r ≤ Fintype.card α) :
    IsDivisible r k ((univ : Finset α).powersetCard r) ↔
      IsAdmissible r k (Fintype.card α) := by
  constructor
  · intro h i hi
    obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq
      (s := (univ : Finset α)) (n := i) (by simpa using hi.le.trans hrn)
    have hd := h s (by omega)
    rw [subsetDegree_powersetCard r univ s hs (by omega), hcard, card_univ] at hd
    exact hd
  · intro h s hs
    rw [subsetDegree_powersetCard r univ s (subset_univ s) hs.le, card_univ]
    exact h s.card hs

/-- A decomposition of the complete hypergraph forces admissibility. -/
theorem IsDecomposition.isAdmissible {r k : ℕ} {B : Finset (Finset α)}
    (h : IsDecomposition r k (univ.powersetCard r) B)
    (hr : 0 < r) (hrk : r ≤ k) (hrn : r ≤ Fintype.card α) :
    IsAdmissible r k (Fintype.card α) :=
  (isDivisible_complete_iff hrn).mp (h.isDivisible hr hrk)

end ExistenceOfDesigns.Uniform
