/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformMultiplicityPackingReduction
public import ExistenceOfSteinerSystems.UniformForbiddenCliquePacking

/-! # Robust approximate packing with arbitrary fixed multiplicity

A locally sparse deletion from any fixed number of copies of the complete
uniform hypergraph has an approximate decomposition into distinct blocks.
The blocks may also be required to avoid any fixed-incidence forbidden family.
-/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter

/-- The zero-multiplicity case has the empty packing. -/
lemma has_robust_multiplicity_packings_zero (r k C : ℕ) :
    HasRobustMultiplicityPackings r k 0 C := by
  classical
  refine ⟨1, by norm_num, ?_⟩
  intro η hη
  apply Filter.Eventually.of_forall
  intro n m hm _ Z _
  refine ⟨∅, empty_subset _, disjoint_empty_left Z, ?_, ?_⟩
  · intro e _
    simp [subsetDegree]
  · intro s _
    have hz : localPackingDeficit (univ.powersetCard r) m ∅ s = 0 := by
      apply sum_eq_zero
      intro e he
      have hm0 : m e = 0 := Nat.eq_zero_of_le_zero (hm e (mem_filter.mp he).1)
      simp [hm0]
    rw [hz, Nat.cast_zero]
    exact mul_nonneg hη.le (Nat.cast_nonneg n)

/-- **Robust multiplicity packing.** For fixed `2 ≤ r < k`, multiplicity `ℓ`,
and forbidden incidence bound `C`, there is a positive deletion tolerance that
works for every desired local leftover accuracy. Selected `k`-blocks are distinct,
avoid the forbidden family, and respect every edge's available multiplicity. -/
theorem has_robust_multiplicity_packings (r k ℓ C : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    HasRobustMultiplicityPackings r k ℓ C := by
  by_cases hℓ : ℓ = 0
  · subst ℓ
    exact has_robust_multiplicity_packings_zero r k C
  · exact (has_forbidden_robust_clique_packings r k hr hk (C + ℓ)).toMultiplicity
      (by omega) hk.le (Nat.pos_of_ne_zero hℓ)

/-- In particular, the complete multihypergraph has a packing by distinct blocks
with arbitrarily small local deficit, while avoiding bounded-incidence blocks. -/
theorem eventually_exists_complete_multiplicity_packing
    (r k ℓ C : ℕ) (hr : 2 ≤ r) (hk : r < k) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Z : Finset (Finset (Fin n)), (∀ e, e.card = r → subsetDegree Z e ≤ C) →
      ∃ B : Finset (Finset (Fin n)), B ⊆ univ.powersetCard k ∧ Disjoint B Z ∧
        (∀ e ∈ univ.powersetCard r, subsetDegree B e ≤ ℓ) ∧
        ∀ s, s.card = r - 1 →
          (localPackingDeficit (univ.powersetCard r) (fun _ => ℓ) B s : ℝ) ≤ η * n := by
  obtain ⟨ε, hε, hpack⟩ := has_robust_multiplicity_packings r k ℓ C hr hk
  filter_upwards [hpack η hη] with n hn
  intro Z hZ
  exact hn (fun _ => ℓ) (fun _ _ => le_rfl) (by
    intro s _
    simp only [multiplicityDegree, Nat.sub_self, sum_const_zero, Nat.cast_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg n)) Z hZ

end SteinerSystems.Uniform
