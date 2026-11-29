/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Switch.Splitting.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The intersection bound for quadratic switch blocks

Every quadratic block meets the distinguished zero block in at most two vertices,
because a monic quadratic has at most two roots.

## Main statements

* `card_inter_Q₁_Q₀_le_two`: every quadratic block meets the zero block in at most two vertices.
-/

public section

namespace SimpleGraph

open Polynomial

/-- An injectively indexed monic quadratic has at most two zeros. -/
private lemma card_filter_quadratic_le_two {ι F : Type*} [Fintype ι]
    [Field F] [DecidableEq F] {x : ι → F} (hx : Function.Injective x) (a d : F) :
    (Finset.univ.filter (fun i ↦ x i ^ 2 + a + d * x i = 0)).card ≤ 2 := by
  have hp : C (1 : F) * X ^ 2 + C d * X + C a ≠ 0 := by
    intro h
    exact one_ne_zero (by simpa only [leadingCoeff_quadratic one_ne_zero,
      leadingCoeff_zero] using congrArg leadingCoeff h : (1 : F) = 0)
  rw [← Finset.card_image_of_injective _ hx]
  refine (card_le_degree_of_subset_roots
    (p := C (1 : F) * X ^ 2 + C d * X + C a) ?_).trans natDegree_quadratic_le
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
  rw [mem_roots hp, IsRoot]
  simpa [add_comm, add_left_comm, add_assoc] using hi

namespace SplittingSwitch

/-- Every quadratic block meets the distinguished zero block in at most two vertices. -/
lemma card_inter_Q₁_Q₀_le_two (q : ℕ) (a d : ZMod (p q)) :
    (Q₁ q a d ∩ Q₀ q 0 0).card ≤ 2 := by
  rw [Q₁, Q₀, affineBlock_inter_zero]
  exact (Finset.card_image_le).trans
    (card_filter_quadratic_le_two (coordinate_injective q) a d)

end SplittingSwitch

end SimpleGraph
