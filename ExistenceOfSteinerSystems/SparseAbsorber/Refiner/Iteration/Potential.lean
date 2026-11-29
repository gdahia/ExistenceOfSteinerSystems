/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.LoadSum
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A finite potential for refinement degree loads

## Main definitions

* `refinerPotential`: the sum over stages of the smaller of the growing and decaying bounds.

## Main statements

* `refinerPotential_le`: the potential is at most `ε * s` when `2 ^ J` is large compared with
  `1 / ε` and the initial degree `d` is small compared with `ε * s / (C + 2) ^ J`.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

/-- The sum of the smaller of the growing and decaying bounds at each refinement stage. -/
noncomputable def refinerPotential (C q s d : ℕ) : ℝ :=
  ∑ t ∈ range s, min ((C : ℝ) * (C + 2 : ℝ)^t * (d + 1 : ℝ))
    ((C : ℝ) * (q + 1 : ℝ) * s * (1/2 : ℝ)^t)

lemma refinerPotential_nonneg (C q s d : ℕ) : 0 ≤ refinerPotential C q s d := by
  apply sum_nonneg
  intro t _
  apply le_min <;> positivity

lemma refinerPotential_step {C q s d s' : ℕ} (hC : 0 < C) (hs : 0 < s)
    (hs' : s' ≤ s / 2) :
    (C * (min d (q * (s - 1)) + 1) : ℕ) +
      refinerPotential C q s' ((C+1)*(min d (q*(s-1))+1)) ≤
      refinerPotential C q s d := by
  let a := min d (q * (s - 1))
  have ha : a ≤ d := min_le_left _ _
  have haq : a ≤ q * (s - 1) := min_le_right _ _
  have hsreal : (s' : ℝ) ≤ (s : ℝ)/2 := by
    have hh : 2*s' ≤ s := by omega
    have hh' : (2 : ℝ)*s' ≤ s := by exact_mod_cast hh
    linarith
  have hfirst : ((C*(a+1) : ℕ) : ℝ) ≤
      min ((C : ℝ)*(d+1)) ((C : ℝ)*(q+1)*s) := by
    apply le_min
    · exact_mod_cast Nat.mul_le_mul_left C (Nat.add_le_add_right ha 1)
    · have hh : a+1 ≤ (q+1)*s := by
        have hm := Nat.mul_le_mul_left q (show s-1 ≤ s by omega)
        nlinarith
      have hm := Nat.mul_le_mul_left C hh
      rw [← Nat.mul_assoc] at hm
      exact_mod_cast hm
  have hdnext : ((C+1)*(a+1) : ℕ) + (1 : ℝ) ≤ (C+2 : ℝ)*(d+1) := by
    have hh : (C+1)*(a+1)+1 ≤ (C+2)*(d+1) := by nlinarith
    exact_mod_cast hh
  let f := fun t : ℕ => min ((C : ℝ)*(C+2 : ℝ)^t*(d+1))
      ((C : ℝ)*(q+1)*s*(1/2 : ℝ)^t)
  have hshift (t : ℕ) :
      min ((C : ℝ)*(C+2 : ℝ)^t*(((C+1)*(a+1) : ℕ)+1 : ℝ))
          ((C : ℝ)*(q+1)*s'*(1/2 : ℝ)^t) ≤ f (t+1) := by
    apply min_le_min
    · calc
        _ ≤ (C : ℝ)*(C+2 : ℝ)^t*((C+2 : ℝ)*(d+1)) :=
          mul_le_mul_of_nonneg_left hdnext (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · calc
        _ ≤ (C : ℝ)*(q+1)*((s : ℝ)/2)*(1/2 : ℝ)^t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsreal (by positivity)) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have htail : refinerPotential C q s' ((C+1)*(a+1)) ≤
      ∑ t ∈ range (s-1), f (t+1) := by
    apply (sum_le_sum (fun t _ => hshift t)).trans
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro t _ _
    dsimp [f]
    apply le_min <;> positivity
  have heq : refinerPotential C q s d = f 0 + ∑ t ∈ range (s-1), f (t+1) := by
    change (∑ t ∈ range s, f t) = _
    conv_lhs => rw [show s = (s-1)+1 by omega]
    rw [sum_range_succ']
    ring
  rw [heq]
  have hf0 : f 0 = min ((C : ℝ)*(d+1)) ((C : ℝ)*(q+1)*s) := by simp [f]
  rw [hf0]
  exact add_le_add hfirst htail

/-- With a cutoff `J` such that `4 * (C * (q + 1)) ≤ ε * 2 ^ J`, the potential is at most
`ε * s` when the initial degree `d` satisfies `2 * (C * (d + 1)) * (C + 2) ^ J ≤ ε * s`. -/
lemma refinerPotential_le {C q s d J : ℕ} {ε : ℝ} (hJ : 4 * (C * (q + 1)) ≤ ε * 2 ^ J)
    (hd : 2 * (C * (d + 1)) * (C + 2) ^ J ≤ ε * s) : refinerPotential C q s d ≤ ε * s := by
  have hsum : ∑ t ∈ range J, ((C : ℝ) + 2) ^ t ≤ (C + 2) ^ J := by
    exact_mod_cast (Nat.geomSum_lt (by omega) (fun t ht ↦ mem_range.mp ht)).le
  have hb := sum_min_geometric_le (A := C + 2) (B := C * (q + 1)) (Δ := C * (d + 1))
    (by positivity) (by positivity) (Nat.cast_nonneg s) (by positivity) hJ
    (by grw [hsum]; exact hd) s
  convert hb using 1
  unfold refinerPotential
  congr with t
  congr 1
  ring

end ExistenceOfSteinerSystems
