/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.LoadSum
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Data.EReal.Inv
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A finite potential for refinement degree loads

## Main definitions

* `refinerPotential`: the sum over stages of the smaller of the growing and decaying bounds.

## Main statements

* `eventually_refinerPotential_small`: the potential is at most `ε * n` when the initial degree
  is at most `ρ * n`.
-/

@[expose] public section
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

theorem eventually_refinerPotential_small {C q : ℕ} (hC : 0 < C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ d : ℕ, (d : ℝ) ≤ ρ*n → refinerPotential C q n d ≤ ε*n := by
  have hCr : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  obtain ⟨θ,hθ,hbound⟩ := exists_refiner_iteration_tolerance
    (show (1 : ℝ) ≤ C+2 by linarith)
    (show (0 : ℝ) < (C : ℝ)*(q+1) by positivity) ε hε
  let ρ : ℝ := θ/(2*C)
  have hρ : 0 < ρ := div_pos hθ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (2*C/θ)] with n hn
  intro d hd
  have hCn : (C : ℝ) ≤ θ*n/2 := by
    have hh := (div_le_iff₀ hθ).mp hn
    nlinarith
  have hρeq : (C : ℝ)*ρ = θ/2 := by dsimp [ρ]; field_simp
  have hΔ : (C : ℝ)*(d+1) ≤ θ*n := by
    have hh := mul_le_mul_of_nonneg_left hd hCr.le
    rw [← mul_assoc, hρeq] at hh
    nlinarith
  have hb := hbound n ((C : ℝ)*(d+1)) (Nat.cast_nonneg n)
    (by positivity) hΔ n
  convert hb using 1
  unfold refinerPotential
  apply sum_congr rfl
  intro t _
  congr 1 ; ring

end ExistenceOfSteinerSystems
