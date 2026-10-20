/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.ReserveAsymptotics
public import ExistenceOfDesigns.CliqueAsymptotics

/-! # Numerical estimates for uniform clique reserves -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Filter
open scoped Topology

lemma clique_degree_codegree_ratio {n r k : ℕ} (hrk : r < k) (hn : k ≤ n) :
    ((n - r).choose (k - r) : ℝ) / (n - (r + 1)).choose (k - (r + 1)) =
      ((n - r : ℕ) : ℝ) / (k - r : ℕ) := by
  have hC : (0 : ℝ) < (n - (r + 1)).choose (k - (r + 1)) := by
    exact_mod_cast (Nat.choose_pos (show k - (r + 1) ≤ n - (r + 1) by omega))
  have hkpos : (0 : ℝ) < (k - r : ℕ) := by
    exact_mod_cast (show 0 < k - r by omega)
  apply (div_eq_div_iff hC.ne' hkpos.ne').mpr
  have h := Nat.add_one_mul_choose_eq (n - (r + 1)) (k - (r + 1))
  rw [show n - (r + 1) + 1 = n - r by omega,
    show k - (r + 1) + 1 = k - r by omega] at h
  exact_mod_cast h.symm

lemma eventually_reserve_failure_bound (r : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop,
      (n.choose r : ℝ) * (2 * Real.exp (-a * ((n - r : ℕ) : ℝ))) +
        (n.choose (r - 1) : ℝ) *
          (2 * Real.exp (-b * ((n - (r - 1) : ℕ) : ℝ))) < 1 := by
  have hlim := ((ExistenceOfDesigns.tendsto_nat_pow_mul_exp_neg_sub r r ha).const_mul 2).add
    ((ExistenceOfDesigns.tendsto_nat_pow_mul_exp_neg_sub (r - 1) (r - 1) hb).const_mul 2)
  simp only [mul_zero, zero_add] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  apply lt_of_le_of_lt _ hn
  have hchoose₁ : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow n r
  have hchoose₂ : (n.choose (r - 1) : ℝ) ≤ (n : ℝ) ^ (r - 1) := by
    exact_mod_cast Nat.choose_le_pow n (r - 1)
  have h₁ := mul_le_mul_of_nonneg_right hchoose₁
    (show 0 ≤ 2 * Real.exp (-a * ((n - r : ℕ) : ℝ)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hchoose₂
    (show 0 ≤ 2 * Real.exp (-b * ((n - (r - 1) : ℕ) : ℝ)) by positivity)
  nlinarith

/-- A constant fraction of all completions dominates the Haxell load of
every sufficiently sparse leftover. -/
lemma exists_reserve_covering_tolerance (r k : ℕ) (hrk : r < k)
    (p : ℝ) (hp : 0 < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d : ℕ, (d : ℝ) ≤ η * n →
        (((2 * k.choose r - 3) * (2 ^ r * d * n ^ (k - r - 1)) : ℕ) : ℝ) <
          ((n - r).choose (k - r) : ℝ) * p / 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    (ExistenceOfDesigns.isTheta_shifted_choose r (k - r)).symm.isBigO.exists_pos
  let K : ℝ := (2 * k.choose r - 3 : ℕ)
  let η : ℝ := p / (4 * (K + 1) * 2 ^ r * C)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  filter_upwards [hbound.bound, eventually_ge_atTop k] with n hn hkn
  have hbound' : (n : ℝ) ^ (k - r) ≤ C * ((n - r).choose (k - r) : ℝ) := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hn
  have hD : (0 : ℝ) < (n - r).choose (k - r) := by
    exact_mod_cast Nat.choose_pos (show k - r ≤ n - r by omega)
  have hconstant : (K + 1) * 2 ^ r * η * C = p / 4 := by
    dsimp [η]
    field_simp
  have hpow : (n : ℝ) ^ (k - r) = (n : ℝ) ^ (k - r - 1) * n := by
    calc
      _ = (n : ℝ) ^ ((k - r - 1) + 1) := by congr 1; omega
      _ = _ := pow_succ _ _
  intro d hd
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  change K * ((2 : ℝ) ^ r * d * (n : ℝ) ^ (k - r - 1)) < _
  calc
    _ ≤ (K + 1) * ((2 : ℝ) ^ r * (η * n) * (n : ℝ) ^ (k - r - 1)) := by
      gcongr
      linarith
    _ = ((K + 1) * 2 ^ r * η) * (n : ℝ) ^ (k - r) := by
      rw [hpow]
      ring
    _ ≤ ((K + 1) * 2 ^ r * η) * (C * ((n - r).choose (k - r) : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound' (by positivity)
    _ = (p / 4) * ((n - r).choose (k - r) : ℝ) := by
      rw [← mul_assoc, hconstant]
    _ < _ := by nlinarith [mul_pos hp hD]

end ExistenceOfDesigns.Uniform
