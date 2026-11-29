/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Reserve.Completion
public import Mathlib.Order.Filter.AtTopBot.Defs
import ExistenceOfSteinerSystems.Reserve.Random
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Lemma

/-!
# Asymptotic existence of clique reserves

The clique-completion and vertex-degree failure probabilities decay exponentially
in the number of vertices. Their polynomial union-bound factors therefore tend
to zero.

## Main statements

* `eventually_exists_cliqueReserve`: large complete graphs have a reserve of any fixed reciprocal
  density with small maximum degree and many completions of every pair.
-/

public section

namespace ExistenceOfSteinerSystems

open Filter
open scoped Topology

private lemma clique_degree_codegree_ratio {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    ((n - 2).choose (k - 2) : ℝ) / (n - 3).choose (k - 3) =
      ((n - 2 : ℕ) : ℝ) / (k - 2 : ℕ) := by
  have hC : (0 : ℝ) < (n - 3).choose (k - 3) := by
    exact_mod_cast (Nat.choose_pos (show k - 3 ≤ n - 3 by omega))
  have hkpos : (0 : ℝ) < (k - 2 : ℕ) := by
    exact_mod_cast (show 0 < k - 2 by omega)
  apply (div_eq_div_iff hC.ne' hkpos.ne').mpr
  have h := Nat.add_one_mul_choose_eq (n - 3) (k - 3)
  rw [show n - 3 + 1 = n - 2 by omega, show k - 3 + 1 = k - 2 by omega] at h
  exact_mod_cast h.symm

private lemma reserve_completion_exponent {D C p m : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hp : 0 < p) (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) :
    (D * p / 2) ^ 2 / (2 * (C * (D * r) / m + C * (D * p / 2))) =
      (D / C) * (p ^ 2 / (4 * (2 * r / m + p))) := by
  have h1 : 0 < 2 * (C * (D * r) / m + C * (D * p / 2)) := by positivity
  have h2 : 0 < 4 * (2 * r / m + p) := by positivity
  apply (div_eq_iff h1.ne').mpr
  field_simp
  ring

private lemma reserve_vertex_exponent {s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    (s / m) ^ 2 / (2 * (s / m + s / m)) = (1 / (4 * m)) * s := by
  have hden : 0 < 2 * (s / m + s / m) := by positivity
  apply (div_eq_iff hden.ne').mpr
  field_simp
  ring

private lemma tendsto_nat_pow_mul_exp_neg_sub (a p : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * Real.exp (-c * ((n - a : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ p * Real.exp (-c * n))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) c hc).comp
        tendsto_natCast_atTop_atTop
  have hscaled := hbase.const_mul (Real.exp (c * a))
  rw [mul_zero] at hscaled
  apply hscaled.congr'
  filter_upwards [eventually_ge_atTop a] with n hn
  rw [Nat.cast_sub hn]
  have heq : -c * ((n : ℝ) - a) = c * a + -c * n := by ring
  rw [heq, Real.exp_add]
  ring

private lemma eventually_reserve_failure_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop,
      (n.choose 2 : ℝ) * (2 * Real.exp (-a * ((n - 2 : ℕ) : ℝ))) +
        (n : ℝ) * (2 * Real.exp (-b * ((n - 1 : ℕ) : ℝ))) < 1 := by
  have hlim := ((tendsto_nat_pow_mul_exp_neg_sub 2 2 ha).const_mul 2).add
    ((tendsto_nat_pow_mul_exp_neg_sub 1 1 hb).const_mul 2)
  simp only [mul_zero, zero_add] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  apply lt_of_le_of_lt _ hn
  have hchoose : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.choose_le_pow n 2
  have hexp : 0 ≤ 2 * Real.exp (-a * ((n - 2 : ℕ) : ℝ)) := by positivity
  have hle := mul_le_mul_of_nonneg_right hchoose hexp
  simp only [pow_one]
  nlinarith

/-- For every fixed reciprocal density, sufficiently large complete graphs have
a reserve with small maximum degree and many completions of every pair. -/
theorem eventually_exists_cliqueReserve (k m : ℕ) (hk : 3 ≤ k) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∃ R : Finset (Finset (Fin n)),
      R ⊆ Finset.univ.powersetCard 2 ∧
      (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
      ∀ e ∈ Finset.univ.powersetCard 2,
        ((n - 2).choose (k - 2) : ℝ) * (1 / (m : ℝ)) ^ (k.choose 2 - 1) / 2 ≤
          (cliqueReserveChoices Finset.univ k R e).card := by
  let r := k.choose 2 - 1
  let p : ℝ := (1 / (m : ℝ)) ^ r
  let a : ℝ := (p ^ 2 / (4 * (2 * (r : ℝ) / m + p))) / (k - 2 : ℕ)
  let b : ℝ := 1 / (4 * m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < (k - 2 : ℕ) := by
    exact_mod_cast (show 0 < k - 2 by omega)
  have hp : 0 < p := pow_pos (div_pos zero_lt_one hmpos) r
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (div_pos (sq_pos_of_pos hp)
      (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (by positivity) hp))) hkpos
  have hb : 0 < b := div_pos zero_lt_one (mul_pos (by norm_num) hmpos)
  filter_upwards [eventually_ge_atTop k, eventually_reserve_failure_bound ha hb]
    with n hn hfailure
  let D : ℝ := (n - 2).choose (k - 2)
  let C : ℝ := (n - 3).choose (k - 3)
  let s : ℝ := (n - 1 : ℕ)
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (Nat.choose_pos (show k - 2 ≤ n - 2 by omega))
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast (Nat.choose_pos (show k - 3 ≤ n - 3 by omega))
  have hs : 0 < s := by
    dsimp [s]
    exact_mod_cast (show 0 < n - 1 by omega)
  have hcompletion :
      (D * p / 2) ^ 2 / (2 * (C * (D * (r : ℝ)) / m + C * (D * p / 2))) =
        a * ((n - 2 : ℕ) : ℝ) := by
    rw [reserve_completion_exponent hD hC hp hmpos (r : ℝ) (Nat.cast_nonneg r),
      clique_degree_codegree_ratio hk hn]
    dsimp [a]
    ring
  have hvertex : (s / m) ^ 2 / (2 * (s / m + s / m)) = b * s :=
    reserve_vertex_exponent hs hmpos
  apply exists_cliqueReserve_of_probability_bound n k m hk hn hm
  change (n.choose 2 : ℝ) *
      (2 * Real.exp (-((D * p / 2) ^ 2 /
        (2 * (C * (D * (r : ℝ)) / m + C * (D * p / 2)))))) +
      (n : ℝ) * (2 * Real.exp (-((s / m) ^ 2 / (2 * (s / m + s / m))))) < 1
  rw [hcompletion, hvertex]
  simpa only [neg_mul] using hfailure

end ExistenceOfSteinerSystems
