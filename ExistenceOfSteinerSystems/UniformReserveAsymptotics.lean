/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRandomCliqueReserve
public import ExistenceOfSteinerSystems.UniformReserveNumerics

/-! # Asymptotic existence of uniform clique reserves -/

@[expose] public section
namespace SteinerSystems.Uniform
open Filter
open scoped Topology

/-- For every fixed reciprocal density, sufficiently large complete uniform
hypergraphs have a reserve with small codegrees and many completions of every edge. -/
theorem eventually_exists_cliqueReserve (r k m : ℕ) (hr : 0 < r) (hk : r < k) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∃ R : Finset (Finset (Fin n)),
      R ⊆ Finset.univ.powersetCard r ∧
      (∀ v : Finset (Fin n), v.card = r - 1 →
        (subsetDegree R v : ℝ) ≤ 2 * (((n - (r - 1) : ℕ) : ℝ) / m)) ∧
      ∀ e ∈ Finset.univ.powersetCard r,
        ((n - r).choose (k - r) : ℝ) * (1 / (m : ℝ)) ^ (k.choose r - 1) / 2 ≤
          (cliqueReserveChoices Finset.univ r k R e).card := by
  let t := k.choose r - 1
  let p : ℝ := (1 / (m : ℝ)) ^ t
  let a : ℝ := (p ^ 2 / (4 * (2 * (t : ℝ) / m + p))) / (k - r : ℕ)
  let b : ℝ := 1 / (4 * m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < (k - r : ℕ) := by
    exact_mod_cast (show 0 < k - r by omega)
  have hp : 0 < p := pow_pos (div_pos zero_lt_one hmpos) t
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (div_pos (sq_pos_of_pos hp)
      (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (by positivity) hp))) hkpos
  have hb : 0 < b := div_pos zero_lt_one (mul_pos (by norm_num) hmpos)
  filter_upwards [eventually_ge_atTop k, eventually_reserve_failure_bound r ha hb]
    with n hn hfailure
  let D : ℝ := (n - r).choose (k - r)
  let C : ℝ := (n - (r + 1)).choose (k - (r + 1))
  let s : ℝ := (n - (r - 1) : ℕ)
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (Nat.choose_pos (show k - r ≤ n - r by omega))
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast (Nat.choose_pos (show k - (r + 1) ≤ n - (r + 1) by omega))
  have hs : 0 < s := by
    dsimp [s]
    exact_mod_cast (show 0 < n - (r - 1) by omega)
  have hcompletion :
      (D * p / 2) ^ 2 / (2 * (C * (D * (t : ℝ)) / m + C * (D * p / 2))) =
        a * ((n - r : ℕ) : ℝ) := by
    rw [reserve_completion_exponent hD hC hp hmpos (t : ℝ) (Nat.cast_nonneg t),
      clique_degree_codegree_ratio hk hn]
    dsimp [a]
    ring
  have hvertex : (s / m) ^ 2 / (2 * (s / m + s / m)) = b * s :=
    reserve_vertex_exponent hs hmpos
  apply exists_cliqueReserve_of_probability_bound n r k m hr hk hn hm
  change (n.choose r : ℝ) *
      (2 * Real.exp (-((D * p / 2) ^ 2 /
        (2 * (C * (D * (t : ℝ)) / m + C * (D * p / 2)))))) +
      (n.choose (r - 1) : ℝ) * (2 * Real.exp (-((s / m) ^ 2 / (2 * (s / m + s / m))))) < 1
  rw [hcompletion, hvertex]
  simpa only [neg_mul] using hfailure

end SteinerSystems.Uniform
