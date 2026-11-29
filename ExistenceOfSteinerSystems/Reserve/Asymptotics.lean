/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Reserve.Completion
import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import ExistenceOfSteinerSystems.Reserve.Random
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma

/-!
# Existence of clique reserves in large complete graphs

The clique-completion and vertex-degree failure probabilities decay exponentially in the number
of vertices, with rates at least `(4 * k ^ 3 * m ^ k ^ 2)⁻¹`. Comparing the exponential with its
cubic Taylor term bounds the union of all failure events by `1` once
`(k * m) ^ (4 * k ^ 2) ≤ n`.

## Main statements

* `two_mul_choose_two_add_three_le`: `2 * k.choose 2 + 3 ≤ k ^ 2` for `3 ≤ k`.
* `exists_cliqueReserve`: the complete graph on `n ≥ (k * m) ^ (4 * k ^ 2)` vertices has a
  reserve of reciprocal density `m` with small maximum degree and many completions of every pair.
-/

public section

namespace ExistenceOfSteinerSystems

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

/-- The number of edges of `K_k` is at most `(k ^ 2 - 3) / 2`. -/
lemma two_mul_choose_two_add_three_le {k : ℕ} (hk : 3 ≤ k) : 2 * k.choose 2 + 3 ≤ k ^ 2 := by
  have h := two_mul_choose_two k
  rw [Nat.mul_sub_one] at h
  grind [Nat.mul_le_mul hk hk]

/-- The completion rate is at least `(4 * k ^ 3 * m ^ k ^ 2)⁻¹`. -/
private lemma inv_le_reserve_completion_rate {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m) :
    (4 * k ^ 3 * m ^ k ^ 2 : ℝ)⁻¹ ≤
      ((1 / (m : ℝ)) ^ (k.choose 2 - 1)) ^ 2 /
        (4 * (2 * ((k.choose 2 - 1 : ℕ) : ℝ) / m + (1 / (m : ℝ)) ^ (k.choose 2 - 1))) /
          (k - 2 : ℕ) := by
  have hr := two_mul_choose_two_add_three_le hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < (k - 2 : ℕ) := by exact_mod_cast (show 0 < k - 2 by omega)
  have hinv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
  rw [div_div]
  calc (4 * k ^ 3 * m ^ k ^ 2 : ℝ)⁻¹ = (1 / (m : ℝ)) ^ k ^ 2 / (4 * k ^ 2 * k) := by
        rw [one_div_pow]
        field_simp
    _ ≤ _ := by
      apply div_le_div₀ (by positivity) _ (by positivity)
      · gcongr
        · linarith [div_le_self (by positivity : (0 : ℝ) ≤ 2 * ((k.choose 2 - 1 : ℕ) : ℝ)) hm1,
            pow_le_one₀ (n := k.choose 2 - 1) (by positivity) hinv,
            (by exact_mod_cast (by omega : 2 * (k.choose 2 - 1) + 1 ≤ k ^ 2) :
              2 * ((k.choose 2 - 1 : ℕ) : ℝ) + 1 ≤ k ^ 2)]
        · exact_mod_cast Nat.sub_le k 2
      · rw [← pow_mul]
        exact pow_le_pow_of_le_one (by positivity) hinv (by omega)

/-- The vertex-degree rate `1 / (4 * m)` is at least `(4 * k ^ 3 * m ^ k ^ 2)⁻¹`. -/
private lemma inv_le_reserve_vertex_rate {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m) :
    (4 * k ^ 3 * m ^ k ^ 2 : ℝ)⁻¹ ≤ 1 / (4 * m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [one_div]
  apply inv_anti₀ (by positivity)
  calc (4 * m : ℝ) = 4 * 1 * m := by ring
    _ ≤ 4 * k ^ 3 * m ^ k ^ 2 := by
      gcongr
      · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
      · exact le_self_pow₀ hm1 (by positivity)

/-- The exponential dominates its cubic Taylor term: `x ^ 3 * exp (-(x / M)) ≤ 6 * M ^ 3`. -/
private lemma pow_three_mul_exp_neg_div_le {M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    x ^ 3 * Real.exp (-(x / M)) ≤ 6 * M ^ 3 := by
  have h := Real.pow_div_factorial_le_exp _ (div_nonneg hx hM.le) 3
  norm_num [Nat.factorial] at h
  calc x ^ 3 * Real.exp (-(x / M)) = 6 * M ^ 3 * ((x / M) ^ 3 / 6) * Real.exp (-(x / M)) := by
        field_simp
    _ ≤ 6 * M ^ 3 * Real.exp (x / M) * Real.exp (-(x / M)) := by gcongr
    _ = 6 * M ^ 3 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma exp_neg_mul_le_exp_neg_div {c x s M : ℝ} (hM : 0 < M) (hc : M⁻¹ ≤ c)
    (hs : 0 ≤ s) (hsx : s ≤ x) : Real.exp (-c * x) ≤ Real.exp (-(s / M)) := by
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, div_eq_inv_mul]
  exact mul_le_mul hc hsx hs ((inv_pos.mpr hM).le.trans hc)

/-- The union bound over all failure events is less than `1` once `2 ^ 8 * M ^ 3 ≤ n`, where
`M⁻¹` bounds both exponential rates from below. -/
private lemma reserve_failure_lt_one {a b M : ℝ} (hM : 1 ≤ M) (ha : M⁻¹ ≤ a) (hb : M⁻¹ ≤ b)
    {n : ℕ} (hn : 2 ^ 8 * M ^ 3 ≤ n) :
    (n.choose 2 : ℝ) * (2 * Real.exp (-a * ((n - 2 : ℕ) : ℝ))) +
      n * (2 * Real.exp (-b * ((n - 1 : ℕ) : ℝ))) < 1 := by
  have hM0 : 0 < M := by positivity
  have hn4 : 4 ≤ n := by
    have : (4 : ℝ) ≤ n := by nlinarith [one_le_pow₀ (n := 3) hM]
    exact_mod_cast this
  have hns : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 2))
  have hst : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n - 1)
  set s : ℝ := ((n - 2 : ℕ) : ℝ)
  have hs : 0 ≤ s := by positivity
  have hE := exp_neg_mul_le_exp_neg_div hM0 ha hs le_rfl
  have hE' := exp_neg_mul_le_exp_neg_div hM0 hb hs hst
  have hcube := pow_three_mul_exp_neg_div_le hM0 hs
  have hEpos := Real.exp_pos (-(s / M))
  calc (n.choose 2 : ℝ) * (2 * Real.exp (-a * s)) + n * (2 * Real.exp (-b * ((n - 1 : ℕ) : ℝ)))
      ≤ n ^ 2 * (2 * Real.exp (-(s / M))) + n ^ 2 * (2 * Real.exp (-(s / M))) := by
        gcongr
        · exact_mod_cast Nat.choose_le_pow n 2
        · exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) two_ne_zero
    _ ≤ 16 * s ^ 2 * Real.exp (-(s / M)) := by
        nlinarith [mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg n) hns 2) hEpos.le]
    _ < 1 := by nlinarith [pow_pos hM0 3]

private lemma reserve_threshold_le {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m) :
    2 ^ 8 * (4 * k ^ 3 * m ^ k ^ 2) ^ 3 ≤ (k * m) ^ (4 * k ^ 2) := by
  have h36 : 36 ≤ 4 * k ^ 2 := by nlinarith
  calc 2 ^ 8 * (4 * k ^ 3 * m ^ k ^ 2) ^ 3 = 2 ^ 14 * k ^ 9 * m ^ (3 * k ^ 2) := by ring
    _ ≤ 3 ^ 27 * k ^ 9 * m ^ (3 * k ^ 2) := by grw [(by norm_num : 2 ^ 14 ≤ 3 ^ 27)]
    _ ≤ k ^ 27 * k ^ 9 * m ^ (4 * k ^ 2) := by gcongr; omega
    _ = k ^ 36 * m ^ (4 * k ^ 2) := by ring
    _ ≤ k ^ (4 * k ^ 2) * m ^ (4 * k ^ 2) := by gcongr
    _ = (k * m) ^ (4 * k ^ 2) := (mul_pow k m _).symm

/-- The complete graph on `n ≥ (k * m) ^ (4 * k ^ 2)` vertices has a reserve of reciprocal
density `m` with small maximum degree and many completions of every pair. -/
theorem exists_cliqueReserve {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hn : (k * m) ^ (4 * k ^ 2) ≤ n) :
    ∃ R : Finset (Finset (Fin n)),
      R ⊆ Finset.univ.powersetCard 2 ∧
      (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
      ∀ e ∈ Finset.univ.powersetCard 2,
        ((n - 2).choose (k - 2) : ℝ) * (1 / (m : ℝ)) ^ (k.choose 2 - 1) / 2 ≤
          (cliqueReserveChoices Finset.univ k R e).card := by
  let r := k.choose 2 - 1
  let p : ℝ := (1 / (m : ℝ)) ^ r
  let a : ℝ := (p ^ 2 / (4 * (2 * (r : ℝ) / m + p))) / (k - 2 : ℕ)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < p := pow_pos (div_pos zero_lt_one hmpos) r
  have hkn : k ≤ n := (Nat.le_mul_of_pos_right k hm).trans
    ((Nat.le_self_pow (by positivity) _).trans hn)
  have hfailure := reserve_failure_lt_one
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    (inv_le_reserve_completion_rate hk hm) (inv_le_reserve_vertex_rate hk hm)
    (by exact_mod_cast (reserve_threshold_le hk hm).trans hn :
      2 ^ 8 * (4 * k ^ 3 * m ^ k ^ 2 : ℝ) ^ 3 ≤ n)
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
      clique_degree_codegree_ratio hk hkn]
    dsimp [a]
    ring
  have hvertex : (s / m) ^ 2 / (2 * (s / m + s / m)) = 1 / (4 * m) * s :=
    reserve_vertex_exponent hs hmpos
  apply exists_cliqueReserve_of_probability_bound n k m hk hkn hm
  change (n.choose 2 : ℝ) *
      (2 * Real.exp (-((D * p / 2) ^ 2 /
        (2 * (C * (D * (r : ℝ)) / m + C * (D * p / 2)))))) +
      (n : ℝ) * (2 * Real.exp (-((s / m) ^ 2 / (2 * (s / m + s / m))))) < 1
  rw [hcompletion, hvertex]
  simpa only [neg_mul] using hfailure

end ExistenceOfSteinerSystems
