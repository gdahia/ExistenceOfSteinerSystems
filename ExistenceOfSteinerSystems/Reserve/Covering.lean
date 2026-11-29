/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Basic
import ExistenceOfSteinerSystems.Hypergraph.CliqueOverlap
import ExistenceOfSteinerSystems.Reserve.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Lemma

/-!
# Reserves cover every sufficiently sparse leftover

The reserve is chosen before the leftover is known. Its completion counts dominate the Haxell
resource-usage bound for every graph of maximum degree at most `n / (32 * k ^ 4 * m ^ k ^ 2)`
disjoint from the reserve.

## Main statements

* `exists_reserve_covering_all_sparse_leftovers`: the complete graph on
  `n ≥ (k * m) ^ (4 * k ^ 2)` vertices has a reserve that covers every leftover of maximum degree
  at most `n / (32 * k ^ 4 * m ^ k ^ 2)`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- A leftover of maximum degree `d ≤ η * n` uses fewer than half of the expected completions of
every pair once `32 * (2 * k.choose 2 - 3) * k ^ 2 * η ≤ p`. -/
private lemma reserve_usage_lt_of_le_mul {k n d : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) (hn6 : 6 ≤ n)
    {p η : ℝ} (hp : 0 < p) (hη : 0 ≤ η) (hηp : 32 * (2 * k.choose 2 - 3 : ℕ) * k ^ 2 * η ≤ p)
    (hd : (d : ℝ) ≤ η * n) :
    (((2 * k.choose 2 - 3) *
      ((2 * d) * (n - 3).choose (k - 3) +
        (n * d) * (if 4 ≤ k then (n - 4).choose (k - 4) else 0)) : ℕ) : ℝ) <
      ((n - 2).choose (k - 2) : ℝ) * p / 2 := by
  let K : ℝ := (2 * k.choose 2 - 3 : ℕ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hD : (0 : ℝ) < (n - 2).choose (k - 2) := by
    exact_mod_cast (Nat.choose_pos (show k - 2 ≤ n - 2 by omega))
  have hcoeff := reserve_overlap_coefficient_le hk hn hn6
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  change K * (2 * (d : ℝ) * ((n - 3).choose (k - 3) : ℝ) +
    (n * d) * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ)) < _
  calc
    _ = K * (d : ℝ) * (2 * ((n - 3).choose (k - 3) : ℝ) +
        n * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ)) := by ring
    _ ≤ K * (η * n) * (2 * ((n - 3).choose (k - 3) : ℝ) +
        n * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ)) := by
      gcongr
    _ = (K * η) * ((n : ℝ) * (2 * ((n - 3).choose (k - 3) : ℝ) +
        n * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ))) := by ring
    _ ≤ (K * η) * (8 * (k : ℝ) ^ 2 * ((n - 2).choose (k - 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hK hη)
    _ ≤ (p / 4) * ((n - 2).choose (k - 2) : ℝ) := by
      rw [← mul_assoc]
      gcongr
      linarith
    _ < _ := by nlinarith [mul_pos hp hD]

/-- The tolerance `1 / (32 * k ^ 4 * m ^ k ^ 2)` satisfies the hypothesis of
`reserve_usage_lt_of_le_mul` for the reserve density `p = (1 / m) ^ (k.choose 2 - 1)`. -/
private lemma reserve_tolerance_le {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m) :
    32 * (2 * k.choose 2 - 3 : ℕ) * k ^ 2 * (1 / (32 * k ^ 4 * m ^ k ^ 2) : ℝ) ≤
      (1 / (m : ℝ)) ^ (k.choose 2 - 1) := by
  have hr := two_mul_choose_two_add_three_le hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  calc 32 * ((2 * k.choose 2 - 3 : ℕ) : ℝ) * k ^ 2 * (1 / (32 * k ^ 4 * m ^ k ^ 2))
      ≤ 32 * (k ^ 2 : ℝ) * k ^ 2 * (1 / (32 * k ^ 4 * m ^ k ^ 2)) := by
        gcongr
        exact_mod_cast (by omega : 2 * k.choose 2 - 3 ≤ k ^ 2)
    _ = (1 / (m : ℝ)) ^ k ^ 2 := by
        rw [one_div_pow]
        field_simp
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hm1 (by positivity))
        (by omega)

/-- The reserve is selected independently of the leftover. Every disjoint graph of maximum
degree at most `n / (32 * k ^ 4 * m ^ k ^ 2)` can then be covered using reserve edges. -/
theorem exists_reserve_covering_all_sparse_leftovers {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hn : (k * m) ^ (4 * k ^ 2) ≤ n) :
    ∃ R : Finset (Finset (Fin n)),
      R ⊆ univ.powersetCard 2 ∧
      (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
      ∀ L : Finset (Finset (Fin n)), L ⊆ univ.powersetCard 2 →
        Disjoint L R → (∀ v, (Pseudorandom.degree L v : ℝ) ≤ n / (32 * k ^ 4 * m ^ k ^ 2)) →
        ∃ P B, L ⊆ P ∧ P ⊆ L ∪ R ∧ IsPairDecomposition k P B := by
  have hkm : 3 ≤ k * m := hk.trans (Nat.le_mul_of_pos_right k hm)
  have hkn : k ≤ n := (Nat.le_mul_of_pos_right k hm).trans
    ((Nat.le_self_pow (by positivity) _).trans hn)
  have hn6 : 6 ≤ n := by
    grw [← hn, ← Nat.pow_le_pow_right (by omega) (by nlinarith : 2 ≤ 4 * k ^ 2)]
    nlinarith
  have hp : 0 < (1 / (m : ℝ)) ^ (k.choose 2 - 1) := by
    apply pow_pos
    exact div_pos zero_lt_one (by exact_mod_cast hm)
  obtain ⟨R, hR, hRdeg, hcounts⟩ := exists_cliqueReserve hk hm hn
  refine ⟨R, hR, hRdeg, ?_⟩
  intro L hL hLR hdeg
  let d : ℕ := ⌊(n : ℝ) / (32 * k ^ 4 * m ^ k ^ 2)⌋₊
  have hd : (d : ℝ) ≤ 1 / (32 * k ^ 4 * m ^ k ^ 2) * n := by
    rw [one_div_mul_eq_div]
    exact Nat.floor_le (by positivity)
  have hdeg' : ∀ v ∈ (univ : Finset (Fin n)), Pseudorandom.degree L v ≤ d :=
    fun v _ => Nat.le_floor (hdeg v)
  apply exists_cliquePacking_covering_sparse_leftover univ k d hk L R hL hR hLR hdeg'
  intro e he
  have hlt := (reserve_usage_lt_of_le_mul hk hkn hn6 hp (by positivity)
    (reserve_tolerance_le hk hm) hd).trans_le (hcounts e (hL he))
  simpa only [card_univ, Fintype.card_fin] using (show
    (2 * k.choose 2 - 3) *
      ((2 * d) * (n - 3).choose (k - 3) +
        (n * d) * (if 4 ≤ k then (n - 4).choose (k - 4) else 0)) <
          (cliqueReserveChoices univ k R e).card by exact_mod_cast hlt)

end ExistenceOfSteinerSystems
