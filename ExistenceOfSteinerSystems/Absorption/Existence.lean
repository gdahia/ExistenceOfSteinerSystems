/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.ApproximatePacking.Robust
public import ExistenceOfSteinerSystems.SparseAbsorber.Asymptotics
import ExistenceOfSteinerSystems.Absorption.Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Closing the existence argument from the remaining asymptotic obligations

Choose the reserve density after the robust packing tolerance and the sparse
absorber tolerance, then choose the packing error after the reserve. This
checks that the remaining interfaces have sufficient, noncircular quantifiers.

## Main statements

* `eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible`: sparse absorbers and
  robust clique packings give a Steiner system at every large admissible order.
* `eventually_exists_of_sparse_absorbers_of_robust_packings`: the same under the congruence
  hypothesis `k * (k - 1) ∣ n - 1`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Filter

/-- The explicit sparse absorbers in eventual form: for every `ε > 0`, some positive relative
maximum degree admits absorbers of relative maximum degree at most `ε` at every large order. -/
private lemma HasSparseAbsorbers.eventually {k : ℕ} (habs : HasSparseAbsorbers k) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard 2 →
        (∀ v, Pseudorandom.degree X v ≤ ρ * n) →
        ∃ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 ∧
          IsAbsorber k A X ∧ ∀ v, Pseudorandom.degree A v ≤ ε * n := by
  refine ⟨(min ε 1 / 2 ^ (2 ^ 11 * k ^ 4)) ^ (2 ^ 4 * k ^ 2), by positivity,
    eventually_atTop.2 ⟨⌈(2 ^ (2 ^ 11 * k ^ 4) / min ε 1) ^ (2 ^ 4 * k ^ 2)⌉₊, ?_⟩⟩
  intro n hn X hX hXdeg
  obtain ⟨A, hAE, hA, hAdeg⟩ := habs (min ε 1) (lt_min hε one_pos) (min_le_right _ _) n
    (Nat.ceil_le.mp hn) X hX hXdeg
  refine ⟨A, hAE, hA, ?_⟩
  intro v
  grw [hAdeg v, min_le_left]

/-- Sparse universal absorbers and robust approximate packings complete the
already proved reserve argument. -/
theorem eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible
    (k : ℕ) (hk : 3 ≤ k) (habs : HasSparseAbsorbers k)
    (hpack : HasRobustCliquePackings k) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  have hε := robustPackingTolerance_pos (k := k) (by omega)
  set ε := robustPackingTolerance k
  obtain ⟨ρ, hρ, habs⟩ := habs.eventually (half_pos hε)
  have hmin : 0 < min ρ (ε / 2) := lt_min hρ (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / min ρ (ε / 2))
  have hmpos : (0 : ℝ) < m := (div_pos (by norm_num) hmin).trans hm
  have hmnat : 0 < m := by exact_mod_cast hmpos
  have hdensity : (2 : ℝ) / m ≤ min ρ (ε / 2) := by
    apply (div_le_iff₀ hmpos).mpr
    have h := (div_lt_iff₀ hmin).mp hm
    nlinarith
  have hη : (0 : ℝ) < 1 / (32 * k ^ 4 * m ^ k ^ 2) := div_pos one_pos
    (mul_pos (mul_pos (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < k)) 4))
      (pow_pos hmpos _))
  filter_upwards [habs, eventually_atTop.2
    ⟨⌈robustPackingThreshold k (1 / (32 * k ^ 4 * m ^ k ^ 2))⌉₊,
      fun n hn ↦ hpack _ hη n (Nat.ceil_le.1 hn)⟩,
    eventually_ge_atTop ((k * m) ^ (4 * k ^ 2))] with n hnabs hnpack hn
  intro hdegree hcard
  obtain ⟨R, hRE, hRdeg, hfinish⟩ := exists_absorption_reserve_of_divisible hk hmnat hn
  have hRbound : ∀ v, (Pseudorandom.degree R v : ℝ) ≤ min ρ (ε / 2) * n := by
    intro v
    have hnsub : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    calc
      _ ≤ 2 * (((n - 1 : ℕ) : ℝ) / m) := hRdeg v
      _ = (2 / (m : ℝ)) * ((n - 1 : ℕ) : ℝ) := by ring
      _ ≤ (2 / (m : ℝ)) * n := mul_le_mul_of_nonneg_left hnsub (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg n)
  have hRρ : ∀ v, (Pseudorandom.degree R v : ℝ) ≤ ρ * n :=
    fun v => (hRbound v).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  obtain ⟨A, hAE, hA, hAdeg⟩ := hnabs R hRE hRρ
  have hFdeg : ∀ v, (Pseudorandom.degree (A ∪ R) v : ℝ) ≤ ε * n := by
    intro v
    have hdeg : Pseudorandom.degree (A ∪ R) v ≤
        Pseudorandom.degree A v + Pseudorandom.degree R v := by
      unfold Pseudorandom.degree
      rw [filter_union]
      exact card_union_le _ _
    have hdeg' : (Pseudorandom.degree (A ∪ R) v : ℝ) ≤
        Pseudorandom.degree A v + Pseudorandom.degree R v := by exact_mod_cast hdeg
    have hRε := (hRbound v).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
    linarith [hAdeg v]
  obtain ⟨P, B, hPE, hP, hleave⟩ := hnpack (A ∪ R) (union_subset hAE hRE) hFdeg
  exact hfinish A hAE hA P B hP hPE (fun v ↦ (hleave v).trans_eq (one_div_mul_eq_div _ _))
    (complete_isPairDivisible_of_dvd hdegree hcard)

/-- The congruence version follows from the full admissibility version. -/
theorem eventually_exists_of_sparse_absorbers_of_robust_packings
    (k : ℕ) (hk : 3 ≤ k) (habs : HasSparseAbsorbers k)
    (hpack : HasRobustCliquePackings k) :
    ∀ᶠ n : ℕ in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  filter_upwards [eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible
    k hk habs hpack] with n hn hdvd
  exact hn ((dvd_mul_left (k - 1) k).trans hdvd) (choose_two_dvd_of_congruence hdvd)

end ExistenceOfSteinerSystems
