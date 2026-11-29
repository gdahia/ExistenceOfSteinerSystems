/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.SteinerSystem
import ExistenceOfSteinerSystems.Absorption.Reduction
import ExistenceOfSteinerSystems.Absorption.Threshold
import ExistenceOfSteinerSystems.ApproximatePacking.Robust
import ExistenceOfSteinerSystems.SparseAbsorber.Existence

/-!
# Existence of Steiner systems of strength two

On `n ≥ 2 ^ 2 ^ (2 ^ 10 * k ^ 3)` vertices, choose a reserve with the parameter
`m = 2 ^ (2 ^ 16 * k ^ 6 + 1)`, a sparse absorber for it of relative maximum degree
`robustPackingTolerance k / 2`, and a robust clique packing outside both whose leftover has
relative maximum degree at most `1 / (32 * k ^ 4 * m ^ k ^ 2)`. The reserve reduction turns these
into a Steiner system whenever `n` satisfies the divisibility conditions.

## Main statements

* `exists_isSteinerSystem_of_dvd`: for `k ≥ 3`, there is a Steiner system with blocks of size `k`
  on `Fin n` for every `n ≥ 2 ^ 2 ^ (2 ^ 10 * k ^ 3)` with `k - 1 ∣ n - 1` and
  `k.choose 2 ∣ n.choose 2`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- **Existence of Steiner systems of strength two.** For `k ≥ 3` and every
`n ≥ 2 ^ 2 ^ (2 ^ 10 * k ^ 3)` with `k - 1 ∣ n - 1` and `k.choose 2 ∣ n.choose 2`, there is a
Steiner system on `Fin n` with blocks of size `k`. -/
theorem exists_isSteinerSystem_of_dvd {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ 2 ^ (2 ^ 10 * k ^ 3) ≤ n)
    (h₁ : k - 1 ∣ n - 1) (h₂ : k.choose 2 ∣ n.choose 2) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k := by
  have hε := robustPackingTolerance_pos (k := k) (by omega)
  obtain ⟨R, hRE, hRdeg, hfinish⟩ := exists_absorption_reserve_of_divisible hk
    (m := 2 ^ (2 ^ 16 * k ^ 6 + 1)) (by positivity) (mul_two_pow_pow_le (by omega) hn)
  have hR : ∀ v, Pseudorandom.degree R v ≤
      (robustPackingTolerance k / 2 / 2 ^ (2 ^ 11 * k ^ 4)) ^ (2 ^ 4 * k ^ 2) * n := by
    intro v
    grw [hRdeg v, ← two_div_two_pow_le_robustPackingTolerance_div_pow (by omega),
      Nat.cast_le.2 (Nat.sub_le n 1)]
    apply le_of_eq
    push_cast
    ring
  obtain ⟨A, hAE, hA, hAdeg⟩ := has_sparse_absorbers k hk (robustPackingTolerance k / 2)
    (by positivity) (by linarith [robustPackingTolerance_le (k := k) (by omega)]) n
    (two_pow_div_robustPackingTolerance_pow_le (by omega) hn) R hRE hR
  have hAR : ∀ v, Pseudorandom.degree (A ∪ R) v ≤ robustPackingTolerance k * n := by
    intro v
    grw [degree_union_le, Nat.cast_add, hAdeg v, hR v, robustPackingTolerance_div_pow_le (by omega)]
    linarith
  obtain ⟨P, B, hPE, hP, hleave⟩ := has_robust_clique_packings k hk _ (by positivity) n
    (robustPackingThreshold_le_of_two_pow_two_pow_le hk hn) (A ∪ R) (union_subset hAE hRE) hAR
  refine hfinish A hAE hA P B hP hPE ?_ (complete_isPairDivisible_of_dvd h₁ h₂)
  intro v
  grw [hleave v]
  apply le_of_eq
  push_cast
  ring

end ExistenceOfSteinerSystems
