/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.Hypergraph.PseudorandomMatching.EdgePartition
import ExistenceOfSteinerSystems.Hypergraph.PseudorandomMatching.Exponents
import ExistenceOfSteinerSystems.Hypergraph.PseudorandomMatching.UnionOfMatchings
import ExistenceOfSteinerSystems.Hypergraph.PseudorandomMatching.VertexPartition
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# The pseudorandom matching theorem for a fixed degree bound

For a fixed large `Δ` satisfying the numerical conditions `MatchingFacts`, a random vertex
partition, a random edge partition and random matchings of the classes combine into a matching
of an `r`-uniform hypergraph whose weights are close to their expectations. The nibble enters as
the hypothesis `hnib`.

Adapted from `PseudorandomLib/Theorem12Core.lean` in Juan Pablo Traverso Gianini's formalization
of Ehard, Glock and Joos, *Pseudorandom hypergraph matchings*, commit
`3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f` (Apache-2.0):
https://github.com/jtraverso/pseudorandom-hypergraph-matchings/tree/3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f

## Main definitions

* `Pseudorandom.MatchingFacts`: the numerical conditions on `Δ`.

## Main statements

* `Pseudorandom.exists_matching_of_matchingFacts`: the pseudorandom matching theorem for a fixed
  `Δ` satisfying the numerical conditions.
-/

public section

namespace Pseudorandom

open Finset

/-- The numerical conditions on `Δ`. -/
structure MatchingFacts (r : ℕ) (δ ε a b ρ κ σ D₀ D : ℝ) : Prop where
  h1 : 2 ≤ D
  h2 : (2 * D ^ b) ^ (r - 1) ≤ D ^ (1 - a)
  h3 : 2 * (2 * D ^ b) ^ (r - 1) * D ^ (a - δ) ≤ D ^ ε
  h4 : D ^ (-(2 * ε)) ≤ 1 / 2
  h5 : 128 * (r + 1) * (2 * D ^ b) ^ (2 * r) * D ^ ε ≤ D ^ (δ - 4 * ε)
  h6 : 64 * r ^ 2 * D ^ 2 * Real.exp (2 * D ^ (ε ^ 2) - D ^ ε / 64) < 1
  h7 : D₀ ≤ D ^ a / 2
  h8 : D ^ ε ≤ (D ^ a / 2) ^ κ
  h9 : D ^ (ε ^ 2) ≤ (D ^ a / 2) ^ σ
  h10 : (D ^ a / 2) ^ (-ρ) + 4 * D ^ (-(2 * ε)) ≤ D ^ (-ε) / 2
  h11 : 1 ≤ D ^ a / 2

private lemma num_aux1 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    (r * e + 2 * e) * (2 * Δ) ≤ 64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h1 : r * e + 2 * e ≤ 2 * r * e := by nlinarith
  have h2 : e ≤ e * e := by nlinarith
  have h3 : Δ ≤ Δ ^ 2 := by nlinarith
  have h4 : r ≤ r ^ 2 := by nlinarith
  calc (r * e + 2 * e) * (2 * Δ) ≤ 2 * r * e * (2 * Δ) := by gcongr
    _ = 4 * (r * (e * Δ)) := by ring
    _ ≤ 64 * (r ^ 2 * ((e * e) * Δ ^ 2)) := by
        have : r * (e * Δ) ≤ r ^ 2 * ((e * e) * Δ ^ 2) :=
          mul_le_mul h4 (mul_le_mul h2 h3 (by linarith) (by nlinarith)) (by nlinarith)
            (by nlinarith)
        have : 0 ≤ r * (e * Δ) := mul_nonneg (by linarith) (by nlinarith)
        linarith
    _ = 64 * r ^ 2 * Δ ^ 2 * (e * e) := by ring

private lemma num_aux2 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    r * e * (2 * Δ) * (2 * Δ) + (r * e) ^ 2 * (2 * Δ) * (2 * Δ) + e * (2 * Δ) * (2 * Δ) ≤
      64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h2 : e ≤ e * e := by nlinarith
  have h4 : r ≤ r ^ 2 := by nlinarith
  have h5 : r * e ≤ r ^ 2 * (e * e) := mul_le_mul h4 h2 (by linarith) (by nlinarith)
  have h6 : e ≤ r ^ 2 * (e * e) := by nlinarith
  have hΔ2 : 0 ≤ Δ ^ 2 := by positivity
  have : r * e * (2 * Δ) * (2 * Δ) + (r * e) ^ 2 * (2 * Δ) * (2 * Δ) +
      e * (2 * Δ) * (2 * Δ) = 4 * Δ ^ 2 * (r * e + r ^ 2 * (e * e) + e) := by ring
  rw [this]
  have : r * e + r ^ 2 * (e * e) + e ≤ 3 * (r ^ 2 * (e * e)) := by linarith
  nlinarith

private lemma num_aux3 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    2 * e ≤ 64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h2 : e ≤ e * e := by nlinarith
  have h1 : 1 ≤ r ^ 2 * Δ ^ 2 := by
    have hr1 : 1 ≤ r ^ 2 := by nlinarith
    have hD1 : 1 ≤ Δ ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ r ^ 2 * Δ ^ 2 := mul_le_mul hr1 hD1 zero_le_one (by linarith)
  have h3 : e * e ≤ r ^ 2 * Δ ^ 2 * (e * e) := le_mul_of_one_le_left (by nlinarith) h1
  calc 2 * e ≤ 64 * (e * e) := by linarith
    _ ≤ 64 * (r ^ 2 * Δ ^ 2 * (e * e)) := by linarith
    _ = 64 * r ^ 2 * Δ ^ 2 * (e * e) := by ring

/-- The failure probability of the vertex partition. -/
private lemma vertex_failure_le {r Δ U K p X₀ Y₀ E₁ E₂ : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ)
    (heX : 1 ≤ Real.exp X₀) (hU0 : 0 ≤ U) (hU : U ≤ r * Real.exp X₀) (hK0 : 0 ≤ K)
    (hK : K ≤ Real.exp X₀) (hp0 : 0 ≤ p) (hp : p ≤ 2 * Δ) (hE₁ : Y₀ ≤ E₁) (hE₂ : Y₀ ≤ E₂) :
    U * p * Real.exp (-E₂) + 2 * K * p * Real.exp (-E₁) ≤
      64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) := by
  have e₁ : Real.exp (-E₁) ≤ Real.exp (-Y₀) := Real.exp_le_exp.mpr (by linarith)
  have e₂ : Real.exp (-E₂) ≤ Real.exp (-Y₀) := Real.exp_le_exp.mpr (by linarith)
  calc U * p * Real.exp (-E₂) + 2 * K * p * Real.exp (-E₁)
      ≤ U * p * Real.exp (-Y₀) + 2 * K * p * Real.exp (-Y₀) := by gcongr
    _ = (U + 2 * K) * p * Real.exp (-Y₀) := by ring
    _ ≤ (r * Real.exp X₀ + 2 * Real.exp X₀) * (2 * Δ) * Real.exp (-Y₀) := by gcongr
    _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
        mul_le_mul_of_nonneg_right (num_aux1 hr hΔ heX) (Real.exp_pos _).le

/-- The failure probability of the edge partition. -/
private lemma edge_failure_le {r Δ U K p q X₀ Y₀ E₃ E₄ E₅ : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ)
    (heX : 1 ≤ Real.exp X₀) (hU0 : 0 ≤ U) (hU : U ≤ r * Real.exp X₀) (hK0 : 0 ≤ K)
    (hK : K ≤ Real.exp X₀) (hp0 : 0 ≤ p) (hp : p ≤ 2 * Δ) (hq0 : 0 ≤ q) (hq : q ≤ 2 * Δ)
    (hE₃ : Y₀ ≤ E₃) (hE₄ : Y₀ ≤ E₄) (hE₅ : Y₀ ≤ E₅) :
    U * p * q * Real.exp (-E₃) + U ^ 2 * p * q * Real.exp (-E₄) +
        K * p * q * Real.exp (-E₅) ≤
      64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) := by
  have e₃ : Real.exp (-E₃) ≤ Real.exp (-Y₀) := Real.exp_le_exp.mpr (by linarith)
  have e₄ : Real.exp (-E₄) ≤ Real.exp (-Y₀) := Real.exp_le_exp.mpr (by linarith)
  have e₅ : Real.exp (-E₅) ≤ Real.exp (-Y₀) := Real.exp_le_exp.mpr (by linarith)
  calc U * p * q * Real.exp (-E₃) + U ^ 2 * p * q * Real.exp (-E₄) +
        K * p * q * Real.exp (-E₅)
      ≤ U * p * q * Real.exp (-Y₀) + U ^ 2 * p * q * Real.exp (-Y₀) +
        K * p * q * Real.exp (-Y₀) := by gcongr
    _ = (U * p * q + U ^ 2 * p * q + K * p * q) * Real.exp (-Y₀) := by ring
    _ ≤ (r * Real.exp X₀ * (2 * Δ) * (2 * Δ) + (r * Real.exp X₀) ^ 2 * (2 * Δ) * (2 * Δ) +
        Real.exp X₀ * (2 * Δ) * (2 * Δ)) * Real.exp (-Y₀) := by gcongr
    _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
        mul_le_mul_of_nonneg_right (num_aux2 hr hΔ heX) (Real.exp_pos _).le

/-- The failure probability of the union of matchings. -/
private lemma matching_failure_le {ι : Type*} {K : Finset ι} {E : ι → ℝ} {r Δ X₀ Y₀ : ℝ}
    (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (heX : 1 ≤ Real.exp X₀) (hK : (K.card : ℝ) ≤ Real.exp X₀)
    (hE : ∀ k ∈ K, Y₀ ≤ E k) :
    ∑ k ∈ K, 2 * Real.exp (-E k) ≤
      64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) := by
  calc ∑ k ∈ K, 2 * Real.exp (-E k) ≤ ∑ k ∈ K, 2 * Real.exp (-Y₀) := by
        gcongr with k hk
        linarith [hE k hk]
    _ = 2 * K.card * Real.exp (-Y₀) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * Real.exp X₀ * Real.exp (-Y₀) := by gcongr
    _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
        mul_le_mul_of_nonneg_right (num_aux3 hr hΔ heX) (Real.exp_pos _).le

/-- The final comparison of expectations. -/
private lemma final_estimate {ω wM S P Δ ξ ν Dt q x₀ e : ℝ} (hω : 0 < ω) (hΔ : 0 < Δ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hP : 0 < P) (hq : 0 < q)
    (hDt : 0 < Dt)
    (hDtq : q * Dt = (1 + 2 * ξ) * Δ / P) (hx₀ : x₀ = (1 - ν) / Dt)
    (hS : |S - ω / P| ≤ ξ * (ω / P)) (hM : |wM - x₀ / q * S| < e * ω / (2 * Δ))
    (hsmall : ν + 4 * ξ ≤ e / 2) :
    |wM - ω / Δ| ≤ e * (ω / Δ) := by
  have hE : x₀ / q * S = (1 - ν) * (S * P) / ((1 + 2 * ξ) * Δ) := by
    have : Dt = (1 + 2 * ξ) * Δ / P / q := by rw [← hDtq]; field_simp
    rw [hx₀, this]; field_simp
  rw [abs_le] at hS
  have hZ1 : (1 - ξ) * ω ≤ S * P := by
    have := mul_le_mul_of_nonneg_right hS.1 hP.le
    have e1 : (ω / P - ξ * (ω / P)) * P = (1 - ξ) * ω := by field_simp
    nlinarith [this]
  have hZ2 : S * P ≤ (1 + ξ) * ω := by
    have := mul_le_mul_of_nonneg_right hS.2 hP.le
    have e1 : (ω / P + ξ * (ω / P)) * P = (1 + ξ) * ω := by field_simp
    nlinarith [this]
  have hden : 0 < (1 + 2 * ξ) * Δ := by positivity
  have hup : x₀ / q * S ≤ ω / Δ := by
    rw [hE, div_le_div_iff₀ hden hΔ]
    have h1 : (1 - ν) * (S * P) ≤ 1 * ((1 + ξ) * ω) := by
      apply mul_le_mul (by linarith) hZ2 _ zero_le_one
      nlinarith
    nlinarith
  have hlo : (1 - ν - 3 * ξ) * (ω / Δ) ≤ x₀ / q * S := by
    rw [hE, mul_div_assoc', div_le_div_iff₀ hΔ hden]
    have h1 : (1 - ν) * ((1 - ξ) * ω) ≤ (1 - ν) * (S * P) :=
      mul_le_mul_of_nonneg_left hZ1 (by linarith)
    have h2 : (1 - ν - 3 * ξ) * (1 + 2 * ξ) ≤ (1 - ν) * (1 - ξ) := by nlinarith
    have hωΔ : 0 < ω * Δ := by positivity
    nlinarith
  rw [abs_lt] at hM
  rw [abs_le]
  have hωΔ : 0 < ω / Δ := by positivity
  have hsplit : e * ω / (2 * Δ) = e / 2 * (ω / Δ) := by ring
  rw [hsplit] at hM
  constructor
  · nlinarith
  · nlinarith

/-- The numbers of classes: `p = ⌈Δ ^ b⌉₊` vertex classes and `q = ⌈Y / p ^ (r - 1)⌉₊` edge
classes, so that `q * p ^ (r - 1)` lies between `Y` and `2 * Y`. -/
private lemma exists_class_counts (r : ℕ) {Δ b Y : ℝ} (hb : 1 ≤ Δ ^ b)
    (hY : (2 * Δ ^ b) ^ (r - 1) ≤ Y) :
    ∃ p q : ℕ, Δ ^ b ≤ p ∧ (p : ℝ) ≤ 2 * Δ ^ b ∧ 0 < q ∧ Y ≤ q * (p : ℝ) ^ (r - 1) ∧
      q * (p : ℝ) ^ (r - 1) ≤ 2 * Y := by
  have hp_ge : Δ ^ b ≤ ⌈Δ ^ b⌉₊ := Nat.le_ceil _
  have hp_le : (⌈Δ ^ b⌉₊ : ℝ) ≤ 2 * Δ ^ b := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Δ ^ b)]
  set P : ℝ := (⌈Δ ^ b⌉₊ : ℝ) ^ (r - 1)
  have hP1 : 1 ≤ P := one_le_pow₀ (hb.trans hp_ge)
  have hPY : P ≤ Y := (pow_le_pow_left₀ (by linarith) hp_le _).trans hY
  have hYP : 0 ≤ Y / P := div_nonneg (by linarith) (by linarith)
  refine ⟨⌈Δ ^ b⌉₊, ⌈Y / P⌉₊, hp_ge, hp_le, Nat.ceil_pos.mpr (div_pos (by linarith)
    (by linarith)), ?_, ?_⟩
  · rw [← div_le_iff₀ (by linarith)]
    exact Nat.le_ceil _
  · have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hYP) (by linarith : 0 < P)
    rw [add_mul, div_mul_cancel₀ _ (by linarith), one_mul] at h2
    linarith

/-- `Δ ^ a / 2 ≤ Δ / Q` when `0 < Q ≤ 2 * Δ ^ (1 - a)`. -/
private lemma rpow_div_two_le_div {Δ a Q : ℝ} (hΔ : 0 < Δ) (hQ : 0 < Q)
    (hQY : Q ≤ 2 * Δ ^ (1 - a)) : Δ ^ a / 2 ≤ Δ / Q := by
  have hDY : Δ / Δ ^ (1 - a) = Δ ^ a := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hΔ _).ne', ← Real.rpow_add hΔ]
    simp
  rw [← hDY, div_div]
  exact div_le_div_of_nonneg_left hΔ.le hQ (by linarith)

/-- The codegree share of an edge class: `Δ ^ (1 - δ) / q ≤ Δ ^ ε / 2` when
`Δ ^ (1 - a) ≤ q * P`, `P ≤ X` and `2 * X * Δ ^ (a - δ) ≤ Δ ^ ε`. -/
private lemma rpow_div_le_rpow_div_two {Δ a δ ε q P X : ℝ} (hΔ : 0 < Δ) (hq : 0 < q)
    (hqP : Δ ^ (1 - a) ≤ q * P) (hPX : P ≤ X) (h3 : 2 * X * Δ ^ (a - δ) ≤ Δ ^ ε) :
    Δ ^ (1 - δ) / q ≤ Δ ^ ε / 2 := by
  have h1 : Δ ^ (1 - δ) / q ≤ Δ ^ (1 - δ) * P / Δ ^ (1 - a) := by
    rw [div_le_div_iff₀ hq (by positivity), mul_assoc, mul_comm P]
    exact mul_le_mul_of_nonneg_left hqP (by positivity)
  have h2 : Δ ^ (1 - δ) * P / Δ ^ (1 - a) = P * Δ ^ (a - δ) := by
    rw [mul_comm, mul_div_assoc, ← Real.rpow_sub hΔ]
    ring_nf
  have h4 : P * Δ ^ (a - δ) ≤ X * Δ ^ (a - δ) := by gcongr
  linarith

/-- The weight share of an edge class: `Δ ^ (-(1 + δ)) * (q * p ^ r) ≤ 4 * Δ ^ (-ε)` when
`q * p ^ (r - 1) ≤ 2 * Δ ^ (1 - a)`, `p ≤ 2 * Δ ^ b` and `b - a - δ ≤ -ε`. -/
private lemma rpow_mul_mul_pow_le {r : ℕ} (hr : 1 ≤ r) {Δ a b δ ε q p : ℝ} (hΔ : 1 ≤ Δ)
    (hp : 0 ≤ p) (hqP : q * p ^ (r - 1) ≤ 2 * Δ ^ (1 - a)) (hpX : p ≤ 2 * Δ ^ b)
    (hab : b - a - δ ≤ -ε) : Δ ^ (-(1 + δ)) * (q * p ^ r) ≤ 4 * Δ ^ (-ε) := by
  have hΔ0 : 0 < Δ := by linarith
  have h1 : q * p ^ r = q * p ^ (r - 1) * p := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  have h3 : Δ ^ (-(1 + δ)) * (2 * Δ ^ (1 - a) * (2 * Δ ^ b)) =
      4 * Δ ^ (-(1 + δ) + (1 - a) + b) := by
    rw [Real.rpow_add hΔ0, Real.rpow_add hΔ0]
    ring
  have h4 : Δ ^ (-(1 + δ) + (1 - a) + b) ≤ Δ ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hΔ (by linarith)
  rw [h1]
  calc _ ≤ Δ ^ (-(1 + δ)) * (2 * Δ ^ (1 - a) * (2 * Δ ^ b)) := by gcongr
    _ ≤ _ := by rw [h3]; linarith

/-- `(p ^ k) ^ 2 ≤ X ^ (2 * r)` for `0 ≤ p ≤ X`, `1 ≤ X` and `k ≤ r`. -/
private lemma pow_sq_le_pow_two_mul {p X : ℝ} {k r : ℕ} (hp : 0 ≤ p) (hpX : p ≤ X) (hX : 1 ≤ X)
    (hk : k ≤ r) : (p ^ k) ^ 2 ≤ X ^ (2 * r) := by
  calc (p ^ k) ^ 2 ≤ (X ^ k) ^ 2 := by gcongr
    _ = X ^ (2 * k) := by rw [← pow_mul, mul_comm]
    _ ≤ X ^ (2 * r) := pow_le_pow_right₀ hX (by omega)

/-- Thinning a distribution on matchings of `B` whose marginals are at least `x` gives a
distribution on matchings of `B` whose marginals are exactly `x`. -/
private lemma exists_matching_dist_marg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} {μ : Finset (Finset V) → ℝ} (hμ0 : ∀ M, 0 ≤ μ M)
    (hμ1 : ∑ M, μ M = 1) (hμsupp : ∀ M, μ M ≠ 0 → IsMatching M ∧ M ⊆ B) {x : ℝ} (hx0 : 0 ≤ x)
    (hmarg : ∀ e ∈ B, x ≤ marg μ e) :
    ∃ ν : Finset (Finset V) → ℝ, (∀ N, 0 ≤ ν N) ∧ ∑ N, ν N = 1 ∧
      (∀ N, ν N ≠ 0 → IsMatching N ∧ N ⊆ B) ∧ ∀ e ∈ B, marg ν e = x := by
  obtain ⟨ν, hν0, hν1, hνsupp, hνmarg⟩ := thinning hμ0 hμ1 hx0 hmarg
  refine ⟨ν, hν0, hν1, fun N hN => ?_, hνmarg⟩
  obtain ⟨M, hM, hNM, hNB⟩ := hνsupp N hN
  have hMm := (hμsupp M hM).1
  exact ⟨fun e he g hg heg => hMm e (hNM he) g (hNM hg) heg, hNB⟩

/-- Edges of classes in different vertex parts are disjoint. -/
private lemma disjoint_of_mem_cls_part {V : Type*} [Fintype V] [DecidableEq V] {p q : ℕ}
    {H : Finset (Finset V)} {τ : V → Fin p} {f : Finset V → Fin q} {i i' : Fin p} (hii : i ≠ i')
    {j j' : Fin q} {e g : Finset V} (he : e ∈ cls (part H τ) f i j)
    (hg : g ∈ cls (part H τ) f i' j') : Disjoint e g := by
  have he' : ∀ v ∈ e, τ v = i := (mem_filter.mp (cls_subset _ f i j he)).2
  have hg' : ∀ v ∈ g, τ v = i' := (mem_filter.mp (cls_subset _ f i' j' hg)).2
  rw [Finset.disjoint_left]
  intro v hve hvg
  exact hii ((he' v hve).symm.trans (hg' v hvg))

/-- If each of `p` vertex classes has weight within `ξ` of `w / p ^ r`, then their total is
within `ξ` of `w / P`, where `p ^ r = p * P`. -/
private lemma abs_sum_sub_div_le {p r : ℕ} {s : Fin p → ℝ} {w P ξ : ℝ} (hP : 0 < P)
    (hp : (p : ℝ) ≠ 0) (hpr : (p : ℝ) ^ r = p * P)
    (hs : ∀ i, |s i - w / (p : ℝ) ^ r| ≤ ξ * (w / (p : ℝ) ^ r)) :
    |∑ i, s i - w / P| ≤ ξ * (w / P) := by
  have e1 : w / P = ∑ _i : Fin p, w / (p : ℝ) ^ r := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hpr]
    field_simp
  rw [e1, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hs i)

/-- A nonnegative weight that is not positive on `H` vanishes on every `M ⊆ H`, so the weight
comparison holds trivially. -/
private lemma abs_weight_sub_le_of_not_pos {V : Type*} {H M : Finset (Finset V)}
    {w : Finset V → ℝ} (hMH : M ⊆ H) (hw0 : ∀ e ∈ H, 0 ≤ w e) (hw : ¬0 < weight w H)
    {c Δ : ℝ} : |weight w M - weight w H / Δ| ≤ c * (weight w H / Δ) := by
  have h0 : weight w H = 0 := le_antisymm (not_lt.mp hw) (sum_nonneg hw0)
  have hM0 : weight w M = 0 :=
    sum_eq_zero fun e he => (sum_eq_zero_iff_of_nonneg hw0).mp h0 e (hMH he)
  rw [h0, hM0]
  simp

/-- The pseudorandom matching theorem for a fixed `Δ` satisfying the numerical conditions,
assuming the nibble theorem `hnib`. -/
lemma exists_matching_of_matchingFacts {r : ℕ} (hr : 2 ≤ r) {δ ε a b ρ κ σ D₀ : ℝ} (hε : 0 < ε)
    (ha0 : 0 < a)
    (hb : b = 2 * a + 3 * ε) (hb1 : b ≤ 1) (ha5 : 5 * ε ≤ a)
    (hδa : a + 4 * ε ≤ δ) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    (hnib : ∀ D : ℝ, D₀ ≤ D → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (H : Finset (Finset V)), IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ D ^ κ) → (H.card : ℝ) ≤ Real.exp (D ^ σ) →
      ∃ μ : Finset (Finset V) → ℝ, (∀ M, 0 ≤ μ M) ∧ ∑ M, μ M = 1 ∧
        (∀ M, μ M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
        ∀ e ∈ H, (1 - D ^ (-ρ)) / D ≤ ∑ M, μ M * (if e ∈ M then 1 else 0))
    {Δ : ℝ} (F : MatchingFacts r δ ε a b ρ κ σ D₀ Δ)
    {V : Type} [Finite V] [DecidableEq V] {H : Finset (Finset V)} (huni : IsUniform H r)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ)
    (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ Δ ^ (1 - δ))
    (hcard : (H.card : ℝ) ≤ Real.exp (Δ ^ (ε ^ 2)))
    {ι : Type} [Fintype ι] {W : ι → Finset V → ℝ} (hW0 : ∀ k, ∀ e ∈ H, 0 ≤ W k e)
    (hι : (Fintype.card ι : ℝ) ≤ Real.exp (Δ ^ (ε ^ 2))) :
    ∃ M ⊆ H, IsMatching M ∧
      ∀ k, (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) →
        |weight (W k) M - weight (W k) H / Δ| ≤ Δ ^ (-ε) * (weight (W k) H / Δ) := by
  classical
  have := Fintype.ofFinite V
  have hD2 := F.h1
  have hD0 : 0 < Δ := by linarith
  have hD1 : 1 ≤ Δ := by linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set ξ : ℝ := Δ ^ (-(2 * ε)) with hξ
  have hξ0 : 0 < ξ := Real.rpow_pos_of_pos hD0 _
  have hξ1 : ξ ≤ 1 / 2 := F.h4
  set C : ℝ := Δ ^ (1 - δ) with hC
  have hC0 : 0 < C := Real.rpow_pos_of_pos hD0 _
  set η : ℝ := Δ ^ (-(1 + δ)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hD0 _
  set Xb : ℝ := 2 * Δ ^ b with hXb
  have hDb1 : 1 ≤ Δ ^ b := Real.one_le_rpow hD1 (by linarith)
  have hDbD : Δ ^ b ≤ Δ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 hb1
  have hXb1 : 1 ≤ Xb := by rw [hXb]; linarith
  obtain ⟨p, q, hp_ge, hp_le, hq0, hqP_ge, hqP_le⟩ := exists_class_counts r hDb1 F.h2
  have hp1 : (1 : ℝ) ≤ p := hDb1.trans hp_ge
  have hp0 : 0 < p := by exact_mod_cast (lt_of_lt_of_le one_pos hp1)
  have hpD : (p : ℝ) ≤ 2 * Δ := by linarith
  set P : ℝ := (p : ℝ) ^ (r - 1) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ hp1
  have hPX : P ≤ Xb ^ (r - 1) := pow_le_pow_left₀ (by linarith) hp_le _
  set Y : ℝ := Δ ^ (1 - a) with hY
  have hpr : (p : ℝ) ^ r = p * P := by
    rw [hPdef, ← pow_succ']; congr 1; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hYD : Y ≤ Δ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 (by linarith : 1 - a ≤ 1)
  have hq_le : (q : ℝ) ≤ 2 * Δ := by
    have : (q : ℝ) ≤ q * P := le_mul_of_one_le_right hqR.le hP1
    linarith
  have hne : ∀ e ∈ H, e.Nonempty := fun e he => by rw [← card_pos, huni e he]; omega
  set U := H.biUnion id with hU
  set X₀ : ℝ := Δ ^ (ε ^ 2) with hX₀
  set Y₀ : ℝ := Δ ^ ε / 64 with hY₀
  have heX : 1 ≤ Real.exp X₀ := Real.one_le_exp (Real.rpow_pos_of_pos hD0 _).le
  have hUcard : (U.card : ℝ) ≤ r * Real.exp X₀ := by
    have : U.card ≤ H.card * r := card_biUnion_le_card_mul H id r fun e he => (huni e he).le
    calc (U.card : ℝ) ≤ H.card * r := by exact_mod_cast this
      _ ≤ r * Real.exp X₀ := by rw [mul_comm]; gcongr
  set K : Finset ι := univ.filter (fun k => (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) ∧
    0 < weight (W k) H) with hK
  have hKcard : (K.card : ℝ) ≤ Real.exp X₀ :=
    le_trans (by exact_mod_cast card_le_univ K) hι
  have hWpos : ∀ k ∈ K, 0 < weight (W k) H := fun k hk => (mem_filter.mp hk).2.2
  have hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H := by
    intro k hk e he
    have h := (mem_filter.mp hk).2.1 e he
    have hpos : 0 < Δ ^ (1 + δ) := Real.rpow_pos_of_pos hD0 _
    rw [hη, Real.rpow_neg hD0.le, ← div_eq_inv_mul, le_div_iff₀ hpos]
    exact h
  have hunion : 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) < 1 := by
    have := F.h6
    rw [(by rw [hX₀, hY₀]; ring : 2 * Δ ^ (ε ^ 2) - Δ ^ ε / 64 = X₀ + X₀ + -Y₀),
      Real.exp_add, Real.exp_add] at this
    linarith
  have hE2 := e2_bound hD0 hξ (by linarith) hC hp1 hP1
    (pow_sq_le_pow_two_mul (Nat.cast_nonneg _) hp_le hXb1 (Nat.sub_le r 1)) F.h5
  have hE1 := e1_bound hD0 hξ (by linarith) hη hp1
    (pow_sq_le_pow_two_mul (Nat.cast_nonneg _) hp_le hXb1 le_rfl) F.h5
  obtain ⟨τ, hτdeg, hτw⟩ := vertex_partition hp0 (by omega) huni hD0 hC0 hη0 hξ0
    hdeg hcod (fun k _ => hW0 k) hWpos hWmax
    ((vertex_failure_le hrR hD1 heX (Nat.cast_nonneg _) hUcard (Nat.cast_nonneg _) hKcard
      (Nat.cast_nonneg _) hpD hE1 hE2).trans_lt hunion)
  set A : Fin p → Finset (Finset V) := part H τ with hAdef
  set m : ℝ := Δ / (q * P) with hmdef
  have hqP0 : 0 < (q : ℝ) * P := by positivity
  have hm_ge : Δ ^ a / 2 ≤ m := rpow_div_two_le_div hD0 hqP0 hqP_le
  set D₁ : ℝ := (1 + ξ) * Δ / P with hD₁
  set t₃ : ℝ := ξ * Δ / (q * P) with ht₃
  set t₄ : ℝ := Δ ^ ε / 2 with ht₄
  set β : ℝ := (1 + ξ) / (p : ℝ) ^ r with hβ
  set γ : ℝ := 1 / (2 * q * (p : ℝ) ^ r) with hγ
  have ht₃0 : 0 < t₃ := by positivity
  have ht₄0 : 0 < t₄ := by have := Real.rpow_pos_of_pos hD0 ε; positivity
  have hβ0 : 0 ≤ β := by positivity
  have hγ0 : 0 < γ := by positivity
  have hD₁q : D₁ / q = (1 + ξ) * m := by
    rw [hD₁, hmdef]; field_simp
  have ht₃m : t₃ = ξ * m := by rw [ht₃, hmdef]; ring
  have hWA : ∀ k ∈ K, ∀ i, weight (W k) (A i) ≤ β * weight (W k) H := by
    intro k hk i
    have h := hτw k hk i
    rw [abs_le] at h
    have : β * weight (W k) H = weight (W k) H / (p : ℝ) ^ r +
        ξ * (weight (W k) H / (p : ℝ) ^ r) := by rw [hβ]; ring
    rw [this]; linarith [h.2]
  have hCq : C / q ≤ t₄ := rpow_div_le_rpow_div_two hD0 hqR hqP_ge hPX F.h3
  have hCq0 : 0 ≤ C / q := by positivity
  have hE3 : Y₀ ≤ t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)) := by
    have := e3_bound hD1 hξ hξ1 hm_ge ha5
    rw [mul_div_assoc, hD₁q, ht₃m]; exact this
  have hE4 : Y₀ ≤ t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)) := by
    have := e4_bound hD0 ht₄ hCq0 hCq
    rw [mul_div_assoc]; exact this
  have hηqp : η * (q * (p : ℝ) ^ r) ≤ 4 * Δ ^ (-ε) :=
    rpow_mul_mul_pow_le (by omega) hD1 (Nat.cast_nonneg _) hqP_le hp_le
      (by rw [hb]; linarith)
  have hE5 : Y₀ ≤ γ ^ 2 / (2 * η * (β / q + γ)) :=
    e5_bound hD0 hξ0.le hξ1 hη0 hqR (by positivity) hβ hγ hηqp
  obtain ⟨f, hfdeg, hfcod, hfw⟩ := edge_partition hq0 (A := A) (fun i => part_subset H τ i)
    ht₃0 ht₄0 (fun i x => hτdeg x i)
    (fun i x y hxy => le_trans (by exact_mod_cast codegree_mono (part_subset H τ i) x y)
      (hcod x y hxy))
    hη0 hβ0 hγ0 (fun k _ => hW0 k) hWpos hWmax hWA
    ((edge_failure_le hrR hD1 heX (Nat.cast_nonneg _) hUcard (Nat.cast_nonneg _) hKcard
      (Nat.cast_nonneg _) hpD (Nat.cast_nonneg _) hq_le hE3 hE4 hE5).trans_lt hunion)
  set B : Fin p → Fin q → Finset (Finset V) := fun i j => cls A f i j with hBdef
  have hBH : ∀ i j, B i j ⊆ H := fun i j => (cls_subset A f i j).trans (part_subset H τ i)
  set Dt : ℝ := D₁ / q + t₃ with hDt
  have hm0 : 0 < m := lt_of_lt_of_le (by have := F.h11; linarith) hm_ge
  have hDt_eq : Dt = (1 + 2 * ξ) * m := by rw [hDt, hD₁q, ht₃m]; ring
  have hDt_ge : Δ ^ a / 2 ≤ Dt := by
    rw [hDt_eq]
    exact hm_ge.trans (le_mul_of_one_le_left hm0.le (by linarith))
  have hDt1 : 1 ≤ Dt := F.h11.trans hDt_ge
  have hDt0 : 0 < Dt := by linarith
  set νr : ℝ := Dt ^ (-ρ) with hνr
  have hνr0 : 0 ≤ νr := (Real.rpow_pos_of_pos hDt0 _).le
  have hνr_le : νr ≤ (Δ ^ a / 2) ^ (-ρ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [F.h11]) hDt_ge (by linarith)
  have hνr1 : νr ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hDt1 (by linarith)
  set x₀ : ℝ := (1 - νr) / Dt with hx₀
  have hx₀0 : 0 ≤ x₀ := div_nonneg (by linarith) hDt0.le
  have hdist : ∀ i j, ∃ ν : Finset (Finset V) → ℝ, (∀ N, 0 ≤ ν N) ∧ ∑ N, ν N = 1 ∧
      (∀ N, ν N ≠ 0 → IsMatching N ∧ N ⊆ B i j) ∧ ∀ e ∈ B i j, marg ν e = x₀ := by
    intro i j
    have hcodB : ∀ u w, u ≠ w → (codegree (B i j) u w : ℝ) ≤ Dt ^ κ := fun u w huw => by
      linarith [hfcod i j u w huw, F.h8.trans (Real.rpow_le_rpow (by linarith [F.h11]) hDt_ge hκ)]
    have hcardB : ((B i j).card : ℝ) ≤ Real.exp (Dt ^ σ) := by
      have h1 : ((B i j).card : ℝ) ≤ H.card := by exact_mod_cast card_le_card (hBH i j)
      have h2 : X₀ ≤ Dt ^ σ := F.h9.trans (Real.rpow_le_rpow (by linarith [F.h11]) hDt_ge hσ)
      exact h1.trans (hcard.trans (Real.exp_le_exp.mpr h2))
    obtain ⟨μ, hμ0, hμ1, hμsupp, hμmarg⟩ := hnib Dt (F.h7.trans hDt_ge) V (B i j)
      (fun e he => huni e (hBH i j he)) (fun v => hfdeg i j v) hcodB hcardB
    exact exists_matching_dist_marg_eq hμ0 hμ1 hμsupp hx₀0 hμmarg
  choose ν hν0 hν1 hνsupp hνmarg using hdist
  have hdisj : ∀ i i', i ≠ i' → ∀ j j', ∀ e ∈ B i j, ∀ g ∈ B i' j', Disjoint e g :=
    fun _ _ hii _ _ _ he _ hg => disjoint_of_mem_cls_part hii he hg
  set c : ι → ℝ := fun k => (β / q + γ) * weight (W k) H with hcdef
  set t : ι → ℝ := fun k => Δ ^ (-ε) * weight (W k) H / (2 * Δ) with htdef
  have hu0 : 0 < β / q + γ := by positivity
  have hc : ∀ k ∈ K, 0 < c k := fun k hk => mul_pos hu0 (hWpos k hk)
  have ht : ∀ k ∈ K, 0 < t k := fun k hk => by
    have := hWpos k hk; have := Real.rpow_pos_of_pos hD0 (-ε); simp only [htdef]; positivity
  have hcb : ∀ k ∈ K, ∀ i j, weight (W k) (B i j) ≤ c k := by
    intro k hk i j
    have := hfw k hk i j
    simp only [hcdef]
    calc weight (W k) (B i j) ≤ β * weight (W k) H / q + γ * weight (W k) H := this
      _ = (β / q + γ) * weight (W k) H := by ring
  have hE6 : ∀ k ∈ K, Y₀ ≤ t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k)) := by
    intro k hk
    simp only [htdef, hcdef]
    exact e6_bound hD1 hξ0.le hξ1 hε.le ha0.le hqR hp_ge (by linarith) hY hqP_ge hpr hβ hγ
      hb (hWpos k hk)
  obtain ⟨M, hMH, hMm, hMw⟩ := random_matching hq0 hne hBH hdisj hν0 hν1 hνsupp
    hνmarg (fun k _ => hW0 k) hc ht hcb
    ((matching_failure_le hrR hD1 heX hKcard hE6).trans_lt hunion)
  refine ⟨M, hMH, hMm, fun k hk => ?_⟩
  by_cases hkK : k ∈ K
  · have hω := hWpos k hkK
    have hfib : ∑ i, ∑ j, weight (W k) (B i j) = ∑ i, weight (W k) (A i) :=
      sum_congr rfl fun i _ => sum_fiberwise (A i) f (W k)
    have hS : |∑ i, weight (W k) (A i) - weight (W k) H / P| ≤ ξ * (weight (W k) H / P) :=
      abs_sum_sub_div_le (by linarith) (by exact_mod_cast hp0.ne') hpr (hτw k hkK)
    have hDtq : (q : ℝ) * Dt = (1 + 2 * ξ) * Δ / P := by
      rw [hDt_eq, hmdef]; field_simp
    have hM := hMw k hkK
    rw [hfib] at hM
    exact final_estimate hω hD0 hξ0.le hξ1 hνr0 hνr1 (by linarith) hqR hDt0 hDtq hx₀ hS hM
      (by linarith [F.h10])
  · exact abs_weight_sub_le_of_not_pos hMH (hW0 k) fun hpos =>
      hkK (mem_filter.mpr ⟨mem_univ _, hk, hpos⟩)

end Pseudorandom
