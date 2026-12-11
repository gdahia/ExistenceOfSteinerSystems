/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Nibble.Process
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.FiniteProductSpace.Bernstein
import ExistenceOfSteinerSystems.Real.Asymptotics
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Almost uniform marginals of the nibble

Let `2 ≤ r`, `0 < ρ`, `0 ≤ κ`, `0 ≤ σ` and `0 < s` with `(2 * r + 4) * ρ + κ + σ + s ≤ 1`. For
`Real.exp (16 * r / (ρ * s ^ 2)) ≤ D`, every `r`-uniform hypergraph `H` with degrees at most `D`,
codegrees at most `D ^ κ` and at most `Real.exp (D ^ σ)` edges carries a probability distribution
on its matchings in which every edge is used with probability at least `(1 - D ^ (-ρ)) / D`.

The proof runs the nibble with `θ = D ^ (-(2 * ρ))`, `η = θ ^ 2`, `⌈2 * ρ * Real.log D / θ⌉₊`
rounds and degree bounds `D * (Real.exp (-((r - 1) * θ)) * (1 + 2 * η)) ^ t`.

Adapted from `PseudorandomLib/NibbleMarginal.lean` in Juan Pablo Traverso Gianini's formalization
of Ehard, Glock and Joos, *Pseudorandom hypergraph matchings*, commit
`3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f` (Apache-2.0):
https://github.com/jtraverso/pseudorandom-hypergraph-matchings/tree/3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f

## Main statements

* `Pseudorandom.Nibble.nibble_marginal`: the nibble produces a random matching with almost uniform
  marginals.
-/

public section

namespace Pseudorandom.Nibble

open Finset

/-! ## The numerical conditions on `D` -/

/-- The numerical conditions on `D` used by the nibble. -/
private structure NibbleFacts (r : ℕ) (ρ κ σ D : ℝ) : Prop where
  h1 : 1 ≤ D
  h2 : 4 * r ≤ D ^ (2 * ρ)
  h4 : 4 * r ^ 2 * Real.exp r ≤ D ^ (1 - κ - 2 * r * ρ)
  h5 : Real.exp r ≤ D ^ (1 - 2 * (r - 1) * ρ)
  h6 : Real.log r + (3 + 2 * ρ) * Real.log D + D ^ σ ≤
    D ^ (1 - (2 * r + 4) * ρ - κ) / (24 * r ^ 2 * Real.exp r)
  h7 : r + 5 ≤ D ^ ρ
  h8 : 2 * ρ * Real.log D * D ^ (2 * ρ) + 1 ≤ D

/-- `24 * r ^ 2 * Real.exp r ≤ Real.exp (6 * r)` for `2 ≤ r`. -/
private lemma mul_sq_mul_exp_le_exp {r : ℝ} (hr : 2 ≤ r) :
    24 * r ^ 2 * Real.exp r ≤ Real.exp (6 * r) := by
  have h3 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * r)
  have h2 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * r)
  rw [(by ring : 6 * r = 3 * r + 2 * r + r), Real.exp_add, Real.exp_add]
  gcongr
  · nlinarith
  · nlinarith

/-- The numerical conditions hold for `Real.exp (16 * r / (ρ * s ^ 2)) ≤ D`, where `s` is a slack
in `(2 * r + 4) * ρ + κ + σ < 1`. -/
private lemma nibbleFacts_of_exp_le {r : ℕ} (hr : 2 ≤ r) {ρ κ σ s D : ℝ} (hρ : 0 < ρ)
    (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (hs : 0 < s) (hsum : (2 * r + 4) * ρ + κ + σ + s ≤ 1)
    (hD : Real.exp (16 * r / (ρ * s ^ 2)) ≤ D) : NibbleFacts r ρ κ σ D := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ8 : 8 * ρ ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hρs : 8 * (ρ * s) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hs1 hρ.le]
  have hT : 256 ≤ 16 * r / (ρ * s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ ρ * s)]
  have hD1 : 1 ≤ D := (Real.one_le_exp (by linarith)).trans hD
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hDρ : Real.exp (16 * r) ≤ D ^ ρ := by
    refine exp_le_rpow hρ ((Real.exp_le_exp.2 ?_).trans hD)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right hρ.le (pow_le_one₀ hs.le hs1))
  have hDs : Real.exp (128 * r) ≤ D ^ s := by
    refine exp_le_rpow hs ((Real.exp_le_exp.2 ?_).trans hD)
    rw [div_le_div_iff₀ hs (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hρs (by positivity : (0 : ℝ) ≤ 16 * r * s)]
  have hlog : Real.exp (8 * r) * Real.log D ≤ D ^ s := by
    refine exp_mul_log_le_rpow (by positivity) hs ((Real.exp_le_exp.2 ?_).trans hD)
    rw [div_add_div _ _ hs.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hρs (by positivity : (0 : ℝ) ≤ 16 * r * s ^ 3),
      mul_le_mul_of_nonneg_left hρ8 (by positivity : (0 : ℝ) ≤ s ^ 3),
      (by positivity : (0 : ℝ) ≤ s ^ 3)]
  have hr5 : r + 5 ≤ D ^ ρ := by linarith [Real.add_one_le_exp (16 * r)]
  have hrD : r + 5 ≤ D :=
    hr5.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hD1 (by linarith : ρ ≤ 1))
  have hDs' : Real.exp (6 * r) * 2 ≤ D ^ s := by
    grw [← hDs, (by ring : 128 * (r : ℝ) = 6 * r + 122 * r), Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (122 * r)]
  have hexp := mul_sq_mul_exp_le_exp hr'
  refine ⟨hD1, ?_, ?_, ?_, ?_, hr5, ?_⟩
  · grw [← Real.rpow_le_rpow_of_exponent_le hD1 (by linarith : ρ ≤ 2 * ρ)]
    linarith [Real.add_one_le_exp (16 * r)]
  · grw [← Real.rpow_le_rpow_of_exponent_le hD1 (by nlinarith : s ≤ 1 - κ - 2 * r * ρ)]
    nlinarith [Real.exp_pos r]
  · grw [← Real.rpow_le_rpow_of_exponent_le hD1 (by nlinarith : s ≤ 1 - 2 * (r - 1) * ρ),
      ← hDs]
    gcongr
    linarith
  · have hγ : D ^ s * D ^ σ ≤ D ^ (1 - (2 * r + 4) * ρ - κ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
    have hσ1 : 1 ≤ D ^ σ := Real.one_le_rpow hD1 hσ
    have hlr : Real.log r ≤ Real.log D := Real.log_le_log (by positivity) (by linarith)
    have h10 : 10 * Real.exp (6 * r) ≤ Real.exp (8 * r) := by
      rw [(by ring : 8 * (r : ℝ) = 6 * r + 2 * r), Real.exp_add, mul_comm]
      gcongr
      nlinarith [Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * r)]
    rw [le_div_iff₀ (by positivity)]
    calc (Real.log r + (3 + 2 * ρ) * Real.log D + D ^ σ) * (24 * r ^ 2 * Real.exp r)
        = (Real.log r + (3 + 2 * ρ) * Real.log D) * (24 * r ^ 2 * Real.exp r) +
          D ^ σ * (24 * r ^ 2 * Real.exp r) := by ring
      _ ≤ 5 * Real.log D * Real.exp (6 * r) + D ^ σ * Real.exp (6 * r) := by
          exact add_le_add (mul_le_mul (by nlinarith) hexp (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ ≤ D ^ s * D ^ σ / 2 + D ^ s * D ^ σ / 2 := by
          gcongr
          · nlinarith [mul_le_mul_of_nonneg_right h10 hL, le_mul_of_one_le_right
              (by positivity : (0 : ℝ) ≤ D ^ s) hσ1]
          · nlinarith [mul_le_mul_of_nonneg_right hDs' (by positivity : (0 : ℝ) ≤ D ^ σ)]
      _ = D ^ s * D ^ σ := by ring
      _ ≤ _ := hγ
  · have hc : 0 < 1 - 2 * ρ := by linarith
    have h8 : 8 / (1 - 2 * ρ) ^ 2 ≤ 16 * r / (ρ * s ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hlog' := exp_mul_log_le_rpow le_rfl hc ((Real.exp_le_exp.2 (by simpa using h8)).trans hD)
    rw [Real.exp_zero, one_mul] at hlog'
    have hpow : D ^ (1 - 2 * ρ) * D ^ (2 * ρ) = D := by
      rw [← Real.rpow_add (by linarith)]; simp
    have hpos : 0 < D ^ (2 * ρ) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_right hlog' hpos.le, mul_nonneg hL hpos.le,
      mul_le_mul_of_nonneg_right hρ8 (mul_nonneg hL hpos.le)]

/-! ## Elementary inequalities -/

private lemma exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := exp_le_one_add_add_sq_div (x := y) (r := 1 / 2) (by rw [abs_of_nonneg hy0]; exact hy1)
    (by norm_num)
  have : y ^ 2 / (2 * (1 - 1 / 2)) = y ^ 2 := by ring
  rw [this] at h
  nlinarith

private lemma one_sub_exp_neg_le {a : ℝ} : 1 - Real.exp (-a) ≤ a := by
  linarith [Real.one_sub_le_exp_neg a]

private lemma one_sub_exp_neg_ge {a : ℝ} (ha : 0 ≤ a) : a - a ^ 2 / 2 ≤ 1 - Real.exp (-a) := by
  have h1 := Real.quadratic_le_exp_of_nonneg ha
  have hpos : 0 < 1 + a + a ^ 2 / 2 := by positivity
  have h2 : Real.exp (-a) ≤ 1 / (1 + a + a ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + a + a ^ 2 / 2) ≤ 1 - a + a ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (a ^ 2)]
  linarith

/-- `q ^ t - t * bb ≤ Lseq r K U a D lam t` when every round has survival factor `q` and failure
probability at most `bb`. -/
private lemma Lseq_ge {V : Type*} {r : ℕ} {K : ℝ} {U : Finset V} {a D lam : ℕ → ℝ}
    {q bb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hbb : 0 ≤ bb)
    (hq : ∀ t, Real.exp (-(a t * (r * D t))) = q) (hb : ∀ t, beta r K U a D lam t ≤ bb) :
    ∀ t : ℕ, q ^ t - t * bb ≤ Lseq r K U a D lam t
  | 0 => by simp [Lseq]
  | t + 1 => by
    have ih := Lseq_ge hq0 hq1 hbb hq hb t
    simp only [Lseq, hq t]
    have h1 : (q ^ t - t * bb) * q ≤ Lseq r K U a D lam t * q :=
      mul_le_mul_of_nonneg_right ih hq0
    have h2 : t * bb * q ≤ t * bb := by
      have : (0 : ℝ) ≤ t * bb := by positivity
      nlinarith
    have h3 := hb t
    have h4 : (q ^ t - t * bb) * q = q ^ (t + 1) - t * bb * q := by ring
    push_cast
    linarith

/-- The final numerical estimate for the marginals. -/
private lemma marginal_sum_bound {T : ℕ} {r θ q y bb D : ℝ} {as L : ℕ → ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 8) (hD : 1 ≤ D) (hTD : (T : ℝ) ≤ D) (hbb : 0 ≤ bb)
    (hDbb : D ^ 3 * bb ≤ θ) (hy1 : y < 1) (h1y : 1 - y ≤ θ * (1 + 2 * θ))
    (hyT : y ^ T ≤ θ) (hr0 : 0 ≤ r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqr : 1 - r * θ ≤ q) (has0 : ∀ t, 0 ≤ as t) (has1 : ∀ t, as t ≤ θ)
    (hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D)
    (hL : ∀ t, q ^ t - t * bb ≤ L t) :
    1 - (r + 5) * θ ≤ D * ∑ t ∈ range T, L t * ((1 - Real.exp (-as t)) * q) := by
  have hD0 : 0 < D := by linarith
  have hterm : ∀ t ∈ range T, θ * q * y ^ t / D * (1 - θ / 2) - t * bb * θ ≤
      L t * ((1 - Real.exp (-as t)) * q) := by
    intro t ht
    have htT := mem_range.mp ht
    have ha0 := has0 t
    have ha1 := has1 t
    have hF0 : 0 ≤ (1 - Real.exp (-as t)) * q := by
      have : Real.exp (-as t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg (by linarith) hq0
    have hFle : (1 - Real.exp (-as t)) * q ≤ as t * q :=
      mul_le_mul_of_nonneg_right one_sub_exp_neg_le hq0
    have hFge : (as t - as t ^ 2 / 2) * q ≤ (1 - Real.exp (-as t)) * q :=
      mul_le_mul_of_nonneg_right (one_sub_exp_neg_ge ha0) hq0
    have hqt0 : 0 ≤ q ^ t := pow_nonneg hq0 t
    have h1 : (q ^ t - t * bb) * ((1 - Real.exp (-as t)) * q) ≤
        L t * ((1 - Real.exp (-as t)) * q) := mul_le_mul_of_nonneg_right (hL t) hF0
    have h2 : q ^ t * ((as t - as t ^ 2 / 2) * q) ≤ q ^ t * ((1 - Real.exp (-as t)) * q) :=
      mul_le_mul_of_nonneg_left hFge hqt0
    have htb : (0 : ℝ) ≤ t * bb := by positivity
    have h3 : t * bb * ((1 - Real.exp (-as t)) * q) ≤ t * bb * θ := by
      apply mul_le_mul_of_nonneg_left _ htb
      calc _ ≤ as t * q := hFle
        _ ≤ θ * 1 := mul_le_mul ha1 hq1 hq0 hθ0.le
        _ = θ := mul_one θ
    have h4 : q ^ t * ((as t - as t ^ 2 / 2) * q) =
        q ^ (t + 1) * as t * (1 - as t / 2) := by ring
    have h5 : θ * q * y ^ t / D * (1 - θ / 2) ≤ q ^ (t + 1) * as t * (1 - as t / 2) := by
      rw [← hmain t htT]
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul] at hsum
  have hs1 : ∑ i ∈ range T, θ * q * y ^ i / D = θ * q / D * ∑ i ∈ range T, y ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hs1] at hsum
  have hgeom : ∑ t ∈ range T, y ^ t = (1 - y ^ T) / (1 - y) := by
    rw [geom_sum_eq hy1.ne, div_eq_div_iff (by linarith) (by linarith)]; ring
  have hgeom2 : (1 - θ) / (1 + 2 * θ) ≤ θ * ∑ t ∈ range T, y ^ t := by
    rw [hgeom, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith)]
    have : 0 ≤ 1 - θ := by linarith
    nlinarith
  have hcnt : ∑ t ∈ range T, (t : ℝ) ≤ D ^ 2 := by
    calc ∑ t ∈ range T, (t : ℝ) ≤ ∑ t ∈ range T, (T : ℝ) :=
          sum_le_sum fun t ht => by exact_mod_cast (mem_range.mp ht).le
      _ = (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ D ^ 2 := by gcongr
  have hA : 1 - 7 / 2 * θ ≤ (1 - θ / 2) * ((1 - θ) / (1 + 2 * θ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg θ, mul_pos hθ0 hθ0, mul_pos (mul_pos hθ0 hθ0) hθ0]
  have hstep1 : D * (θ * q / D * (∑ t ∈ range T, y ^ t) * (1 - θ / 2)) =
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) := by
    field_simp
  have hstep2 : D * ((∑ t ∈ range T, (t : ℝ)) * bb * θ) ≤ θ ^ 2 := by
    have : D * ((∑ t ∈ range T, (t : ℝ)) * bb * θ) ≤ D * (D ^ 2 * bb * θ) := by
      gcongr
    calc _ ≤ D * (D ^ 2 * bb * θ) := this
      _ = (D ^ 3 * bb) * θ := by ring
      _ ≤ θ * θ := by gcongr
      _ = θ ^ 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum hD0.le
  rw [mul_sub, hstep1] at hmul
  have hB : q * (1 - θ / 2) * ((1 - θ) / (1 + 2 * θ)) ≤
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) :=
    mul_le_mul_of_nonneg_left hgeom2 (by nlinarith)
  have hC : (1 - r * θ) * (1 - 7 / 2 * θ) ≤ q * ((1 - θ / 2) * ((1 - θ) / (1 + 2 * θ))) := by
    apply mul_le_mul hqr hA (by linarith) hq0
  rw [← sum_mul] at hmul
  have hθθ : θ ^ 2 ≤ θ / 8 := by nlinarith
  have hrθθ : 0 ≤ r * θ ^ 2 := by positivity
  nlinarith

/-- One step of the degree recursion: with `θ` small and the degree bound `Dt` large, the
expected new degree plus the deviation `θ ^ 2 * Dt * c` stays below `Dt * (c * (1 + 2 * θ ^ 2))`,
where `c = Real.exp (-((r - 1) * θ))`. -/
private lemma degree_step_le {r : ℕ} (hr : 2 ≤ r) {θ K Dmin Dt : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1 / 8) (hθDmin : 4 * (r : ℝ) ^ 2 * K ≤ θ * Dmin) (hDt : Dmin ≤ Dt)
    (hDt0 : 0 < Dt) (hK : 0 < K) :
    Dt * Real.exp (-(θ / Dt * (((r - 1 : ℕ) : ℝ) * Dt - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) +
        θ ^ 2 * Dt * Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) ≤
      Dt * (Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) * (1 + 2 * θ ^ 2)) := by
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set y := θ * ((r - 1 : ℕ) : ℝ) ^ 2 * K / Dt with hydef
  have hy0 : 0 ≤ y := by positivity
  have hyη : y ≤ θ ^ 2 / 2 := by
    rw [hydef, div_le_iff₀ hDt0]
    have hr1' : ((r - 1 : ℕ) : ℝ) ^ 2 ≤ r ^ 2 := by rw [hr1]; nlinarith
    have h1 : θ * ((r - 1 : ℕ) : ℝ) ^ 2 * K ≤ θ * (r ^ 2 * K) := by
      rw [mul_assoc]; gcongr
    have h2 : θ * (r ^ 2 * K) ≤ θ * (θ * Dmin / 4) := by
      gcongr; linarith
    have h3 : θ * θ * Dmin ≤ θ * θ * Dt := by gcongr
    nlinarith [mul_pos (mul_pos hθ hθ) hDt0]
  have hey : Real.exp y ≤ 1 + θ ^ 2 := by
    have := exp_le_one_add_two_mul hy0 (by nlinarith)
    linarith
  have heq : Real.exp (-(θ / Dt * (((r - 1 : ℕ) : ℝ) * Dt - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) =
      Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) * Real.exp y := by
    rw [← Real.exp_add, hydef]; congr 1; field_simp; ring
  rw [heq]
  have hc0 := Real.exp_pos (-(((r - 1 : ℕ) : ℝ) * θ))
  calc _ ≤ Dt * (Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) * (1 + θ ^ 2)) +
        θ ^ 2 * Dt * Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) := by gcongr
    _ = _ := by ring

/-- The exponent in the failure probability of a round is at least `E`. -/
private lemma failure_exponent_le {r : ℕ} (hr : 2 ≤ r) {θ K Dmin Dt c E Z : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1 / 8) (hK : 0 < K) (hDt : Dmin ≤ Dt) (hDt0 : 0 < Dt) (hc34 : 3 / 4 ≤ c)
    (hc1 : c ≤ 1) (hE0 : 0 ≤ E) (hZ0 : 0 ≤ Z) (hZ : 6 * E * r ^ 2 * K = Z / 4)
    (hθ3 : θ ^ 3 * Dmin = Z) :
    E ≤ (θ ^ 2 * Dt * c) ^ 2 /
      (2 * (2 * (θ / Dt) * r ^ 2 * K * Dt ^ 2 + r * K * (θ ^ 2 * Dt * c))) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hc0 : 0 < c := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hden : 2 * (2 * (θ / Dt) * r ^ 2 * K * Dt ^ 2 + r * K * (θ ^ 2 * Dt * c)) ≤
      6 * θ * r ^ 2 * K * Dt := by
    have hrr : (r : ℝ) ≤ r ^ 2 := by nlinarith
    have hθθ : θ ^ 2 ≤ θ := by nlinarith
    have h1 : r * K * (θ ^ 2 * Dt * c) ≤ r ^ 2 * K * (θ * Dt * 1) := by gcongr
    have h2 : 2 * (θ / Dt) * r ^ 2 * K * Dt ^ 2 = 2 * θ * r ^ 2 * K * Dt := by field_simp
    linarith
  have h0 : 0 ≤ θ ^ 3 * Dmin := by rw [hθ3]; exact hZ0
  have hZle : Z * (9 / 16) ≤ θ ^ 3 * Dt * c ^ 2 := by
    rw [← hθ3]
    have : θ ^ 3 * Dmin ≤ θ ^ 3 * Dt := by gcongr
    have hc2 : 9 / 16 ≤ c ^ 2 := by nlinarith
    nlinarith
  calc E * (2 * (2 * (θ / Dt) * r ^ 2 * K * Dt ^ 2 + r * K * (θ ^ 2 * Dt * c)))
      ≤ E * (6 * θ * r ^ 2 * K * Dt) := mul_le_mul_of_nonneg_left hden hE0
    _ = θ * Dt * (6 * E * r ^ 2 * K) := by ring
    _ ≤ θ * Dt * (θ ^ 3 * Dt * c ^ 2) := by
        rw [hZ]; gcongr; linarith
    _ = (θ ^ 2 * Dt * c) ^ 2 := by ring

/-- `D ^ 3` times the failure bound is at most `D ^ (-(2 * ρ))`. -/
private lemma cube_mul_failure_le {r : ℕ} (hr : 2 ≤ r) {ρ σ D E : ℝ} (hD0 : 0 < D)
    (h6 : Real.log r + (3 + 2 * ρ) * Real.log D + D ^ σ ≤ E) :
    D ^ 3 * (r * Real.exp (D ^ σ) * Real.exp (-E)) ≤ D ^ (-(2 * ρ)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have e1 : D ^ 3 * (r * Real.exp (D ^ σ) * Real.exp (-E)) =
      Real.exp (3 * Real.log D + Real.log r + D ^ σ - E) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hrpos,
      (by norm_num : 3 * Real.log D = ((3 : ℕ) : ℝ) * Real.log D), Real.exp_natCast_mul,
      Real.exp_log hD0, Real.exp_neg]
    field_simp
  rw [e1, Real.rpow_def_of_pos hD0 (-(2 * ρ)), Real.exp_le_exp]
  linarith

/-- `1 - Real.exp (-θ) / (1 + 2 * θ ^ 2) ≤ θ * (1 + 2 * θ)` for positive `θ`. -/
private lemma one_sub_exp_div_le {θ : ℝ} (hθ : 0 < θ) :
    1 - Real.exp (-θ) / (1 + 2 * θ ^ 2) ≤ θ * (1 + 2 * θ) := by
  have he := Real.add_one_le_exp (-θ)
  have hpos : 0 < 1 + 2 * θ ^ 2 := by positivity
  have : (1 - θ - 2 * θ ^ 2) * (1 + 2 * θ ^ 2) ≤ Real.exp (-θ) := by
    nlinarith [pow_pos hθ 3, pow_pos hθ 4]
  have : 1 - θ * (1 + 2 * θ) ≤ Real.exp (-θ) / (1 + 2 * θ ^ 2) := by
    rw [le_div_iff₀ hpos]; linarith
  linarith

/-- The degree floor dominates the codegree term: `4 * r ^ 2 * D ^ κ ≤ θ * Dmin` for
`θ = D ^ (-(2 * ρ))` and `Dmin = D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r`. -/
private lemma four_mul_sq_mul_rpow_le {r : ℕ} {ρ κ D : ℝ} (hD0 : 0 < D)
    (h4 : 4 * r ^ 2 * Real.exp r ≤ D ^ (1 - κ - 2 * r * ρ)) :
    4 * (r : ℝ) ^ 2 * D ^ κ ≤ D ^ (-(2 * ρ)) * (D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r) := by
  have e1 : D ^ (-(2 * ρ)) * (D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r) =
      D ^ (1 - 2 * r * ρ) / Real.exp r := by
    rw [mul_div_assoc', ← Real.rpow_add hD0]; congr 2; ring
  have e2 : D ^ (1 - κ - 2 * r * ρ) * D ^ κ = D ^ (1 - 2 * r * ρ) := by
    rw [← Real.rpow_add hD0]; congr 1; ring
  rw [e1, le_div_iff₀ (Real.exp_pos _)]
  calc 4 * (r : ℝ) ^ 2 * D ^ κ * Real.exp r = (4 * r ^ 2 * Real.exp r) * D ^ κ := by ring
    _ ≤ D ^ (1 - κ - 2 * r * ρ) * D ^ κ := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := e2

/-- After `T` rounds with `θ * T ≤ 2 * ρ * Real.log D + θ`, the degree bound `D * c ^ T` for
`c = Real.exp (-((r - 1) * θ))` is still at least `D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r`. -/
private lemma rpow_div_exp_le_mul_pow {r T : ℕ} (hr : 2 ≤ r) {ρ θ D : ℝ} (hD0 : 0 < D)
    (hθ : 0 < θ) (hrθ : (r : ℝ) * θ ≤ 1 / 4) (hθT : θ * T ≤ 2 * ρ * Real.log D + θ) :
    D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r ≤ D * Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) ^ T := by
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hcT : Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) ^ T = Real.exp (-((r - 1 : ℝ) * θ * T)) := by
    rw [← Real.exp_natCast_mul, hr1]; ring_nf
  have h2 : D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r =
      D * Real.exp (-((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r) := by
    rw [Real.rpow_def_of_pos hD0, ← Real.exp_sub,
      show Real.log D * (1 - 2 * (r - 1) * ρ) - r =
        Real.log D + (-((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r) by ring,
      Real.exp_add, Real.exp_log hD0]
  have h1 : -((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r ≤ -((r - 1 : ℝ) * θ * T) := by
    have := mul_le_mul_of_nonneg_left hθT (by linarith : (0 : ℝ) ≤ r - 1)
    linarith
  rw [hcT, h2]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hD0.le

/-- `(r + 5) * D ^ (-(2 * ρ)) ≤ D ^ (-ρ)` when `r + 5 ≤ D ^ ρ`. -/
private lemma add_five_mul_rpow_le {r ρ D : ℝ} (hD0 : 0 < D) (h7 : r + 5 ≤ D ^ ρ) :
    (r + 5) * D ^ (-(2 * ρ)) ≤ D ^ (-ρ) := by
  have e1 : D ^ (-(2 * ρ)) = D ^ (-ρ) * D ^ (-ρ) := by
    rw [← Real.rpow_add hD0]; congr 1; ring
  have e2 : D ^ (-ρ) * D ^ ρ = 1 := by
    rw [← Real.rpow_add hD0]; simp
  rw [e1]
  calc (r + 5) * (D ^ (-ρ) * D ^ (-ρ)) = D ^ (-ρ) * ((r + 5) * D ^ (-ρ)) := by ring
    _ ≤ D ^ (-ρ) * (D ^ ρ * D ^ (-ρ)) := by gcongr
    _ = D ^ (-ρ) := by rw [mul_comm (D ^ ρ), e2, mul_one]

/-! ## The main statement -/

/-- **Nibble marginals.** -/
theorem nibble_marginal {r : ℕ} (hr : 2 ≤ r) {ρ κ σ s : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hsum : (2 * r + 4) * ρ + κ + σ + s ≤ 1) {D : ℝ}
    (hD : Real.exp (16 * r / (ρ * s ^ 2)) ≤ D) {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (huni : IsUniform H r) (hdeg : ∀ v, degree H v ≤ D)
    (hcod : ∀ u w, u ≠ w → codegree H u w ≤ D ^ κ) (hcard : H.card ≤ Real.exp (D ^ σ)) :
    ∃ μ : Finset (Finset V) → ℝ, (∀ M, 0 ≤ μ M) ∧ ∑ M, μ M = 1 ∧
      (∀ M, μ M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
      ∀ e ∈ H, (1 - D ^ (-ρ)) / D ≤ ∑ M, μ M * (if e ∈ M then 1 else 0) := by
  have F := nibbleFacts_of_exp_le hr hρ hκ hσ hs hsum hD
  have hD1 : 1 ≤ D := F.h1
  have hD0 : 0 < D := by linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  set θ : ℝ := D ^ (-(2 * ρ)) with hθdef
  have hθpos : 0 < θ := Real.rpow_pos_of_pos hD0 _
  have hθinv : θ * D ^ (2 * ρ) = 1 := by
    rw [hθdef, ← Real.rpow_add hD0]; simp
  have hrθ : (r : ℝ) * θ ≤ 1 / 4 := by
    have h : θ * (4 * r) ≤ θ * D ^ (2 * ρ) := by gcongr; exact F.h2
    linarith
  have hθ1 : θ ≤ 1 / 8 := by nlinarith
  set η : ℝ := θ ^ 2 with hηdef
  set K : ℝ := D ^ κ with hKdef
  have hKpos : 0 < K := Real.rpow_pos_of_pos hD0 _
  set c : ℝ := Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) with hcdef
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hθpos.le))
  have hc34 : 3 / 4 ≤ c := by
    have h0 := Real.add_one_le_exp (-(((r - 1 : ℕ) : ℝ) * θ))
    rw [hr1] at h0
    rw [hcdef, hr1]
    linarith
  set x : ℝ := c * (1 + 2 * η) with hxdef
  have hx0 : 0 < x := by positivity
  have hcx : c ≤ x := le_mul_of_one_le_right hc0.le (le_add_of_nonneg_right (by positivity))
  have hx1 : x ≤ 1 := by
    have h1 : 1 + 2 * η ≤ Real.exp (((r - 1 : ℕ) : ℝ) * θ) := by
      have := Real.add_one_le_exp (((r - 1 : ℕ) : ℝ) * θ)
      rw [hr1] at this ⊢
      have : 2 * η ≤ (r - 1) * θ := by
        rw [hηdef]
        calc 2 * θ ^ 2 = θ * (2 * θ) := by ring
          _ ≤ θ * (r - 1) := by gcongr; linarith
          _ = (r - 1) * θ := by ring
      linarith
    calc x = c * (1 + 2 * η) := rfl
      _ ≤ c * Real.exp (((r - 1 : ℕ) : ℝ) * θ) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = 1 := by rw [hcdef, ← Real.exp_add]; simp
  set T : ℕ := ⌈2 * ρ * Real.log D / θ⌉₊ with hTdef
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hθT1 : 2 * ρ * Real.log D ≤ θ * T := by
    have := Nat.le_ceil (2 * ρ * Real.log D / θ)
    rw [← hTdef, div_le_iff₀ hθpos] at this
    linarith
  have hθT2 : θ * T ≤ 2 * ρ * Real.log D + θ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ * Real.log D / θ by positivity)
    rw [← hTdef] at this
    have h2 : θ * T ≤ θ * (2 * ρ * Real.log D / θ + 1) :=
      mul_le_mul_of_nonneg_left this.le hθpos.le
    rw [mul_add, mul_div_cancel₀ _ hθpos.ne', mul_one] at h2
    exact h2
  have hTD : (T : ℝ) ≤ D := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ * Real.log D / θ by positivity)
    rw [← hTdef] at this
    have h8 := F.h8
    have : 2 * ρ * Real.log D / θ = 2 * ρ * Real.log D * D ^ (2 * ρ) := by
      rw [div_eq_iff hθpos.ne']
      linear_combination (2 * ρ * Real.log D) * hθinv.symm
    linarith
  obtain ⟨Ds, hDs_eq⟩ : ∃ Ds : ℕ → ℝ, ∀ t, Ds t = D * x ^ (min t T) := ⟨_, fun t => rfl⟩
  obtain ⟨as, has_eq⟩ : ∃ as : ℕ → ℝ, ∀ t, as t = θ / Ds t := ⟨_, fun t => rfl⟩
  obtain ⟨ls, hls_eq⟩ : ∃ ls : ℕ → ℝ, ∀ t, ls t = η * Ds t * c := ⟨_, fun t => rfl⟩
  set Dmin : ℝ := D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r with hDmin
  have hDmin1 : 1 ≤ Dmin := by
    rw [hDmin, le_div_iff₀ (Real.exp_pos _), one_mul]; exact F.h5
  have hDT : Dmin ≤ D * c ^ T := rpow_div_exp_le_mul_pow hr hD0 hθpos hrθ hθT2
  have hDs : ∀ t, Dmin ≤ Ds t := by
    intro t
    rw [hDs_eq]
    refine hDT.trans (mul_le_mul_of_nonneg_left ?_ hD0.le)
    exact (pow_le_pow_left₀ hc0.le hcx T).trans
      (pow_le_pow_of_le_one hx0.le hx1 (min_le_right _ _))
  have hDs1 : ∀ t, 1 ≤ Ds t := fun t => hDmin1.trans (hDs t)
  have hDspos : ∀ t, 0 < Ds t := fun t => lt_of_lt_of_le one_pos (hDs1 t)
  have hθDmin : 4 * (r : ℝ) ^ 2 * K ≤ θ * Dmin := four_mul_sq_mul_rpow_le hD0 F.h4
  set γ : ℝ := 1 - (2 * r + 4) * ρ - κ with hγ
  have hθ3 : θ ^ 3 * Dmin = D ^ γ * K / Real.exp r := by
    rw [hDmin, hθdef, hKdef, hγ, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, mul_div_assoc',
      ← Real.rpow_add hD0, ← Real.rpow_add hD0]
    congr 2; push_cast; ring
  have hxs : ∀ t, Ds t * x ≤ Ds (t + 1) := by
    intro t
    rw [hDs_eq, hDs_eq, mul_assoc, ← pow_succ]
    apply mul_le_mul_of_nonneg_left _ hD0.le
    apply pow_le_pow_of_le_one hx0.le hx1
    omega
  have hstep : ∀ t, Ds t * Real.exp (-(as t * (((r - 1 : ℕ) : ℝ) * Ds t -
      ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + ls t ≤ Ds (t + 1) := by
    intro t
    rw [has_eq, hls_eq]
    exact (degree_step_le hr hθpos hθ1 hθDmin (hDs t) (hDspos t) hKpos).trans (hxs t)
  set U : Finset V := H.biUnion id with hUdef
  have P : Params H r K U as Ds ls :=
    { hr := by omega
      huni := huni
      hK := hKpos
      hcod := hcod
      hU := fun e he => subset_biUnion_of_mem id he
      ha := fun t => by rw [has_eq]; exact div_nonneg hθpos.le (hDspos t).le
      hD := fun t => (hDspos t).le
      hlam := fun t => by rw [hls_eq]; have := hDspos t; positivity
      hstep := hstep
      hdeg0 := fun v => by rw [hDs_eq]; simpa using hdeg v }
  set q : ℝ := Real.exp (-(r * θ)) with hqdef
  have hq : ∀ t, Real.exp (-(as t * (r * Ds t))) = q := by
    intro t
    rw [hqdef, has_eq]; congr 2; field_simp [(hDspos t).ne']
  set E : ℝ := D ^ γ / (24 * r ^ 2 * Real.exp r) with hEdef
  set bb : ℝ := r * Real.exp (D ^ σ) * Real.exp (-E) with hbbdef
  have hbb0 : 0 ≤ bb := by positivity
  have hUcard : (U.card : ℝ) ≤ r * Real.exp (D ^ σ) := by
    have h1 : U.card ≤ ∑ e ∈ H, (id e).card := card_biUnion_le
    have h2 : ∑ e ∈ H, (id e).card = H.card * r := by
      exact sum_const_nat (fun e he => huni e he)
    have h3 : (U.card : ℝ) ≤ H.card * r := by exact_mod_cast h2 ▸ h1
    linarith [mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hb : ∀ t, beta r K U as Ds ls t ≤ bb := by
    intro t
    unfold beta
    rw [hbbdef, has_eq, hls_eq]
    apply mul_le_mul hUcard _ (Real.exp_pos _).le (by positivity)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact failure_exponent_le hr hθpos hθ1 hKpos (hDs t) (hDspos t) hc34 hc1 (by positivity)
      (by positivity) (by rw [hEdef]; field_simp; ring) hθ3
  have hDbb : D ^ 3 * bb ≤ θ := cube_mul_failure_le hr hD0 F.h6
  have hqc : q = c * Real.exp (-θ) := by
    rw [hqdef, hcdef, ← Real.exp_add, hr1]; congr 1; ring
  set y : ℝ := q / x with hydef
  have hy_eq : y = Real.exp (-θ) / (1 + 2 * η) := by
    rw [hydef, hqc, hxdef]; field_simp
  have hyle : y ≤ Real.exp (-θ) := by
    rw [hy_eq]
    exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))
  have hy0 : 0 ≤ y := by rw [hy_eq]; positivity
  have hy1 : y < 1 := hyle.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have h1y : 1 - y ≤ θ * (1 + 2 * θ) := by
    rw [hy_eq]; exact one_sub_exp_div_le hθpos
  have hyT : y ^ T ≤ θ := by
    calc y ^ T ≤ Real.exp (-θ) ^ T := pow_le_pow_left₀ hy0 hyle T
      _ = Real.exp (-(θ * T)) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(2 * ρ) * Real.log D) := Real.exp_le_exp.mpr (by linarith)
      _ = θ := by rw [hθdef, Real.rpow_def_of_pos hD0, mul_comm]
  have hqr : 1 - r * θ ≤ q := by
    have := Real.add_one_le_exp (-(r * θ)); rw [hqdef]; linarith
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have has1 : ∀ t, as t ≤ θ := fun t => by rw [has_eq]; exact div_le_self hθpos.le (hDs1 t)
  have hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D := by
    intro t ht
    rw [has_eq, hDs_eq, min_eq_left ht.le, hydef, div_pow]
    field_simp
    ring
  have hL := Lseq_ge (r := r) (K := K) (U := U) (a := as) (D := Ds) (lam := ls) (q := q)
    (Real.exp_pos _).le hq1 hbb0 hq hb
  have hfinal := marginal_sum_bound (q := q) hθpos hθ1 hD1 hTD
    hbb0 hDbb hy1 h1y hyT (by linarith) (Real.exp_pos _).le hq1 hqr P.ha has1 hmain hL
  have hrho : ((r : ℝ) + 5) * θ ≤ D ^ (-ρ) := add_five_mul_rpow_le hD0 F.h7
  refine ⟨outM H as Ds T, outM_nonneg P T, outM_sum P T,
    fun M hM => outM_support P hM, fun e he => ?_⟩
  have hm := outM_marginal P T he
  simp_rw [hq] at hm
  rw [div_le_iff₀ hD0]
  have := mul_le_mul_of_nonneg_left hm hD0.le
  convert (by linarith :
    1 - D ^ (-ρ) ≤ D * ∑ M, outM H as Ds T M * (if e ∈ M then 1 else 0)) using 1
  ring

end Pseudorandom.Nibble
