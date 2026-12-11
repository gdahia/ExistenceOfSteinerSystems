/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.ApproximatePacking.CliquePacking
import ExistenceOfSteinerSystems.Real.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma

/-!
# Asymptotic clique counts

Polynomial growth of shifted binomial coefficients discharges the numerical
hypotheses in the complete-graph packing theorem.

## Main statements

* `eventually_exists_cliquePacking_with_power_leave`: the numerical hypotheses of the packing
  theorem hold eventually whenever `δ (k - 2) < 1`.
* `eventually_exists_cliquePacking`: large complete graphs have clique packings whose uncovered
  graph has degree at most any fixed fraction of `n - 1` at every vertex.
-/

public section

namespace ExistenceOfSteinerSystems

open Filter Asymptotics
open scoped Topology

private lemma isEquivalent_nat_sub_cast (a : ℕ) :
    (fun n : ℕ => ((n - a : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (by omega : n ≠ 0)
  rw [isEquivalent_iff_tendsto_one hz, ← tendsto_add_atTop_iff_nat a]
  simpa using tendsto_natCast_div_add_atTop (a : ℝ)

private lemma isTheta_shifted_choose (a b : ℕ) :
    (fun n : ℕ => ((n - a).choose b : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ b) := by
  exact ((isTheta_choose b).comp_tendsto (tendsto_sub_atTop_nat a)).trans
    ((isEquivalent_nat_sub_cast a).pow b).isTheta

private lemma isTheta_shifted_choose_rpow (a b : ℕ) (c : ℝ) :
    (fun n : ℕ => ((n - a).choose b : ℝ) ^ c) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((b : ℝ) * c)) := by
  have h := (isTheta_shifted_choose a b).rpow (r := c)
    (Eventually.of_forall fun n => Nat.cast_nonneg _)
    (Eventually.of_forall fun n => pow_nonneg (Nat.cast_nonneg n) b)
  simpa only [Real.rpow_natCast_mul (Nat.cast_nonneg _)] using h

private lemma isLittleO_nat_rpow {p q : ℝ} (hpq : p < q) :
    (fun n : ℕ => (n : ℝ) ^ p) =o[atTop] (fun n : ℕ => (n : ℝ) ^ q) := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ))
    atTop atTop).eventually ((eventually_ge_atTop _).mono fun _ =>
      Pseudorandom.rpow_le_mul_rpow hpq hc)] with n hn
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn

private lemma isLittleO_shifted_choose_rpow (a : ℕ) {b : ℕ} (d : ℕ) {e : ℕ} {p q : ℝ}
    (hpq : (b : ℝ) * p < (e : ℝ) * q) :
    (fun n : ℕ => ((n - a).choose b : ℝ) ^ p) =o[atTop]
      (fun n : ℕ => ((n - d).choose e : ℝ) ^ q) :=
  ((isTheta_shifted_choose_rpow a b p).trans_isLittleO
    (isLittleO_nat_rpow hpq)).trans_isTheta (isTheta_shifted_choose_rpow d e q).symm

private lemma tendsto_shifted_choose_atTop (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => ((n - a).choose b : ℝ)) atTop atTop := by
  have h := (isTheta_shifted_choose a b).tendsto_norm_atTop_iff
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ b) atTop atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt hb)).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => ‖(n : ℝ) ^ b‖) atTop atTop := by
    simpa using ht
  simpa [Function.comp_def] using h.mpr ht'

/-- An exponential of any positive power of a growing clique count dominates polynomials. -/
private lemma eventually_pow_le_exp_choose_rpow (a : ℕ) {b : ℕ} (p : ℕ) (hb : 0 < b) {c : ℝ}
    (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ p ≤ Real.exp (((n - a).choose b : ℝ) ^ c) := by
  have hbc : 0 < (b : ℝ) * c := mul_pos (by exact_mod_cast hb) hc
  have hlog := ((isLittleO_log_rpow_atTop hbc).comp_tendsto
    tendsto_natCast_atTop_atTop).trans_isTheta (isTheta_shifted_choose_rpow a b c).symm
  have h := (hlog.const_mul_left (p : ℝ)).eventuallyLE
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  simp only [Function.comp_def, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) hlogpos),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
  calc
    (n : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log n) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hnpos, Real.rpow_natCast]
    _ ≤ _ := Real.exp_le_exp.mpr hn

/-- The numerical hypotheses of the matching application hold eventually whenever
`δ (k - 2) < 1`. -/
theorem eventually_exists_cliquePacking_with_power_leave
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ} (hk : 3 ≤ k)
    (hδk : ((k - 2 : ℕ) : ℝ) * δ < 1) :
    ∀ᶠ n : ℕ in atTop,
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ Finset.univ.powersetCard 2 ∧ IsPairDecomposition k P B ∧
        ∀ v, (Pseudorandom.degree (Finset.univ.powersetCard 2 \ P) v : ℝ) ≤
          (((n - 2).choose (k - 2) : ℝ) ^ (-(δ / (50 * (k.choose 2 : ℝ) ^ 2)))) *
            ((n - 1 : ℕ) : ℝ) := by
  let r := k.choose 2
  let ε : ℝ := δ / (50 * (r : ℝ) ^ 2)
  have hr : 0 < r := by
    have h := Nat.choose_le_choose 2 hk
    norm_num at h
    omega
  have hε : 0 < ε := div_pos hδ0 (mul_pos (by norm_num)
    (sq_pos_of_pos (by exact_mod_cast hr)))
  have hb : 0 < k - 2 := by omega
  obtain ⟨Δ₀, hΔ₀⟩ := exists_cliquePacking_with_local_leave_bound hδ0 hδ1 hk
  have hlim := tendsto_shifted_choose_atTop 2 hb
  have hcodeExponent : ((k - 3 : ℕ) : ℝ) * 1 <
      ((k - 2 : ℕ) : ℝ) * (1 - δ) := by
    have heq : ((k - 2 : ℕ) : ℝ) = ((k - 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : k - 2 = k - 3 + 1)
    nlinarith
  have hcode := (isLittleO_shifted_choose_rpow 3 2 hcodeExponent).eventuallyLE
  have hmass := ((isLittleO_shifted_choose_rpow 2 1 (b := k - 2) (e := 1) (p := δ) (q := 1)
    (by simpa using hδk)).const_mul_left (r : ℝ)).eventuallyLE
  have hexp := eventually_pow_le_exp_choose_rpow 2 k hb (sq_pos_of_pos hε)
  have hexp1 := eventually_pow_le_exp_choose_rpow 2 1 hb (sq_pos_of_pos hε)
  filter_upwards [hlim.eventually_ge_atTop Δ₀, hlim.eventually_gt_atTop 0,
    hcode, hmass, hexp, hexp1] with n hn hnpos hcode hmass hexp hexp1
  have hcode' : ((n - 3).choose (k - 3) : ℝ) ≤
      ((n - 2).choose (k - 2) : ℝ) ^ (1 - δ) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hcode
  have hmass' : (r : ℝ) * ((n - 2).choose (k - 2) : ℝ) ^ δ ≤
      ((n - 1 : ℕ) : ℝ) := by
    simpa only [Nat.choose_one_right, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg r)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hmass
  apply hΔ₀ n hn hcode'
  · apply le_trans _ hexp
    exact_mod_cast Nat.choose_le_pow n k
  · simpa only [pow_one] using hexp1
  · calc
      (r : ℝ) * ((n - 2).choose (k - 2) : ℝ) ^ (1 + δ) =
          ((r : ℝ) * ((n - 2).choose (k - 2) : ℝ) ^ δ) *
            ((n - 2).choose (k - 2) : ℝ) := by
        rw [Real.rpow_add hnpos, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass' hnpos.le

/-- For every positive tolerance, sufficiently large complete graphs have clique
packings whose uncovered graph has degree at most that tolerance times `n - 1`
at every vertex. -/
theorem eventually_exists_cliquePacking {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ Finset.univ.powersetCard 2 ∧ IsPairDecomposition k P B ∧
        ∀ v, (Pseudorandom.degree (Finset.univ.powersetCard 2 \ P) v : ℝ) ≤
          η * ((n - 1 : ℕ) : ℝ) := by
  let δ : ℝ := 1 / (2 * k)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hδk : ((k - 2 : ℕ) : ℝ) * δ < 1 := by
    dsimp [δ]
    rw [mul_one_div, div_lt_one (by positivity)]
    have : ((k - 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 2
    linarith
  have hr : 0 < k.choose 2 := Nat.choose_pos (by omega)
  have hε : 0 < δ / (50 * (k.choose 2 : ℝ) ^ 2) :=
    div_pos hδ0 (mul_pos (by norm_num) (sq_pos_of_pos (by exact_mod_cast hr)))
  have hlim := (tendsto_rpow_neg_atTop hε).comp
    (tendsto_shifted_choose_atTop 2 (b := k - 2) (by omega))
  filter_upwards [eventually_exists_cliquePacking_with_power_leave hδ0 hδ1 hk hδk,
    hlim.eventually (gt_mem_nhds hη)] with n hn herr
  obtain ⟨P, B, hP, hB, hleave⟩ := hn
  refine ⟨P, B, hP, hB, ?_⟩
  intro v
  exact (hleave v).trans (mul_le_mul_of_nonneg_right herr.le (Nat.cast_nonneg _))

end ExistenceOfSteinerSystems
