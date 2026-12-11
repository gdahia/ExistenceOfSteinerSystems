/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Finset.Powerset
import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

/-!
# Exact local corrections for fractional clique degrees

In a complete graph on `k + 2` vertices, index its `k`-cliques by the pair
omitted from the vertex set. The kernel below has total incidence one at its
specified pair and zero at every other pair. Its formula uses only pair
intersection sizes, avoiding matrix inversion.

## Main definitions

* `pairSelectorWeight`: a signed correction on the `k`-cliques of a `(k + 2)`-clique.
* `templateDegree`: the number of templates containing a given vertex set.
* `correctedTemplateWeight`: the uniform baseline plus local corrections for the missing template
  degree.

## Main statements

* `pairSelectorWeight_incidence`: the corrections sum to the unit vector at `e`.
* `correctedTemplateWeight_incidence`: exact fractional incidence at every pair with a positive
  number of templates.
* `correctedTemplateWeight_bounds`: nearly uniform template degrees give positive weights bounded
  by twice the baseline.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {V : Type*} [DecidableEq V]

private lemma sum_pair_inter_card (R e : Finset V) :
    (∑ f ∈ R.powersetCard 2, (e ∩ f).card) = (e ∩ R).card * (R.card - 1) := by
  have h := sum_degree_eq (R.powersetCard 2) e
  simp only [filter_mem_eq_inter, degree_pairs] at h
  rw [sum_ite_mem, sum_const, nsmul_eq_mul] at h
  exact h.symm

/-- A signed correction supported on the `k`-cliques of a `(k + 2)`-clique,
with `f` denoting the omitted pair. -/
noncomputable def pairSelectorWeight (k : ℕ) (e f : Finset V) : ℝ :=
  (if e = f then 1 else 0) - (e ∩ f).card / ((k : ℝ) - 1) +
    2 / ((k : ℝ) * ((k : ℝ) - 1))

private lemma choose_two_normalized {k : ℕ} (hk : 2 ≤ k) :
    (k.choose 2 : ℝ) * (2 / ((k : ℝ) * ((k : ℝ) - 1))) = 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := congrArg (fun a : ℕ => (a : ℝ)) (two_mul_choose_two k)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one] at h
  field_simp
  nlinarith

private lemma pairSelectorWeight_sum {k : ℕ} (hk : 2 ≤ k) {R : Finset V} (e : Finset V)
    (hR : R.card = k) :
    (∑ f ∈ R.powersetCard 2, pairSelectorWeight k e f) =
      (if e ∈ R.powersetCard 2 then 1 else 0) - (e ∩ R).card + 1 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsum : (∑ f ∈ R.powersetCard 2, ((e ∩ f).card : ℝ)) =
      (e ∩ R).card * ((k : ℝ) - 1) := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) (sum_pair_inter_card R e)
    simpa only [Nat.cast_sum, Nat.cast_mul, hR,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using h
  simp only [pairSelectorWeight, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq, sum_const, nsmul_eq_mul, card_powersetCard, hR]
  rw [← sum_div, hsum, mul_div_cancel_right₀ _ hk1, choose_two_normalized hk]

private lemma pair_sdiff_card_eq_one {e g : Finset V} (he : e.card = 2) (hg : g.card = 2)
    (hne : e ≠ g) (hdis : ¬Disjoint e g) : (e \ g).card = 1 := by
  have hle : (e \ g).card ≤ 2 := (card_le_card sdiff_subset).trans_eq he
  have hzero : (e \ g).card ≠ 0 := by
    intro h
    have hsub : e ⊆ g := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  have htwo : (e \ g).card ≠ 2 := by
    intro h
    have hi := card_sdiff_add_card_inter e g
    have hempty : e ∩ g = ∅ := card_eq_zero.mp (by omega)
    exact hdis (disjoint_iff_inter_eq_empty.mpr hempty)
  omega

/-- Summing the correction over all omitted pairs disjoint from `g` gives
exactly the unit vector at `e`. This is the incidence right-inverse identity. -/
theorem pairSelectorWeight_incidence {k : ℕ} (hk : 2 ≤ k)
    {T e g : Finset V} (hT : T.card = k + 2)
    (he : e ∈ T.powersetCard 2) (hg : g ∈ T.powersetCard 2) :
    (∑ f ∈ (T \ g).powersetCard 2, pairSelectorWeight k e f) =
      if e = g then 1 else 0 := by
  have heT := (mem_powersetCard.mp he).1
  have hgT := (mem_powersetCard.mp hg).1
  have hecard := (mem_powersetCard.mp he).2
  have hgcard := (mem_powersetCard.mp hg).2
  have hR : (T \ g).card = k := by rw [card_sdiff_of_subset hgT, hT, hgcard]; omega
  have hinter : e ∩ (T \ g) = e \ g := by
    ext v
    simp only [mem_inter, mem_sdiff]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, heT h.1, h.2⟩
  have hmem : e ∈ (T \ g).powersetCard 2 ↔ Disjoint e g := by
    rw [mem_powersetCard]
    constructor
    · intro h
      exact disjoint_left.mpr (fun v hv hv' => (mem_sdiff.mp (h.1 hv)).2 hv')
    · intro h
      exact ⟨fun v hv => mem_sdiff.mpr ⟨heT hv, fun hv' => disjoint_left.mp h hv hv'⟩,
        hecard⟩
  rw [pairSelectorWeight_sum hk _ hR, hinter]
  by_cases heg : e = g
  · subst g
    have hne : e.Nonempty := card_pos.mp (by omega)
    simp [hmem, hne.ne_empty]
  · by_cases hdis : Disjoint e g
    · rw [ite_eq_left (hmem.mpr hdis), sdiff_eq_left.mpr hdis, hecard, ite_eq_right heg]
      norm_num
    · rw [ite_eq_right (fun h => hdis (hmem.mp h)),
        pair_sdiff_card_eq_one hecard hgcard heg hdis, ite_eq_right heg]
      norm_num

/-- Every selector coefficient has an absolute bound independent of `k`. -/
private lemma abs_pairSelectorWeight_le {k : ℕ} (hk : 2 ≤ k) {e f : Finset V}
    (he : e.card = 2) : |pairSelectorWeight k e f| ≤ 4 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 1 ≤ (k : ℝ) - 1 := by linarith
  have hi0 : (0 : ℝ) ≤ (e ∩ f).card := Nat.cast_nonneg _
  have hi2 : ((e ∩ f).card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card inter_subset_left).trans_eq he
  have hfrac0 : (0 : ℝ) ≤ (e ∩ f).card / ((k : ℝ) - 1) := by positivity
  have hfrac2 : ((e ∩ f).card : ℝ) / ((k : ℝ) - 1) ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (k : ℝ) - 1)).mpr
    linarith
  have hprod : (2 : ℝ) ≤ k * ((k : ℝ) - 1) := by nlinarith
  have hc0 : (0 : ℝ) ≤ 2 / ((k : ℝ) * ((k : ℝ) - 1)) := by positivity
  have hc1 : 2 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
    apply (div_le_one (by nlinarith : (0 : ℝ) < k * ((k : ℝ) - 1))).mpr
    exact hprod
  unfold pairSelectorWeight
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Apply all local selectors simultaneously. -/
private lemma sum_local_pair_corrections {k : ℕ} (hk : 2 ≤ k) {T g : Finset V}
    (hT : T.card = k + 2) (hg : g ∈ T.powersetCard 2)
    (b : ℝ) (c : Finset V → ℝ) :
    (∑ f ∈ (T \ g).powersetCard 2,
      (b + ∑ e ∈ T.powersetCard 2, c e * pairSelectorWeight k e f)) =
        (k.choose 2 : ℝ) * b + c g := by
  have hR : (T \ g).card = k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hg).1,
      hT, (mem_powersetCard.mp hg).2]
    omega
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_powersetCard, hR, sum_comm]
  congr 1
  calc
    _ = ∑ e ∈ T.powersetCard 2, c e * (if e = g then 1 else 0) := by
      apply sum_congr rfl
      intro e he
      rw [← mul_sum, pairSelectorWeight_incidence hk hT he hg]
    _ = c g := by simp [mul_ite, hg]

/-- Number of templates containing a given vertex set. -/
@[expose] def templateDegree (𝒯 : Finset (Finset V)) (e : Finset V) : ℕ :=
  (𝒯.filter (e ⊆ ·)).card

/-- Uniform baseline plus exact local corrections for the missing template degree. -/
noncomputable def correctedTemplateWeight (𝒯 : Finset (Finset V)) (k : ℕ)
    (D : ℝ) (T f : Finset V) : ℝ :=
  1 / (D * (k.choose 2 : ℝ)) +
    ∑ e ∈ T.powersetCard 2,
      ((1 - templateDegree 𝒯 e / D) / templateDegree 𝒯 e) *
        pairSelectorWeight k e f

/-- Exact fractional incidence at every pair with a positive number of templates.
No divisibility assumption enters this regularization step. -/
theorem correctedTemplateWeight_incidence {k : ℕ} (hk : 2 ≤ k)
    {𝒯 : Finset (Finset V)} (h𝒯 : ∀ T ∈ 𝒯, T.card = k + 2)
    {D : ℝ} (hD : 0 < D) {g : Finset V} (hg : g.card = 2)
    (hdegree : 0 < templateDegree 𝒯 g) :
    (∑ T ∈ 𝒯.filter (g ⊆ ·), ∑ f ∈ (T \ g).powersetCard 2,
      correctedTemplateWeight 𝒯 k D T f) = 1 := by
  have hC : (k.choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk))
  have hN : (templateDegree 𝒯 g : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdegree)
  calc
    _ = ∑ _T ∈ 𝒯.filter (g ⊆ ·),
        ((k.choose 2 : ℝ) * (1 / (D * (k.choose 2 : ℝ))) +
          (1 - templateDegree 𝒯 g / D) / templateDegree 𝒯 g) := by
      apply sum_congr rfl
      intro T hT
      exact sum_local_pair_corrections hk (h𝒯 T (mem_filter.mp hT).1)
        (mem_powersetCard.mpr ⟨(mem_filter.mp hT).2, hg⟩) _ _
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul]
      change (templateDegree 𝒯 g : ℝ) * _ = 1
      field_simp
      ring

private lemma abs_correctedTemplateWeight_sub_le {k : ℕ} (hk : 2 ≤ k)
    {𝒯 : Finset (Finset V)} {D : ℝ} {T f : Finset V} (hT : T.card = k + 2)
    {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ e ∈ T.powersetCard 2,
      |(1 - templateDegree 𝒯 e / D) / templateDegree 𝒯 e| ≤ a) :
    |correctedTemplateWeight 𝒯 k D T f - 1 / (D * (k.choose 2 : ℝ))| ≤
      4 * a * ((k + 2).choose 2 : ℝ) := by
  unfold correctedTemplateWeight
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ e ∈ T.powersetCard 2,
        |((1 - templateDegree 𝒯 e / D) / templateDegree 𝒯 e) *
          pairSelectorWeight k e f| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ T.powersetCard 2, a * 4 := by
      apply sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul (hc e he) (abs_pairSelectorWeight_le hk (mem_powersetCard.mp he).2)
        (abs_nonneg _) ha
    _ = _ := by simp [hT]; ring

private lemma normalized_template_deficit_bound {D N ξ : ℝ} (hD : 0 < D)
    (hξ0 : 0 ≤ ξ) (hξhalf : ξ ≤ 1 / 2)
    (hNlo : (1 - ξ) * D ≤ N) (hNhi : N ≤ D) :
    |(1 - N / D) / N| ≤ 2 * ξ / D := by
  have hNhalf : D / 2 ≤ N := by nlinarith
  have hN : 0 < N := by linarith
  have hnum0 : 0 ≤ 1 - N / D := by
    rw [sub_nonneg, div_le_one hD]
    exact hNhi
  have hnum : 1 - N / D ≤ ξ := by
    have h := (le_div_iff₀ hD).mpr hNlo
    linarith
  rw [abs_of_nonneg (div_nonneg hnum0 hN.le)]
  apply (div_le_iff₀ hN).mpr
  apply hnum.trans
  calc
    ξ ≤ (2 * ξ * N) / D := (le_div_iff₀ hD).mpr (by nlinarith)
    _ = (2 * ξ / D) * N := by ring

/-- Template degrees within a sufficiently small fixed relative error give
positive weights bounded by twice their uniform baseline. -/
theorem correctedTemplateWeight_bounds {k : ℕ} (hk : 2 ≤ k)
    {𝒯 : Finset (Finset V)} {D ξ : ℝ} (hD : 0 < D)
    (hξ0 : 0 ≤ ξ) (hξhalf : ξ ≤ 1 / 2)
    (hsmall : 16 * ξ * ((k + 2).choose 2 : ℝ) * (k.choose 2 : ℝ) ≤ 1)
    {T f : Finset V} (hT : T.card = k + 2)
    (hdegree : ∀ e ∈ T.powersetCard 2,
      (1 - ξ) * D ≤ (templateDegree 𝒯 e : ℝ) ∧ (templateDegree 𝒯 e : ℝ) ≤ D) :
    0 ≤ correctedTemplateWeight 𝒯 k D T f ∧
      correctedTemplateWeight 𝒯 k D T f ≤ 2 / (D * (k.choose 2 : ℝ)) := by
  have hC : (0 : ℝ) < k.choose 2 := by exact_mod_cast Nat.choose_pos hk
  have hbound := abs_correctedTemplateWeight_sub_le hk (f := f) hT
    (show 0 ≤ 2 * ξ / D by positivity)
    (fun e he => normalized_template_deficit_bound hD hξ0 hξhalf
      (hdegree e he).1 (hdegree e he).2)
  have hbase : 0 < 1 / (D * (k.choose 2 : ℝ)) := by positivity
  have hsmall' : 4 * (2 * ξ / D) * ((k + 2).choose 2 : ℝ) ≤
      (1 / (D * (k.choose 2 : ℝ))) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (le_div_iff₀ (mul_pos hD hC)).mpr
    calc
      _ = 16 * ξ * ((k + 2).choose 2 : ℝ) * (k.choose 2 : ℝ) := by
        field_simp
        ; ring
      _ ≤ _ := hsmall
  have hdist := (abs_le.mp hbound)
  constructor
  · linarith
  · rw [show 2 / (D * (k.choose 2 : ℝ)) = 2 * (1 / (D * (k.choose 2 : ℝ))) by ring]
    linarith

end ExistenceOfSteinerSystems
