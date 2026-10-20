/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module
public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerLowerPhase
public import ExistenceOfDesigns.UniformRefinerPhaseNumeric
public import ExistenceOfDesigns.UniformRefinerLogSmall
public import ExistenceOfDesigns.UniformRefinerFlatBudgets
public import ExistenceOfDesigns.UniformRefinerPacket

/-! # Dense and sparse flatness steps from lower-uniformity omni-absorbers -/
@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

lemma lower_flat_sparse_cost {n D E e T ρ η ε : ℝ}
    (hn : 0 ≤ n) (hT : 0 ≤ T) (hD : D ≤ ρ * n + 1) (hE : E ≤ η * n + 1)
    (he : e ≤ ε / 4 * n) (hρ : ρ * (8 * T) ≤ ε) (hη : η * (8 * T) ≤ ε)
    (hlarge : 8 * T ≤ n * ε) : T * (D + E) + e ≤ ε * n := by
  have htD := mul_le_mul_of_nonneg_left hD hT
  have htE := mul_le_mul_of_nonneg_left hE hT
  have hntρ := mul_le_mul_of_nonneg_right hρ hn
  have hntη := mul_le_mul_of_nonneg_right hη hn
  nlinarith

lemma lower_flat_refinement_of_omni (r k i μ b : ℕ)
    (hi : 0 < i) (hir : i < r) (hrk : r < k)
    (hμ : multiplicityPacketSize r k ≤ μ) (hb : 0 < b)
    (homni : HasDenseSparseOmni (r - i) (k - i) μ) :
    HasDenseSparseFlatRefinement r k i μ b := by
  obtain ⟨B, L, hB, A, hA, n₀, hdense, hsparse⟩ := homni
  let q := multiplicityPacketSize r k
  have hq : 0 < q := multiplicityPacketSize_pos r k hrk.le
  have hqmod := modulus_dvd_multiplicityPacketSize r k
  have hμpos : 0 < μ := hq.trans_le hμ
  let K := (q + 1) * k.choose r
  obtain ⟨T, hT, C₀, hnum⟩ := exists_capped_phase_numeric_bounds r k b B L μ K q A hA.le
  let C := max (max C₀ (lowerFlatParticipation r k B q)) 1
  have hC : 0 < C := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hpart : lowerFlatParticipation r k B q ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hnum' (n z D : ℕ) (DA : ℝ) (hn : 1 ≤ n) (hz : z ≤ n)
      (hD : (D : ℝ) ≤ (μ + 1 : ℕ) * n) (hDA : 0 ≤ DA) (hDAup : DA ≤ A * n) :
      lowerFlatMultiplicity r k b B q μ (refinerLogBudget B L z) D n DA ≤ refinerLogBudget C (L
          + 1) n ∧
      lowerFlatCost r k b B q μ (refinerLogBudget B L z) D n DA ≤ T * (D + ⌈DA⌉₊ : ℕ) +
          refinerLogBudget C (L + 1) n := by
    have hh := hnum n z D DA hn hz hD hDA hDAup
    have hm := refinerLogBudget_mono_constant hC₀ (L + 1) n
    constructor
    · exact hh.1.trans hm
    · apply hh.2.trans
      have hmR : (refinerLogBudget C₀ (L + 1) n : ℝ) ≤ refinerLogBudget C (L + 1) n :=
          Nat.cast_le.mpr hm
      linarith
  have hsize {α : Type} [DecidableEq α] (V Y Z : Finset α) (nbase : ℕ)
      (hsize : max 1 (max (b * nbase) (b * (2 * r))) ≤ V.card)
      (hfrac : V.card ≤ b * (Z \ Y).card) :
      1 ≤ V.card ∧ nbase ≤ Z.card ∧ 2 * r ≤ (Z \ Y).card := by
    have hn := (le_max_left _ _).trans hsize
    have ha := (le_max_left _ _).trans ((le_max_right _ _).trans hsize)
    have hc := (le_max_right _ _).trans ((le_max_right _ _).trans hsize)
    have hWZ := card_le_card (sdiff_subset : Z \ Y ⊆ Z)
    exact ⟨hn, (Nat.le_of_mul_le_mul_left (ha.trans hfrac) hb).trans hWZ,
      Nat.le_of_mul_le_mul_left (hc.trans hfrac) hb⟩
  obtain ⟨nlog, hnlog⟩ := eventually_atTop.mp (eventually_refinerLogBudget_le C (L + 1) 1
      zero_lt_one)
  let ndense := max nlog (max 1 (max (b * n₀) (b * (2 * r))))
  let A' : ℝ := T * ((μ : ℝ) + A + 1) + 1
  have hA' : 0 < A' := by dsimp [A']; positivity
  refine ⟨C, L + 1, hC, A', hA', ndense, ?_, ?_⟩
  · intro α ι _ _ _ _ p X V Y Z hn hYZ hZV hfrac hpool hs hflat hmult hdegree
    obtain ⟨hn1, hnZ, hW⟩ := hsize V Y Z n₀ ((le_max_right _ _).trans hn) hfrac
    have hVpos : 0 < V.card := by omega
    let D := μ * V.card
    have hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D := by
      intro s hs
      change labeledSubsetDegree p X s ≤ μ * V.card
      have hh := hdegree s hs
      dsimp only at hh
      exact_mod_cast hh
    obtain ⟨m, p', R, Y', H, hcert⟩ := exists_lower_flat_phase_of_omni_step hdense V Y Z p X
      hi hir hrk.le hq hμ hqmod hYZ hZV hflat (fun e he => (hs e he).2)
      (fun e he => (hs e he).1) hmult hD hb hVpos hfrac hW hnZ hpool (Or.inr le_rfl)
    have hzn := card_le_card hZV
    have hnumeric := hnum' V.card Z.card D (A * Z.card) hn1 hzn (by dsimp [D]; push_cast; nlinarith)
      (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzn) hA.le)
    refine ⟨m, p', R, Y', H, hcert.mono_constants hpart hnumeric.1 (hnumeric.2.trans ?_)⟩
    have hceil : (⌈A * (Z.card : ℝ)⌉₊ : ℝ) ≤ A * V.card + 1 := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ A * (Z.card : ℝ) by positivity)
      have hz := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzn) hA.le
      linarith
    have hlog := hnlog V.card ((le_max_left _ _).trans hn)
    have hnR : (1 : ℝ) ≤ V.card := by exact_mod_cast hn1
    dsimp [D, A']
    push_cast
    have ht := mul_le_mul_of_nonneg_left hceil hT.le
    nlinarith
  · intro ε hε
    let η : ℝ := min A (ε/(8 * T))
    have hη : 0 < η := lt_min hA (div_pos hε (by positivity))
    obtain ⟨ρ₀, hρ₀, n₁, hsmall⟩ := hsparse η hη
    let ρ : ℝ := min (μ : ℝ) (min (ε/(8 * T)) (ρ₀/(2 * b)))
    have hρ : 0 < ρ := lt_min (Nat.cast_pos.mpr hμpos)
      (lt_min (div_pos hε (by positivity)) (div_pos hρ₀ (by exact_mod_cast (by omega : 0<2 * b))))
    have hρμ : ρ ≤ μ := min_le_left _ _
    have hρε : ρ ≤ ε/(8 * T) := (min_le_right _ _).trans (min_le_left _ _)
    have hρ₀' : ρ ≤ ρ₀/(2 * b) := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨nerr, hnerr⟩ := eventually_atTop.mp (eventually_refinerLogBudget_le C (L + 1) (ε / 4)
        (by positivity))
    obtain ⟨nceil, hnceil⟩ := exists_nat_gt (max (1/ρ) (8 * T/ε))
    let nsmall := max (max nerr nceil) (max 1 (max (b * n₁) (b * (2 * r))))
    refine ⟨ρ, hρ, nsmall, ?_⟩
    intro α ι _ _ _ _ p X V Y Z hn hYZ hZV hfrac hpool hs hflat hmult hdegree
    obtain ⟨hn1, hnZ, hW⟩ := hsize V Y Z n₁ ((le_max_right _ _).trans hn) hfrac
    have hVpos : 0 < V.card := by omega
    have hnceil' : nceil ≤ V.card := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hnceilR := hnceil.trans_le (Nat.cast_le.mpr hnceil')
    have hρn : 1 ≤ ρ * (V.card : ℝ) := by
      have hh := (le_max_left _ _).trans_lt hnceilR
      have ht := (div_lt_iff₀ hρ).mp hh
      nlinarith
    let D := ⌈ρ * (V.card : ℝ)⌉₊
    have hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D := by
      intro s hs
      exact_mod_cast (hdegree s hs).trans (Nat.le_ceil _)
    have hDceil : (D : ℝ) ≤ ρ * V.card + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hDtwo : (D : ℝ) ≤ 2 * ρ * V.card := by nlinarith
    have hbudget : (D : ℝ) ≤ ρ₀ * Z.card := by
      have hfrac' : (V.card : ℝ) ≤ b * Z.card := by
        exact_mod_cast hfrac.trans (Nat.mul_le_mul_left b (card_le_card sdiff_subset))
      have hbr : (0 : ℝ) < 2 * b := by exact_mod_cast (by omega : 0<2 * b)
      have hmul := (le_div_iff₀ hbr).mp hρ₀'
      have hh := mul_le_mul_of_nonneg_left hfrac' (show 0 ≤ 2 * ρ by positivity)
      have hh' := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg Z.card)
      nlinarith
    obtain ⟨m, p', R, Y', H, hcert⟩ := exists_lower_flat_phase_of_omni_step hsmall V Y Z p X
      hi hir hrk.le hq hμ hqmod hYZ hZV hflat (fun e he => (hs e he).2)
      (fun e he => (hs e he).1) hmult hD hb hVpos hfrac hW hnZ hpool (Or.inl hbudget)
    have hzn := card_le_card hZV
    have hηA : η ≤ A := min_le_left _ _
    have hηε : η ≤ ε/(8 * T) := min_le_right _ _
    have hnR : (1 : ℝ) ≤ V.card := by exact_mod_cast hn1
    have hDcap : (D : ℝ) ≤ (μ + 1 : ℕ) * V.card := by
      have hh := mul_le_mul_of_nonneg_right hρμ (Nat.cast_nonneg V.card)
      push_cast
      nlinarith
    have hDAup : η * Z.card ≤ A * V.card :=
      (mul_le_mul_of_nonneg_right hηA (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzn) hA.le)
    have hnumeric := hnum' V.card Z.card D (η * Z.card) hn1 hzn hDcap (by positivity) hDAup
    refine ⟨m, p', R, Y', H, hcert.mono_constants hpart hnumeric.1 (hnumeric.2.trans ?_)⟩
    have hceil : (⌈η * (Z.card : ℝ)⌉₊ : ℝ) ≤ η * V.card + 1 := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ η * (Z.card : ℝ) by positivity)
      have hz := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzn) hη.le
      linarith
    have hlog := hnerr V.card ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hερ := (le_div_iff₀ (show 0 < 8 * T by positivity)).mp hρε
    have hεη := (le_div_iff₀ (show 0 < 8 * T by positivity)).mp hηε
    have hlarge := (le_max_right _ _).trans_lt hnceilR
    have hlarge' := (div_lt_iff₀ hε).mp hlarge
    push_cast
    exact lower_flat_sparse_cost (Nat.cast_nonneg V.card) hT.le hDceil hceil hlog
      hερ hεη hlarge'.le


end ExistenceOfDesigns.Uniform
