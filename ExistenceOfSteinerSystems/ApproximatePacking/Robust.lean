/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.ApproximatePacking.FractionalTemplates
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.ApproximatePacking.RegularityBoost.Asymptotics
import ExistenceOfSteinerSystems.ApproximatePacking.RegularityBoost.Basic
import ExistenceOfSteinerSystems.ApproximatePacking.RegularityBoost.Weighted
import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import Mathlib.Tactic.Lemma

/-!
# Robust clique packings

Positive fractional template weights are rounded to repeated cliques, and the
weighted matching theorem controls all vertex stars simultaneously.

## Main definitions

* `HasRobustCliquePackings`: a fixed deletion tolerance suffices for every packing accuracy.

## Main statements

* `exists_cliquePacking_of_fractional_boost`: bounded fractional template weights give a clique
  packing with small leftover degrees.
* `has_robust_clique_packings`: robust clique packings exist for every `k ≥ 3`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom Filter

private lemma sum_ite_le_card_mul {I : Type} [Fintype I] (w : I → ℝ) {W : ℝ}
    (hw : ∀ i, w i ≤ W) (p : I → Prop) [DecidablePred p] :
    (∑ i, if p i then w i else 0) ≤ ((univ.filter p).card : ℝ) * W := by
  rw [← sum_filter]
  calc
    _ ≤ ∑ _i ∈ univ.filter p, W := sum_le_sum (fun i _ => hw i)
    _ = _ := by simp

private lemma dense_pair_star_bounds {n : ℕ} (hn : 4 ≤ n)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard 2)
    (hdeg : ∀ v, (degree F v : ℝ) ≤ (n : ℝ) / 4) (v : Fin n) :
    (n : ℝ) / 2 ≤ (degree (univ.powersetCard 2 \ F) v : ℝ) ∧
      (degree (univ.powersetCard 2 \ F) v : ℝ) ≤ n := by
  have hmono := degree_mono hF v
  simp only [degree_pairs, mem_univ, ↓reduceIte, card_univ, Fintype.card_fin] at hmono
  rw [degree_sdiff hF, degree_pairs]
  simp only [mem_univ, ↓reduceIte, card_univ, Fintype.card_fin]
  rw [Nat.cast_sub hmono, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · linarith [hdeg v]
  · have := Nat.cast_nonneg (α := ℝ) (degree F v)
    linarith

/-- Finite numerical matching reduction for bounded fractional template weights. -/
theorem exists_cliquePacking_of_fractional_boost
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) (hk : 3 ≤ k) :
    ∃ Δ₀ : ℝ, ∀ n : ℕ, 4 ≤ n →
    ∀ Δ : ℝ, Δ₀ ≤ Δ → 1 ≤ Δ →
      let r : ℝ := k.choose 2
      let s : ℝ := (k + 2).choose 2
      let D : ℝ := (n - 2).choose k
      0 < D →
      r * D / Δ ≤ 1 / 2 →
      Δ * (2 / (D * r)) * s * ((n - 3).choose (k - 1) : ℝ) ≤ Δ ^ (1 - δ) →
      Δ * (2 / (D * r)) * s * (n.choose (k + 2) : ℝ) ≤
        Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      (n : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      (r + 1) * Δ ^ δ ≤ (n : ℝ) / 4 →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard 2 →
      (∀ v, (degree F v : ℝ) ≤ (n : ℝ) / 4) →
    ∀ w : TemplateIndices (cliqueTemplates univ k F) → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 2 / (D * r)) →
      (∀ e, (∑ i, if e ∈ templateLabel (cliqueTemplates univ k F) i then w i else 0) ≤ 1) →
      (∀ e ∈ univ.powersetCard 2 \ F,
        (∑ i, if e ∈ templateLabel (cliqueTemplates univ k F) i then w i else 0) = 1) →
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ univ.powersetCard 2 \ F ∧ IsPairDecomposition k P B ∧
        ∀ v, (degree ((univ.powersetCard 2 \ F) \ P) v : ℝ) ≤
          (r * D / Δ + Δ ^ (-(δ / (50 * (r + 1) ^ 2)))) * n := by
  have hr : 1 ≤ k.choose 2 := Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  obtain ⟨Δ₀, hΔ₀⟩ := exists_matching_of_fractional_edges δ hδ0 hδ1 (k.choose 2) hr
  refine ⟨Δ₀, ?_⟩
  intro n hn Δ hΔ hΔ1 r s D hD hround hcode hsize hnsize hmass F hF hdeg w hw hmax hexact
  let 𝒯 := cliqueTemplates (univ : Finset (Fin n)) k F
  let L := templateLabel 𝒯
  let E : Finset (Finset (Fin n)) := univ.powersetCard 2 \ F
  let S : Fin n → Finset (Finset (Fin n)) := fun v => E.filter (v ∈ ·)
  have hΔpos : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hrpos : 0 < r := by
    dsimp [r]
    exact_mod_cast (Nat.zero_lt_of_lt hr)
  have hW : 0 ≤ 2 / (D * r) := by positivity
  have huniform : ∀ i : TemplateIndices 𝒯, (L i).card = k.choose 2 :=
    templateLabel_uniform (cliqueTemplates_uniform univ k F)
  have hcodes : ∀ e f, e ≠ f →
      Δ * (∑ i : TemplateIndices 𝒯, if e ∈ L i ∧ f ∈ L i then w i else 0) ≤
        Δ ^ (1 - δ) := by
    intro e f hef
    have hc := templateLabel_clique_codegree_le (V := (univ : Finset (Fin n)))
      (F := F) (by omega : 1 ≤ k) e f hef
    simp only [card_univ, Fintype.card_fin] at hc
    have hc' : ((univ.filter (fun i : TemplateIndices 𝒯 => e ∈ L i ∧ f ∈ L i)).card : ℝ) ≤
        ((n - 3).choose (k - 1) : ℝ) * s := by
      dsimp [L, 𝒯, s]
      exact_mod_cast hc
    calc
      _ ≤ Δ * (((univ.filter (fun i : TemplateIndices 𝒯 => e ∈ L i ∧ f ∈ L i)).card : ℝ) *
          (2 / (D * r))) :=
        mul_le_mul_of_nonneg_left (sum_ite_le_card_mul w (fun i => (hw i).2) _) hΔpos.le
      _ ≤ Δ * ((((n - 3).choose (k - 1) : ℝ) * s) * (2 / (D * r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hW) hΔpos.le
      _ = Δ * (2 / (D * r)) * s * ((n - 3).choose (k - 1) : ℝ) := by ring
      _ ≤ _ := hcode
  have hcards : Δ * (∑ i : TemplateIndices 𝒯, w i) ≤
      Real.exp (Δ ^ ((δ / (50 * (k.choose 2 + 1 : ℝ) ^ 2)) ^ 2)) := by
    have hc := templateIndices_card 𝒯 (cliqueTemplates_uniform univ k F)
    have ht := cliqueTemplates_card_le (univ : Finset (Fin n)) k F
    simp only [card_univ, Fintype.card_fin] at ht
    have hc' : (Fintype.card (TemplateIndices 𝒯) : ℝ) ≤
        (n.choose (k + 2) : ℝ) * s := by
      dsimp [s]
      exact_mod_cast (hc.le.trans (Nat.mul_le_mul_right _ ht))
    have hsum : (∑ i : TemplateIndices 𝒯, w i) ≤
        (Fintype.card (TemplateIndices 𝒯) : ℝ) * (2 / (D * r)) := by
      calc
        _ ≤ ∑ _i : TemplateIndices 𝒯, (2 / (D * r)) := sum_le_sum (fun i _ => (hw i).2)
        _ = _ := by simp
    calc
      _ ≤ Δ * ((Fintype.card (TemplateIndices 𝒯) : ℝ) * (2 / (D * r))) :=
        mul_le_mul_of_nonneg_left hsum hΔpos.le
      _ ≤ Δ * (((n.choose (k + 2) : ℝ) * s) * (2 / (D * r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hW) hΔpos.le
      _ = Δ * (2 / (D * r)) * s * (n.choose (k + 2) : ℝ) := by ring
      _ ≤ _ := hsize
  have hstars : ∀ v, (n : ℝ) / 2 ≤ ((S v).card : ℝ) ∧ ((S v).card : ℝ) ≤ n :=
    dense_pair_star_bounds hn hF hdeg
  have hdegrees : ∀ v, ∀ e ∈ S v,
      ((univ.filter (fun i : TemplateIndices 𝒯 => e ∈ L i)).card : ℝ) ≤ r * D := by
    intro _ e _
    have h := templateLabel_clique_degree_le (V := (univ : Finset (Fin n))) (k := k) (F := F) e
    simp only [card_univ, Fintype.card_fin] at h
    simpa [r, D, mul_comm] using (Nat.cast_le (α := ℝ)).mpr h
  have hmass' : ∀ v, (k.choose 2 + 1 : ℝ) * Δ ^ (1 + δ) ≤ (Δ - r * D) * (S v).card := by
    intro v
    have hhalf : Δ / 2 ≤ Δ - r * D := by
      have h := (div_le_iff₀ hΔpos).mp hround
      linarith
    have hleft : (k.choose 2 + 1 : ℝ) * Δ ^ (1 + δ) ≤ (n : ℝ) / 4 * Δ := by
      calc
        _ = ((r + 1) * Δ ^ δ) * Δ := by rw [Real.rpow_add hΔpos, Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmass hΔpos.le
    have hright : Δ / 2 * ((n : ℝ) / 2) ≤ (Δ - r * D) * (S v).card :=
      mul_le_mul hhalf (hstars v).1 (by positivity) (by linarith)
    nlinarith
  obtain ⟨M, hMsub, hM, hleave⟩ :=
    hΔ₀ Δ hΔ (Finset (Fin n)) (TemplateIndices 𝒯) L w (r * D) huniform
      (fun i => (hw i).1) hmax hcodes hcards
      (Fin n) S
      (fun _ e he => hexact e (mem_filter.mp he).1)
      hdegrees (by simpa using hnsize) hmass'
  have hMH : M ⊆ cliqueHypergraph (univ : Finset (Fin n)) k := by
    intro Q hQ
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hMsub hQ)
    exact templateLabel_clique i
  obtain ⟨B, _, hB⟩ := cliqueHypergraph_matching_decomposition hMH hM
  refine ⟨M.biUnion id, B, ?_, hB, ?_⟩
  · intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hMsub hQ)
    exact templateLabel_vertex i heQ
  · intro v
    have hsets : (E \ M.biUnion id).filter (v ∈ ·) = S v \ M.biUnion id := by
      ext e
      simp only [mem_filter, Finset.mem_sdiff, S]
      tauto
    change (((E \ M.biUnion id).filter (v ∈ ·)).card : ℝ) ≤ _
    rw [hsets]
    exact (hleave v).trans (mul_le_mul_of_nonneg_left (hstars v).2 (by positivity))

/-- A fixed deletion tolerance suffices for every desired packing accuracy.
The quantifier order prevents a circular choice of reserve density and error. -/
@[expose] def HasRobustCliquePackings (k : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard 2 →
      (∀ v, (Pseudorandom.degree F v : ℝ) ≤ ε * n) →
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ univ.powersetCard 2 \ F ∧ IsPairDecomposition k P B ∧
        ∀ v, (Pseudorandom.degree ((univ.powersetCard 2 \ F) \ P) v : ℝ) ≤ η * n

/-- A deletion tolerance depending only on `k` works for every positive local
leftover tolerance. -/
theorem has_robust_clique_packings (k : ℕ) (hk : 3 ≤ k) :
    HasRobustCliquePackings k := by
  obtain ⟨ε, hε, hεquarter, hboost⟩ := exists_fractional_clique_boost k hk
  refine ⟨ε, hε, ?_⟩
  intro η hη
  let δ : ℝ := 1 / (2 * ((k : ℝ) + 2))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    apply (div_lt_one (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))).mpr
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  obtain ⟨Δ₀, hmatching⟩ := exists_cliquePacking_of_fractional_boost δ hδ0 hδ1 k hk
  filter_upwards [eventually_regularity_boost_bounds k hk Δ₀ η hη,
    eventually_ge_atTop (max (k + 2) 6)] with n hbounds hn
  obtain ⟨hΔ1, hΔ, hD, hround, hcode, hsize, hnsize, hmass, herr⟩ := hbounds
  have hnk : k + 2 ≤ n := (le_max_left _ _).trans hn
  have hn6 : 6 ≤ n := (le_max_right _ _).trans hn
  intro F hF hdeg
  obtain ⟨w, hw, hmax, hexact⟩ := hboost n hnk hn6 F hF hdeg
  have hdeg' : ∀ v, (degree F v : ℝ) ≤ (n : ℝ) / 4 := by
    intro v
    calc
      _ ≤ ε * n := hdeg v
      _ ≤ (1 / 4 : ℝ) * n := mul_le_mul_of_nonneg_right hεquarter (Nat.cast_nonneg n)
      _ = _ := by ring
  obtain ⟨P, B, hP, hB, hleave⟩ :=
    hmatching n (by omega) ((n : ℝ) ^ (k + 2)) hΔ hΔ1 hD hround hcode hsize hnsize hmass
      F hF hdeg' w hw hmax hexact
  refine ⟨P, B, hP, hB, ?_⟩
  intro v
  exact (hleave v).trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg n))

end ExistenceOfSteinerSystems
