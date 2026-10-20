/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRegularityBoost
public import ExistenceOfSteinerSystems.RegularityBoostWeighted
public import ExistenceOfSteinerSystems.UniformRegularityAsymptotics
public import ExistenceOfSteinerSystems.UniformProofObligations
public import ExistenceOfSteinerSystems.RobustCliquePacking

/-! # Robust approximate decompositions in arbitrary uniformity -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Pseudorandom Filter

lemma dense_star_bounds {n r : ℕ} (hr : 0 < r) (hn : 4 * r ≤ n)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard r)
    (hdeg : HasCodegreeBound r F ((n : ℝ)/4))
    (s : Finset (Fin n)) (hs : s.card = r - 1) :
    (n : ℝ)/2 ≤ (subsetDegree (univ.powersetCard r \ F) s : ℝ) ∧
      (subsetDegree (univ.powersetCard r \ F) s : ℝ) ≤ n := by
  have hcomplete : subsetDegree (univ.powersetCard r : Finset (Finset (Fin n))) s =
      n - (r - 1) := by
    rw [subsetDegree_powersetCard r univ s (subset_univ _) (by omega), hs,
      card_univ, Fintype.card_fin, show r-(r - 1)=1 by omega, Nat.choose_one_right]
  have hmono := subsetDegree_mono hF s
  rw [hcomplete] at hmono
  rw [subsetDegree_sdiff hF, hcomplete, Nat.cast_sub hmono,
    Nat.cast_sub (by omega : r - 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hnr : 4*(r : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · linarith [hdeg s hs]
  · have := Nat.cast_nonneg (α := ℝ) (subsetDegree F s)
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith

/-- Finite numerical matching reduction for bounded fractional template weights. -/
theorem exists_cliquePacking_of_fractional_boost
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r k : ℕ) (hr : 0 < r) (hk : r ≤ k) :
    ∃ Δ₀ : ℝ, ∀ n : ℕ, 4 * r ≤ n →
    ∀ Δ : ℝ, Δ₀ ≤ Δ → 1 ≤ Δ →
      let R : ℝ := k.choose r
      let A : ℝ := (k + r).choose r
      let D : ℝ := (n - r).choose k
      0 < D →
      R * D / Δ ≤ 1 / 2 →
      Δ * (2 / (D * R)) * A * ((n - (r + 1)).choose (k - 1) : ℝ) ≤ Δ ^ (1 - δ) →
      Δ * (2 / (D * R)) * A * (n.choose (k + r) : ℝ) ≤
        Real.exp (Δ ^ ((δ / (50 * (R + 1) ^ 2)) ^ 2)) →
      (n : ℝ)^(r - 1) ≤ Real.exp (Δ ^ ((δ / (50 * (R + 1) ^ 2)) ^ 2)) →
      (R + 1) * Δ ^ δ ≤ (n : ℝ) / 4 →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard r →
      HasCodegreeBound r F ((n : ℝ)/4) →
    ∀ w : TemplateIndices r (cliqueTemplates univ r k F) → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 2 / (D * R)) →
      (∀ e, (∑ i, if e ∈ templateLabel r (cliqueTemplates univ r k F) i then w i else 0) ≤ 1) →
      (∀ e ∈ univ.powersetCard r \ F,
        (∑ i, if e ∈ templateLabel r (cliqueTemplates univ r k F) i then w i else 0) = 1) →
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ univ.powersetCard r \ F ∧ IsDecomposition r k P B ∧
        ∀ v : Finset (Fin n), v.card = r - 1 → (subsetDegree ((univ.powersetCard r \ F) \ P) v : ℝ) ≤
          (R * D / Δ + Δ ^ (-(δ / (50 * (R + 1) ^ 2)))) * n := by
  have hR : 1 ≤ k.choose r := Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  obtain ⟨Δ₀, hΔ₀⟩ := exists_matching_of_fractional_edges δ hδ0 hδ1 (k.choose r) hR
  refine ⟨Δ₀, ?_⟩
  intro n hn Δ hΔ hΔ1 R A D hD hround hcode hsize hnsize hmass F hF hdeg w hw hmax hexact
  let 𝒯 := cliqueTemplates (univ : Finset (Fin n)) r k F
  let L := templateLabel r 𝒯
  let E : Finset (Finset (Fin n)) := univ.powersetCard r \ F
  let I := ↥((univ : Finset (Fin n)).powersetCard (r - 1))
  let S : I → Finset (Finset (Fin n)) := fun v => E.filter (v.val ⊆ ·)
  have hΔpos : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hrpos : 0 < R := by
    dsimp [R]
    exact_mod_cast (Nat.zero_lt_of_lt hR)
  have hW : 0 ≤ 2 / (D * R) := by positivity
  have huniform : ∀ i : TemplateIndices r 𝒯, (L i).card = k.choose r :=
    templateLabel_uniform (cliqueTemplates_uniform univ r k F)
  have hcodes : ∀ e f, e ≠ f →
      Δ * (∑ i : TemplateIndices r 𝒯, if e ∈ L i ∧ f ∈ L i then w i else 0) ≤
        Δ ^ (1 - δ) := by
    intro e f hef
    have hc := templateLabel_clique_codegree_le (V := (univ : Finset (Fin n)))
      (F := F) hr (by omega : 1 ≤ k) e f hef
    simp only [card_univ, Fintype.card_fin] at hc
    have hc' : ((univ.filter (fun i : TemplateIndices r 𝒯 => e ∈ L i ∧ f ∈ L i)).card : ℝ) ≤
        ((n - (r + 1)).choose (k - 1) : ℝ) * A := by
      dsimp [L, 𝒯, A]
      exact_mod_cast hc
    calc
      _ ≤ Δ * (((univ.filter (fun i : TemplateIndices r 𝒯 => e ∈ L i ∧ f ∈ L i)).card : ℝ) *
          (2 / (D * R))) :=
        mul_le_mul_of_nonneg_left (sum_ite_le_card_mul w (fun i => (hw i).2) _) hΔpos.le
      _ ≤ Δ * ((((n - (r + 1)).choose (k - 1) : ℝ) * A) * (2 / (D * R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hW) hΔpos.le
      _ = Δ * (2 / (D * R)) * A * ((n - (r + 1)).choose (k - 1) : ℝ) := by ring
      _ ≤ _ := hcode
  have hcards : Δ * (∑ i : TemplateIndices r 𝒯, w i) ≤
      Real.exp (Δ ^ ((δ / (50 * (k.choose r + 1 : ℝ) ^ 2)) ^ 2)) := by
    have hc := templateIndices_card 𝒯 (cliqueTemplates_uniform univ r k F)
    have ht := cliqueTemplates_card_le (univ : Finset (Fin n)) r k F
    simp only [card_univ, Fintype.card_fin] at ht
    have hc' : (Fintype.card (TemplateIndices r 𝒯) : ℝ) ≤
        (n.choose (k + r) : ℝ) * A := by
      dsimp [A]
      exact_mod_cast (hc.le.trans (Nat.mul_le_mul_right _ ht))
    have hsum : (∑ i : TemplateIndices r 𝒯, w i) ≤
        (Fintype.card (TemplateIndices r 𝒯) : ℝ) * (2 / (D * R)) := by
      calc
        _ ≤ ∑ _i : TemplateIndices r 𝒯, (2 / (D * R)) := sum_le_sum (fun i _ => (hw i).2)
        _ = _ := by simp
    calc
      _ ≤ Δ * ((Fintype.card (TemplateIndices r 𝒯) : ℝ) * (2 / (D * R))) :=
        mul_le_mul_of_nonneg_left hsum hΔpos.le
      _ ≤ Δ * (((n.choose (k + r) : ℝ) * A) * (2 / (D * R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hW) hΔpos.le
      _ = Δ * (2 / (D * R)) * A * (n.choose (k + r) : ℝ) := by ring
      _ ≤ _ := hsize
  have hstars : ∀ v, (n : ℝ) / 2 ≤ ((S v).card : ℝ) ∧ ((S v).card : ℝ) ≤ n :=
    fun v => dense_star_bounds hr hn hF hdeg v.val (mem_powersetCard.mp v.property).2
  have hdegrees : ∀ v, ∀ e ∈ S v,
      ((univ.filter (fun i : TemplateIndices r 𝒯 => e ∈ L i)).card : ℝ) ≤ R * D := by
    intro _ e _
    have h := templateLabel_clique_degree_le (V := (univ : Finset (Fin n))) (k := k) hr (F := F) e
    simp only [card_univ, Fintype.card_fin] at h
    simpa [R, D, mul_comm] using (Nat.cast_le (α := ℝ)).mpr h
  have hmass' : ∀ v, (k.choose r + 1 : ℝ) * Δ ^ (1 + δ) ≤ (Δ - R * D) * (S v).card := by
    intro v
    have hhalf : Δ / 2 ≤ Δ - R * D := by
      have h := (div_le_iff₀ hΔpos).mp hround
      linarith
    have hleft : (k.choose r + 1 : ℝ) * Δ ^ (1 + δ) ≤ (n : ℝ) / 4 * Δ := by
      calc
        _ = ((R + 1) * Δ ^ δ) * Δ := by rw [Real.rpow_add hΔpos, Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmass hΔpos.le
    have hright : Δ / 2 * ((n : ℝ) / 2) ≤ (Δ - R * D) * (S v).card :=
      mul_le_mul hhalf (hstars v).1 (by positivity) (by linarith)
    nlinarith
  obtain ⟨M, hMsub, hM, hleave⟩ :=
    hΔ₀ Δ hΔ (Finset (Fin n)) (TemplateIndices r 𝒯) L w (R * D) huniform
      (fun i => (hw i).1) hmax hcodes hcards
      I S
      (fun _ e he => hexact e (mem_filter.mp he).1)
      hdegrees (by
        apply le_trans _ hnsize
        change (Fintype.card I : ℝ) ≤ (n : ℝ)^(r - 1)
        have hi : Fintype.card I = n.choose (r - 1) := by simp [I]
        rw [hi]
        exact_mod_cast Nat.choose_le_pow n (r - 1)) hmass'
  have hMH : M ⊆ cliqueHypergraph (univ : Finset (Fin n)) r k := by
    intro Q hQ
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hMsub hQ)
    exact templateLabel_clique i
  obtain ⟨B, _, hB⟩ := cliqueHypergraph_matching_decomposition hMH hM
  refine ⟨M.biUnion id, B, ?_, hB, ?_⟩
  · intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hMsub hQ)
    exact templateLabel_vertex i heQ
  · intro v hv
    let j : I := ⟨v, mem_powersetCard.mpr ⟨subset_univ _, hv⟩⟩
    have hsets : (E \ M.biUnion id).filter (v ⊆ ·) = S j \ M.biUnion id := by
      ext e
      simp only [mem_filter, Finset.mem_sdiff, S, j]
      tauto
    change (((E \ M.biUnion id).filter (v ⊆ ·)).card : ℝ) ≤ _
    rw [hsets]
    exact (hleave j).trans (mul_le_mul_of_nonneg_left (hstars j).2 (by positivity))

/-- A deletion tolerance depending only on `r` and `k` works for every positive local
leftover tolerance. -/
theorem has_robust_clique_packings (r k : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    HasRobustCliquePackings r k := by
  obtain ⟨ε, hε, hεquarter, hboost⟩ := exists_fractional_clique_boost r k (by omega) hk.le
  refine ⟨ε, hε, ?_⟩
  intro η hη
  let δ : ℝ := 1 / (2 * ((k : ℝ) + (r : ℝ)))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    apply (div_lt_one (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + (r : ℝ)))).mpr
    have := Nat.cast_nonneg (α := ℝ) k
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  obtain ⟨Δ₀, hmatching⟩ := exists_cliquePacking_of_fractional_boost δ hδ0 hδ1 r k (by omega) hk.le
  filter_upwards [eventually_regularity_boost_bounds r k (by omega) (by omega) Δ₀ η hη,
    eventually_ge_atTop (max (2 * (k + r)) (4 * r))] with n hbounds hn
  obtain ⟨hΔ1, hΔ, hD, hround, hcode, hsize, hnsize, hmass, herr⟩ := hbounds
  have hnk : 2 * (k + r) ≤ n := (le_max_left _ _).trans hn
  have hn6 : 4 * r ≤ n := (le_max_right _ _).trans hn
  intro F hF hdeg
  obtain ⟨w, hw, hmax, hexact⟩ := hboost n hnk (by omega) F hF hdeg
  have hdeg' : HasCodegreeBound r F ((n : ℝ)/4) := by
    intro v hv
    calc
      _ ≤ ε * n := hdeg v hv
      _ ≤ (1 / 4 : ℝ) * n := mul_le_mul_of_nonneg_right hεquarter (Nat.cast_nonneg n)
      _ = _ := by ring
  obtain ⟨P, B, hP, hB, hleave⟩ :=
    hmatching n (by omega) ((n : ℝ) ^ (k + r)) hΔ hΔ1 hD hround hcode hsize hnsize hmass
      F hF hdeg' w hw hmax hexact
  refine ⟨P, B, hP, hB, ?_⟩
  intro v hv
  exact (hleave v hv).trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg n))

end SteinerSystems.Uniform
