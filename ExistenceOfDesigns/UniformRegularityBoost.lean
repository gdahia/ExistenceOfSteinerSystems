/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformFractionalTemplates
public import ExistenceOfDesigns.UniformReserveOverlap
public import ExistenceOfDesigns.CliqueDeletion

/-! # Fractional unit degrees after a fixed sparse deletion -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Pseudorandom

lemma pow_le_scaled_shifted_choose (r k n : ℕ) (hn : 2 * (k + r) ≤ n) :
    (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - r).choose k : ℝ) := by
  have hs : n ≤ 2 * (n - r + 1 - k) := by omega
  have hsc : (n : ℝ) ≤ 2 * ((n - r + 1 - k : ℕ) : ℝ) := by exact_mod_cast hs
  have hc := Nat.pow_le_choose (α := ℝ) k (n - r)
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hc' := (div_le_iff₀ hfac).mp hc
  calc
    _ ≤ (2 * ((n - r + 1 - k : ℕ) : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hsc k
    _ = (2 : ℝ) ^ k * ((n - r + 1 - k : ℕ) : ℝ) ^ k := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ k * (((n - r).choose k : ℝ) * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = _ := by ring

lemma survivingCliques_degree_deficit {α : Type*} [DecidableEq α]
    {V : Finset α} {r k d : ℕ} (hr : 0 < r) (hrk : r < k)
    {F : Finset (Finset α)} (hF : F ⊆ V.powersetCard r)
    (hdeg : ∀ s : Finset α, s.card = r - 1 → subsetDegree F s ≤ d)
    {e : Finset α} (he : e ∈ V.powersetCard r \ F) :
    (V.card - r).choose (k - r) ≤ degree (survivingCliques V r k F) e +
      2 ^ r * d * V.card ^ (k - r - 1) := by
  have h := degree_le_avoiding_degree_add_codegrees (cliqueHypergraph V r k) F e
  rw [cliqueHypergraph_degree hr hrk.le (mem_sdiff.mp he).1] at h
  exact h.trans (Nat.add_le_add_left
    (sum_cliqueHypergraph_codegree_le hr hrk hF hdeg (mem_sdiff.mp he).1
      (mem_sdiff.mp he).2) _)

lemma cliqueTemplates_nearregular {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : 2 * (k + r) ≤ n) {ε ξ : ℝ} (hε : 0 ≤ ε)
    (hscale : ε * ((2 : ℝ) ^ r * 2 ^ k * (k.factorial : ℝ)) ≤ ξ)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard r)
    (hdeg : HasCodegreeBound r F (ε * n))
    {e : Finset (Fin n)} (he : e ∈ univ.powersetCard r \ F) :
    (1 - ξ) * ((n - r).choose k : ℝ) ≤ (templateDegree (cliqueTemplates univ r k F) e : ℝ) ∧
      (templateDegree (cliqueTemplates univ r k F) e : ℝ) ≤ ((n - r).choose k : ℝ) := by
  let d := ⌊ε * n⌋₊
  have hd : (d : ℝ) ≤ ε * n := Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg n))
  have hdeg' : ∀ s : Finset (Fin n), s.card = r - 1 → subsetDegree F s ≤ d :=
    fun s hs => Nat.le_floor (hdeg s hs)
  have hecard := (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  rw [cliqueTemplates_degree _ _ _ _ hr hecard]
  have hupper := survivingCliques_degree_le (V := (univ : Finset (Fin n)))
    (r := r) (k := k + r) hr (by omega) F e
  have hdef := survivingCliques_degree_deficit (r := r) (k := k + r) hr (by omega) hF hdeg' he
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hupper hdef
  refine ⟨?_, Nat.cast_le.mpr hupper⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hexp : k - 1 + 1 = k := by omega
  have herr : ((2 ^ r * d * n ^ (k - 1) : ℕ) : ℝ) ≤ ξ * ((n - r).choose k : ℝ) := by
    push_cast
    calc
      _ ≤ (2 : ℝ) ^ r * (ε * n) * (n : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
      _ = ε * (2 : ℝ) ^ r * (n : ℝ) ^ k := by
        have hp : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * n := by
          simpa only [hexp] using (pow_succ (n : ℝ) (k - 1))
        rw [hp]
        ring
      _ ≤ ε * (2 : ℝ) ^ r * ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - r).choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left (pow_le_scaled_shifted_choose r k n hn) (by positivity)
      _ = (ε * ((2 : ℝ) ^ r * 2 ^ k * (k.factorial : ℝ))) * ((n - r).choose k : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)
  have hdef' : ((n - r).choose k : ℝ) ≤ (degree (survivingCliques univ r (k + r) F) e : ℝ) +
      ((2 ^ r * d * n ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hdef
  nlinarith

/-- A fixed positive deletion tolerance admits bounded fractional clique weights.
The tolerance is independent of the desired eventual matching accuracy. -/
theorem exists_fractional_clique_boost (r k : ℕ) (hr : 0 < r) (hk : r ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ n : ℕ, 2 * (k + r) ≤ n → 0 < k →
      ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard r →
        HasCodegreeBound r F (ε * n) →
      ∃ w : TemplateIndices r (cliqueTemplates univ r k F) → ℝ,
        (∀ i, 0 ≤ w i ∧ w i ≤ 2 / (((n - r).choose k : ℝ) * (k.choose r : ℝ))) ∧
        (∀ e, (∑ i, if e ∈ templateLabel r (cliqueTemplates univ r k F) i then w i else 0) ≤ 1) ∧
        ∀ e ∈ univ.powersetCard r \ F,
          (∑ i, if e ∈ templateLabel r (cliqueTemplates univ r k F) i then w i else 0) = 1 := by
  let R : ℝ := k.choose r
  let S : ℝ := (k + r).choose r
  have hR : 1 ≤ R := by
    dsimp [R]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega : r ≤ k))))
  have hs : 1 ≤ S := by
    dsimp [S]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega : r ≤ k
        + r))))
  let ξ : ℝ := 1 / (8 * (2 : ℝ) ^ r * S * R)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hpow : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hprod : 1 ≤ (2 : ℝ) ^ r * S * R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow hs) hR
  have hξhalf : ξ ≤ 1 / 2 := by
    dsimp [ξ]
    apply (div_le_div_iff₀ (by positivity : 0 < 8 * (2 : ℝ) ^ r * S * R) (by norm_num : (0 : ℝ)
        < 2)).mpr
    nlinarith
  have hsmall : (4 * (2 : ℝ) ^ r) * ξ * S * R ≤ 1 := by
    dsimp [ξ]
    have heq : (4 * (2 : ℝ) ^ r) * (1 / (8 * (2 : ℝ) ^ r * S * R)) * S * R = 1 / 2 := by
        field_simp; ring
    rw [heq]
    norm_num
  let ε : ℝ := min (1 / 4) (ξ / (((2 : ℝ) ^ r * 2 ^ k * (k.factorial : ℝ))))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hξ (by positivity))
  have hscale : ε * (((2 : ℝ) ^ r * 2 ^ k * (k.factorial : ℝ))) ≤ ξ := by
    apply (le_div_iff₀ (by positivity : 0 < ((2 : ℝ) ^ r * 2 ^ k * (k.factorial : ℝ)))).mp
    exact min_le_right _ _
  refine ⟨ε, hε, min_le_left _ _, ?_⟩
  intro n hn hk0 F hF hdeg
  let 𝒯 := cliqueTemplates (univ : Finset (Fin n)) r k F
  let D : ℝ := (n - r).choose k
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - r)
  let w : TemplateIndices r 𝒯 → ℝ :=
    fun i => correctedTemplateWeight 𝒯 r k D i.1.val i.2.val
  have hnear : ∀ e ∈ univ.powersetCard r \ F,
      (1 - ξ) * D ≤ (templateDegree 𝒯 e : ℝ) ∧ (templateDegree 𝒯 e : ℝ) ≤ D :=
    fun e he => cliqueTemplates_nearregular hr hk0 hn hε.le hscale hF hdeg he
  have hpositive : ∀ e ∈ univ.powersetCard r \ F, 0 < templateDegree 𝒯 e := by
    intro e he
    have h := (hnear e he).1
    have hp : (0 : ℝ) < templateDegree 𝒯 e := by nlinarith
    exact_mod_cast hp
  have hexact : ∀ e ∈ univ.powersetCard r \ F,
      (∑ i : TemplateIndices r 𝒯, if e ∈ templateLabel r 𝒯 i then w i else 0) = 1 := by
    intro e he
    exact templateLabel_fractional_degree (by omega)
      (cliqueTemplates_uniform univ r k F) hD
      (mem_powersetCard.mp (mem_sdiff.mp he).1).2 (hpositive e he)
  refine ⟨w, ?_, ?_, hexact⟩
  · intro i
    apply correctedTemplateWeight_bounds (by omega) 𝒯 hD hξ.le hξhalf hsmall
      (cliqueTemplates_uniform univ r k F _ i.1.property)
      (mem_powersetCard.mp i.2.property).2
    intro e he
    apply hnear
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
    · exact fun heF => disjoint_left.mp (mem_filter.mp i.1.property).2 he heF
  · intro e
    by_cases he : e ∈ univ.powersetCard r \ F
    · exact (hexact e he).le
    · have hzero : (∑ i : TemplateIndices r 𝒯, if e ∈ templateLabel r 𝒯 i then w i else 0) = 0 := by
        apply sum_eq_zero
        intro i _
        exact ite_eq_right (fun hi => he (templateLabel_vertex i hi))
      rw [hzero]
      norm_num

end ExistenceOfDesigns.Uniform
