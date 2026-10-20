/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerMultiplicityIteration

/-! # Sparse iteration with a logarithmic multiplicity budget

Only finitely many sparse tolerances are needed for any prescribed accuracy.
The dense tail keeps the terminal size and participation bounds fixed.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- Uniform refinement at one input density and one output budget. -/
def BoundedRefinementAtWithMultiplicity (r k C μ B : ℕ) (M : ℕ → ℕ) (ρ b : ℝ) (n₁ : ℕ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι],
    ∀ (p : ι → Finset α) (X : Finset ι) (S : Finset α),
      n₁ ≤ S.card → (∀ i ∈ X, p i ∈ S.powersetCard r) →
      (∀ e, (X.filter (p · = e)).card ≤ μ) →
      (∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ ρ * S.card) →
      ∃ t : BoundedRefinement r k C B p X S (b * S.card),
        HasSupportMultiplicity t.support t.reserve (M S.card * (Nat.log 2 S.card + 1))

theorem exists_sparse_prefix_refinement_with_multiplicity {r k C μ B : ℕ} {a : ℝ} {M : ℕ → ℕ}
    (ha : 0 ≤ a) (hM : Monotone M)
    (hdense : ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι],
      ∀ (p : ι → Finset α) (X : Finset ι) (S : Finset α),
        (∀ i ∈ X, p i ∈ S.powersetCard r) →
        (∀ e, (X.filter (p · = e)).card ≤ μ) →
        ∃ t : BoundedRefinement r k C B p X S (a * S.card),
          HasSupportMultiplicity t.support t.reserve (M S.card * (Nat.log 2 S.card + 1)))
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      WeakRefinementStepWithMultiplicity r k C μ n₁ M (fun n => ρ * n) (fun n => ε * n))
    (t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      BoundedRefinementAtWithMultiplicity r k C μ B M ρ (ε + a / (2 : ℝ) ^ t) n₁ := by
  induction t with
  | zero =>
    refine ⟨1, by norm_num, 0, ?_⟩
    intro α ι _ _ _ _ p X S _ hs hμ _
    obtain ⟨b, hmult⟩ := hdense α ι p X S hs hμ
    refine ⟨b.enlarge ?_, hmult⟩
    simp only [pow_zero, div_one]
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) S.card)]
  | succ t ih =>
    obtain ⟨ρ₀, hρ₀, n₀, hprev⟩ := ih
    let δ := min (ε / 2) (ρ₀ / 16)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨ρ₁, hρ₁, n₁, hnext⟩ := hstep δ hδ
    let ρ := min ρ₁ (ρ₀ / 16)
    refine ⟨ρ, lt_min hρ₁ (by positivity), max n₁ (max (4 * n₀) 8), ?_⟩
    intro α ι _ _ _ _ p X S hn hs hμ hd
    classical
    have hn₁ : n₁ ≤ S.card := (le_max_left _ _).trans hn
    have hn₀ : 4 * n₀ ≤ S.card := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn8 : 8 ≤ S.card := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hnnonneg : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hρρ₁ : ρ ≤ ρ₁ := min_le_left _ _
    have hρsmall : ρ ≤ ρ₀ / 16 := min_le_right _ _
    have hδsmall : δ ≤ ρ₀ / 16 := min_le_right _ _
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    obtain ⟨m, p₁, R, Y, H, Z, h, hstepMult⟩ := hnext α ι p X S S hn₁
      Subset.rfl (by omega) (fun i hi => by
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (hs i hi)
        exact ⟨hcard, hsub⟩) hμ
      (fun s hsc => (hd s hsc).trans
        (mul_le_mul_of_nonneg_right hρρ₁ hnnonneg))
    have hZlarge : S.card ≤ 8 * Z.card := by
      have hz := h.remainder_large
      omega
    have hZthreshold : n₀ ≤ Z.card := by
      have hz := h.remainder_large
      omega
    have hZsmall : 2 * Z.card ≤ S.card := by
      have hz := h.remainder_small
      omega
    have hYsupported : ∀ i ∈ Y, p₁ i ∈ Z.powersetCard r := fun i hi =>
      mem_powersetCard.mpr ⟨h.remainder_support i hi,
        h.uniform i (h.refiner.remainder_subset hi)⟩
    have hYdegree : ∀ s, s.card = r - 1 →
        (labeledSubsetDegree p₁ Y s : ℝ) ≤ ρ₀ * Z.card := by
      intro s hsc
      have hmono := labeledSubsetDegree_mono p₁ h.refiner.remainder_subset s
      rw [labeledSubsetDegree_union p₁ h.refiner.disjoint.symm,
        labeledSubsetDegree_map_preserving_support p p₁ Function.Embedding.inl h.roots] at hmono
      have hm : (labeledSubsetDegree p₁ Y s : ℝ) ≤
          labeledSubsetDegree p X s + labeledSubsetDegree p₁ R s := by exact_mod_cast hmono
      have hZ : (S.card : ℝ) ≤ 8 * Z.card := by exact_mod_cast hZlarge
      have h1 := mul_le_mul_of_nonneg_right hρsmall hnnonneg
      have h2 := mul_le_mul_of_nonneg_right hδsmall hnnonneg
      have h3 := mul_le_mul_of_nonneg_left hZ hρ₀.le
      have hx := hd s hsc
      have hR := h.reserve_degree s hsc
      nlinarith
    obtain ⟨b, hprevMult⟩ := hprev α (ι ⊕ Fin m) p₁ Y Z hZthreshold hYsupported
      h.remainder_multiplicity hYdegree
    have hsup : ∀ i ∈ X.map Function.Embedding.inl ∪ R, p₁ i ∈ S.powersetCard r :=
      fun i hi => mem_powersetCard.mpr ⟨h.ambient i hi, h.uniform i hi⟩
    let b' := BoundedRefinement.prepend p₁ R Y H h.roots h.new_labels h.refiner
      h.participation hsup h.remainder_pool h.reserve_degree h.family_degree b
    have hmult := BoundedRefinement.prepend_multiplicity p₁ R Y H h.roots h.new_labels
      h.refiner h.participation hsup h.remainder_pool h.reserve_degree h.family_degree
      b hstepMult hprevMult
    have hmult' : HasSupportMultiplicity b'.support b'.reserve
        (M S.card * (Nat.log 2 S.card + 1)) :=
      hmult.mono_bound (refinement_multiplicity_budget_step M hM (by omega) h.remainder_small)
    refine ⟨b'.enlarge ?_, hmult'⟩
    have hZ : 2 * (Z.card : ℝ) ≤ S.card := by exact_mod_cast hZsmall
    have hb : 0 ≤ ε + a / (2 : ℝ) ^ t := by positivity
    have h1 := mul_le_mul_of_nonneg_right hδε hnnonneg
    have h2 := mul_le_mul_of_nonneg_left hZ hb
    rw [pow_succ, div_mul_eq_div_div]
    nlinarith

/-- The dense tail can be made arbitrarily small by a fixed number of sparse steps. -/
theorem exists_sparse_bounded_refinement_with_multiplicity {r k C μ B : ℕ} {a : ℝ} {M : ℕ → ℕ}
    (ha : 0 ≤ a) (hM : Monotone M)
    (hdense : ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι],
      ∀ (p : ι → Finset α) (X : Finset ι) (S : Finset α),
        (∀ i ∈ X, p i ∈ S.powersetCard r) →
        (∀ e, (X.filter (p · = e)).card ≤ μ) →
        ∃ t : BoundedRefinement r k C B p X S (a * S.card),
          HasSupportMultiplicity t.support t.reserve (M S.card * (Nat.log 2 S.card + 1)))
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ,
      WeakRefinementStepWithMultiplicity r k C μ n₁ M (fun n => ρ * n) (fun n => ε * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₁ : ℕ, BoundedRefinementAtWithMultiplicity r k C μ B M ρ ε n₁ := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * a / ε)
  have ht' : (t : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have hpow : 0 < (2 : ℝ) ^ t := by positivity
  have htail : a / (2 : ℝ) ^ t ≤ ε / 2 := by
    apply (div_le_iff₀ hpow).mpr
    have hh := (div_lt_iff₀ hε).mp ht
    nlinarith [mul_le_mul_of_nonneg_left ht' hε.le]
  obtain ⟨ρ, hρ, n₁, h⟩ := exists_sparse_prefix_refinement_with_multiplicity ha hM hdense hstep t
    (ε / 2) (half_pos hε)
  refine ⟨ρ, hρ, n₁, ?_⟩
  intro α ι _ _ _ _ p X S hn hs hμ hd
  obtain ⟨b, hmult⟩ := h α ι p X S hn hs hμ hd
  exact ⟨b.enlarge (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg S.card)), hmult⟩

end ExistenceOfDesigns.Uniform
