/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerWeakStep
public import ExistenceOfDesigns.UniformRefinerFiniteExtension
public import ExistenceOfDesigns.UniformRefinerCounts

/-! # Iterating dense refinement with a geometric budget -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- Halving the vertex set makes a linear cost per step summable. The final
remainder bound depends on the fixed cutoff, not on any accuracy parameter. -/
theorem exists_dense_bounded_refinement {r k C μ n₀ : ℕ} {A : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hn₀ : 0 < n₀)
    (hstep : WeakRefinementStep r k C μ n₀ (fun n => μ * n) (fun n => A * n)) :
    ∀ s : ℕ, ∀ (α ι : Type) [Finite α] [DecidableEq α] [Finite ι] [DecidableEq ι],
      ∀ (p : ι → Finset α) (X : Finset ι) (S : Finset α), S.card = s →
      (∀ i ∈ X, p i ∈ S.powersetCard r) →
      (∀ e, (X.filter (p · = e)).card ≤ μ) →
      Nonempty (BoundedRefinement r k C (n₀.choose r * μ) p X S (2 * A * s)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro α ι _ _ _ _ p X S hS hs hμ
    let := Fintype.ofFinite α
    let := Fintype.ofFinite ι
    classical
    by_cases hsmall : s < n₀
    · have hc : X.card ≤ n₀.choose r * μ :=
        (labeled_card_le_multiplicity r μ p X S hs hμ).trans
          (Nat.mul_le_mul_right μ (Nat.choose_le_choose r (by omega)))
      exact ⟨BoundedRefinement.identity r k C _ p X S _
        (by positivity) hs hc⟩
    · have hd : ∀ t, t.card = r - 1 →
          (labeledSubsetDegree p X t : ℝ) ≤ (μ : ℝ) * S.card := by
        intro t ht
        have h := labeled_codegree_le_multiplicity r μ hr p X S hs hμ t ht
        exact_mod_cast h.trans_eq (Nat.mul_comm _ _)
      obtain ⟨m, p₁, R, Y, H, Z, h⟩ := hstep α ι p X S S (by omega)
        Subset.rfl (by omega) (fun i hi => by
          obtain ⟨ha, hc⟩ := mem_powersetCard.mp (hs i hi)
          exact ⟨hc, ha⟩) hμ hd
      have hZlt : Z.card < s := by
        have hz := h.remainder_small
        omega
      have hY : ∀ i ∈ Y, p₁ i ∈ Z.powersetCard r := fun i hi =>
        mem_powersetCard.mpr ⟨h.remainder_support i hi,
          h.uniform i (h.refiner.remainder_subset hi)⟩
      obtain ⟨t⟩ := ih Z.card hZlt α (ι ⊕ Fin m) p₁ Y Z rfl hY
        h.remainder_multiplicity
      have hh : ∀ i ∈ X.map Function.Embedding.inl ∪ R, p₁ i ∈ S.powersetCard r :=
        fun i hi => mem_powersetCard.mpr ⟨h.ambient i hi, h.uniform i hi⟩
      let t' := BoundedRefinement.prepend p₁ R Y H h.roots h.new_labels h.refiner
        h.participation hh h.remainder_pool h.reserve_degree h.family_degree t
      have hbudget : A * S.card + 2 * A * Z.card ≤ 2 * A * s := by
        have hz : 2 * Z.card ≤ s := by have := h.remainder_small; omega
        have hz' : 2 * (Z.card : ℝ) ≤ s := by exact_mod_cast hz
        rw [hS]
        nlinarith [mul_le_mul_of_nonneg_left hz' hA]
      exact ⟨t'.enlarge hbudget⟩

end ExistenceOfDesigns.Uniform
