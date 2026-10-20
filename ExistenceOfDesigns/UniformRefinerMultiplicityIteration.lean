/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerCounts
public import ExistenceOfDesigns.UniformRefinerFiniteExtension
public import ExistenceOfDesigns.UniformRefinerWeakStep

/-! # Repeated support bounds under refinement iteration -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
lemma BoundedRefinement.prepend_multiplicity {r k C B m M N : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S Z : Finset α} {a b : ℝ}
    (p₁ : ι ⊕ Fin m → Finset α) (R₁ Y₁ : Finset (ι ⊕ Fin m))
    (H₁ : Finset (Finset (ι ⊕ Fin m)))
    (hp : ∀ i, p₁ (Sum.inl i) = p i)
    (hfresh : ∀ i ∈ R₁, ∃ j, i = Sum.inr j)
    (hr : IsLabeledRefinerWithRemainder r k p₁ R₁
      (X.map Function.Embedding.inl) Y₁ H₁)
    (hc : HasRefinementParticipation C R₁ (X.map Function.Embedding.inl) Y₁ H₁)
    (hs : ∀ i ∈ X.map Function.Embedding.inl ∪ R₁, p₁ i ∈ S.powersetCard r)
    (hZS : Z ⊆ S)
    (hd : ∀ v : Finset α, v.card = r - 1 → (labeledSubsetDegree p₁ R₁ v : ℝ) ≤ a)
    (hfamily : ∀ v : Finset α, v.card = r - 1 →
      (refinementSubsetDegree p₁ H₁ v : ℝ) ≤ a)
    (t : BoundedRefinement r k C B p₁ Y₁ Z b)
    (hM : HasSupportMultiplicity p₁ R₁ M)
    (hN : HasSupportMultiplicity t.support t.reserve N) :
    let t' := t.prepend p₁ R₁ Y₁ H₁ hp hfresh hr hc hs hZS hd hfamily
    HasSupportMultiplicity t'.support t'.reserve (M + N) := by
  let e := flattenExtension ι m t.m
  have h := (hM.map_labels t.support Function.Embedding.inl t.old_support).union hN
  exact h.map_labels (t.support ∘ e.symm) e.toEmbedding (fun i => by simp)

/-- One extra logarithmic factor bounds the number of nested halving stages. -/
lemma refinement_multiplicity_budget_step (M : ℕ → ℕ) (hM : Monotone M)
    {s z : ℕ} (hs : 2 ≤ s) (hz : z ≤ s / 2) :
    M s + M z * (Nat.log 2 z + 1) ≤ M s * (Nat.log 2 s + 1) := by
  have hzle : z ≤ s := hz.trans (Nat.div_le_self _ _)
  have hlog : Nat.log 2 z + 1 ≤ Nat.log 2 s := by
    have hh := Nat.log_mono_right (b := 2) hz
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hs]
    omega
  calc
    _ ≤ M s + M s * (Nat.log 2 z + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (hM hzle)) _
    _ = M s * ((Nat.log 2 z + 1) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1)

/-- Dense iteration retains an explicit multiplicity budget as well as the
linear codegree budget. -/
theorem exists_dense_bounded_refinement_with_multiplicity
    {r k C μ n₀ : ℕ} {A : ℝ} {M : ℕ → ℕ}
    (hr : 0 < r) (hA : 0 ≤ A) (hn₀ : 2 ≤ n₀) (hM : Monotone M)
    (hstep : WeakRefinementStepWithMultiplicity r k C μ n₀ M
      (fun n => μ * n) (fun n => A * n)) :
    ∀ s : ℕ, ∀ (α ι : Type) [Finite α] [DecidableEq α] [Finite ι] [DecidableEq ι],
      ∀ (p : ι → Finset α) (X : Finset ι) (S : Finset α), S.card = s →
      (∀ i ∈ X, p i ∈ S.powersetCard r) →
      (∀ e, (X.filter (p · = e)).card ≤ μ) →
      ∃ t : BoundedRefinement r k C (n₀.choose r * μ) p X S (2 * A * s),
        HasSupportMultiplicity t.support t.reserve (M s * (Nat.log 2 s + 1)) := by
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
      refine ⟨BoundedRefinement.identity r k C _ p X S _
        (by positivity) hs hc, ?_⟩
      intro e
      apply (card_filter_le _ _).trans
      change 0 ≤ _
      exact Nat.zero_le _
    · have hd : ∀ t, t.card = r - 1 →
          (labeledSubsetDegree p X t : ℝ) ≤ (μ : ℝ) * S.card := by
        intro t ht
        have h := labeled_codegree_le_multiplicity r μ hr p X S hs hμ t ht
        exact_mod_cast h.trans_eq (Nat.mul_comm _ _)
      obtain ⟨m, p₁, R, Y, H, Z, h, hmult⟩ := hstep α ι p X S S (by omega)
        Subset.rfl (by omega) (fun i hi => by
          obtain ⟨ha, hc⟩ := mem_powersetCard.mp (hs i hi)
          exact ⟨hc, ha⟩) hμ hd
      have hZlt : Z.card < s := by
        have hz := h.remainder_small
        omega
      have hY : ∀ i ∈ Y, p₁ i ∈ Z.powersetCard r := fun i hi =>
        mem_powersetCard.mpr ⟨h.remainder_support i hi,
          h.uniform i (h.refiner.remainder_subset hi)⟩
      obtain ⟨t, ht⟩ := ih Z.card hZlt α (ι ⊕ Fin m) p₁ Y Z rfl hY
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
      refine ⟨t'.enlarge hbudget, ?_⟩
      have hmult' := BoundedRefinement.prepend_multiplicity p₁ R Y H h.roots h.new_labels
        h.refiner h.participation hh h.remainder_pool h.reserve_degree h.family_degree t hmult ht
      apply hmult'.mono_bound
      rw [← hS]
      exact refinement_multiplicity_budget_step M hM (by omega) h.remainder_small

end ExistenceOfDesigns.Uniform
