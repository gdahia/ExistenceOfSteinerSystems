/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Asymptotics
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multigraph
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.FakeEdge.Embedding
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.FakeEdge.Relabeling
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# From sparse labeled refiners to sparse simple refiners

The fake-edge template has at most `k ^ 4` fresh vertices and at most `k ^ 5` edges. The greedy
embedding budgets at an explicit relative degree then give all bounds of a sparse pair refiner
at the same order.

## Main definitions

* `HasSparseLabeledPairRefinersAt`: the quantitative output of a refinement with parallel labeled
  edges at a fixed order.

## Main statements

* `HasSparseLabeledPairRefinersAt.toSimple`: private fake-edge replacement turns sparse labeled
  refiners of relative degree `δ / (2 ^ 10 * (C + 1) * (k ^ 4 + 3) * (k ^ 5 + 1))` into sparse
  pair refiners of relative degree `δ`, once `16 * (C + 1) * (k ^ 4 + 3) * (k ^ 5 + 8) ≤ δ * n`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- At order `n`, every graph of maximum degree at most `ρ * n` has a refiner with parallel
labeled edges whose pieces and label participations are at most `C`, with maximum degree at
most `δ * n` and with at most `δ * n ^ 2` reserve labels and pieces. -/
@[expose] def HasSparseLabeledPairRefinersAt (k C : ℕ) (ρ δ : ℝ) (n : ℕ) : Prop :=
  ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard 2 →
    (∀ v, (Pseudorandom.degree X v : ℝ) ≤ ρ * n) →
    ∃ m : ℕ, ∃ p : Finset (Fin n) ⊕ Fin m → Finset (Fin n),
    ∃ R : Finset (Finset (Fin n) ⊕ Fin m),
    ∃ H : Finset (Finset (Finset (Fin n) ⊕ Fin m)),
      (∀ e, p (Sum.inl e) = e) ∧
      IsLabeledPairRefiner k p R (X.map Function.Embedding.inl) H ∧
      (∀ i ∈ X.map Function.Embedding.inl ∪ R, (p i).card = 2) ∧
      (∀ Q ∈ H, Q.card ≤ C) ∧
      (∀ i ∈ X.map Function.Embedding.inl ∪ R, (H.filter (i ∈ ·)).card ≤ C) ∧
      (∀ v, (labeledPairDegree p (X.map Function.Embedding.inl ∪ R) v : ℝ) ≤ δ * n) ∧
      (R.card : ℝ) ≤ δ * (n : ℝ) ^ 2 ∧ (H.card : ℝ) ≤ δ * (n : ℝ) ^ 2

private lemma image_original_labels {α β : Type*} [DecidableEq α] (X : Finset (Finset α))
    (p : Finset α ⊕ β → Finset α)
    (hp : ∀ e, p (Sum.inl e) = e) :
    (X.map Function.Embedding.inl).image p = X := by
  classical
  rw [map_eq_image, image_image]
  simp only [Function.comp_def, Function.Embedding.inl_apply, hp, image_id']

/-- Private fake-edge replacement turns sparse labeled refiners into sparse pair refiners at the
same order. -/
theorem HasSparseLabeledPairRefinersAt.toSimple {k C C' n : ℕ} {ρ δ : ℝ} (hk : 3 ≤ k)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (h : HasSparseLabeledPairRefinersAt k C ρ
      (δ / (2 ^ 10 * (C + 1) * (k ^ 4 + 3) * (k ^ 5 + 1))) n)
    (hC' : C * (k ^ 4 + 2) ≤ C') (hn : 16 * (C + 1) * (k ^ 4 + 3) * (k ^ 5 + 8) ≤ δ * n) :
    HasSparsePairRefinersAt k C' ρ δ n := by
  classical
  obtain ⟨N, F, hF, hfresh, hsig, hN, hFcard⟩ := exists_positive_fake_edge_signature k hk
  let M := F.card
  have hNk : (N : ℝ) ≤ k ^ 4 := by exact_mod_cast hN
  have hMk : (M : ℝ) ≤ k ^ 5 := by exact_mod_cast hFcard
  have hC₁ : (0 : ℝ) < C + 1 := by positivity
  let η : ℝ := δ / (C + 1)
  have hη : 0 < η := by positivity
  have hηδ : η ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) C])
  have hCη : (C : ℝ) * η ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hC₁]
    nlinarith
  obtain ⟨T, Z, D, hT, hD, hTZ, hspace, hηbound⟩ := sparse_embedding_budgets 2 N M hη
    (hηδ.trans hδ₁) (n := n) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC₁]
      push_cast
      grw [hNk, hMk]
      linarith)
  have hk₄ : (0 : ℝ) ≤ k ^ 4 := by positivity
  have hk₅ : (0 : ℝ) ≤ k ^ 5 := by positivity
  have hδη : δ / (2 ^ 10 * (C + 1) * (k ^ 4 + 3) * (k ^ 5 + 1)) ≤
      η / (2 ^ 10 * ((2 : ℕ) + N + 1) * (M + 1)) := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hδ.le (by positivity)
    push_cast
    calc
      (C + 1 : ℝ) * (2 ^ 10 * (2 + N + 1) * (M + 1)) ≤
          (C + 1) * (2 ^ 10 * (k ^ 4 + 3) * (k ^ 5 + 1)) := by
        gcongr (C + 1 : ℝ) * (2 ^ 10 * ?_ * ?_) <;> linarith
      _ = _ := by ring
  have hδ' : δ / (2 ^ 10 * (C + 1) * (k ^ 4 + 3) * (k ^ 5 + 1)) ≤ δ := by
    apply div_le_self hδ.le
    calc
      (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) C]
  intro X hX hXdeg
  obtain ⟨m, p, R, H, hp, hR, hpairs, hpiece, hpart, hdeg, hRc, hHc⟩ := h X hX hXdeg
  have hdn : ∀ v, labeledPairDegree p (X.map Function.Embedding.inl ∪ R) v ≤ D :=
    fun v => hD _ ((hdeg v).trans (by gcongr))
  have hcount : 2 * M * R.card ≤ T * Z := by
    have hc : (R.card : ℝ) ≤ η / (2 ^ 10 * ((2 : ℕ) + N + 1) * (M + 1)) * n ^ 2 := by
      grw [hRc, hδη]
    have hm := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 * M by positivity)
    exact_mod_cast (show 2 * (M : ℝ) * R.card ≤ (T : ℝ) * Z by nlinarith)
  have hinj : Set.InjOn p (X.map (Function.Embedding.inl : Finset (Fin n) ↪ Finset (Fin n) ⊕
    Fin m)) := by
    intro i hi j hj hij
    obtain ⟨e, _, rfl⟩ := mem_map.mp hi
    obtain ⟨f, _, rfl⟩ := mem_map.mp hj
    simp only [Function.Embedding.inl_apply, hp] at hij
    exact congrArg Sum.inl hij
  obtain ⟨R', H', hR', hu, _, hR'deg, hsupport, hinc, hH'c⟩ :=
    labeled_refiner_replace_with_fake_edges k N F hF hfresh hsig n p R
      (X.map Function.Embedding.inl) H C T Z D hR hpairs hinj hpiece hpart hdn hT hcount hspace
  have himage := image_original_labels X p hp
  rw [himage] at hR' hu
  have hXbound (v : Fin n) : Pseudorandom.degree X v ≤ D := by
    rw [← himage]
    unfold Pseudorandom.degree
    rw [filter_image]
    exact card_image_le.trans ((card_le_card
      (filter_subset_filter _ (subset_union_left : X.map Function.Embedding.inl ⊆
        X.map Function.Embedding.inl ∪ R))).trans (hdn v))
  have hηn : ((D + T + M + M * D : ℕ) : ℝ) ≤ η * n := hηbound
  refine ⟨R', H', hR', hu, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    grw [hsupport Q hQ, ← hC', hN]
  · intro v
    have hd : Pseudorandom.degree (X ∪ R') v ≤ D + T + M + M * D := by
      have hsum := degree_union_le X R' v
      have hx := hXbound v
      have hr := hR'deg v
      change Pseudorandom.degree R' v ≤ T + M + M * D at hr
      omega
    exact (Nat.cast_le.mpr hd).trans (hηn.trans
      (mul_le_mul_of_nonneg_right hηδ (Nat.cast_nonneg n)))
  · intro v
    have hi : ((H'.filter (fun Q => v ∈ Q.biUnion id)).card : ℝ) ≤
        (C : ℝ) * (D + T + M + M * D : ℕ) := by exact_mod_cast hinc v
    have hmul := mul_le_mul_of_nonneg_left hηn (Nat.cast_nonneg C)
    have hfinal := mul_le_mul_of_nonneg_right hCη (Nat.cast_nonneg n)
    nlinarith
  · grw [hH'c, hHc, hδ']

end ExistenceOfSteinerSystems
