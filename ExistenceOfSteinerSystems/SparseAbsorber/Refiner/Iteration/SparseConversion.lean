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

The fake-edge replacement constants are chosen before the order or label type.
The proved greedy embedding budgets then give all bounds in the sparse-refiner
interface needed for the existence theorem.

## Main definitions

* `HasSparseLabeledPairRefiners`: the quantitative output of a refinement with parallel labeled
  edges.

## Main statements

* `HasSparseLabeledPairRefiners.toSimple`: private fake-edge replacement turns sparse labeled
  refiners into sparse pair refiners.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Filter

/-- The remaining finite refinement construction may use parallel labeled
edges; this interface records its quantitative output. -/
@[expose] def HasSparseLabeledPairRefiners (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard 2 →
      (∀ v, (Pseudorandom.degree X v : ℝ) ≤ ρ*n) →
      ∃ m : ℕ, ∃ p : Finset (Fin n) ⊕ Fin m → Finset (Fin n),
      ∃ R : Finset (Finset (Fin n) ⊕ Fin m),
      ∃ H : Finset (Finset (Finset (Fin n) ⊕ Fin m)),
        (∀ e, p (Sum.inl e) = e) ∧
        IsLabeledPairRefiner k p R (X.map Function.Embedding.inl) H ∧
        (∀ i ∈ X.map Function.Embedding.inl ∪ R, (p i).card = 2) ∧
        (∀ Q ∈ H, Q.card ≤ C) ∧
        (∀ i ∈ X.map Function.Embedding.inl ∪ R, (H.filter (i ∈ ·)).card ≤ C) ∧
        (∀ v, (labeledPairDegree p (X.map Function.Embedding.inl ∪ R) v : ℝ) ≤ δ*n) ∧
        (R.card : ℝ) ≤ δ*(n : ℝ)^2 ∧ (H.card : ℝ) ≤ δ*(n : ℝ)^2

private lemma image_original_labels {α β : Type*} [DecidableEq α] (X : Finset (Finset α))
    (p : Finset α ⊕ β → Finset α)
    (hp : ∀ e, p (Sum.inl e) = e) :
    (X.map Function.Embedding.inl).image p = X := by
  classical
  rw [map_eq_image, image_image]
  simp only [Function.comp_def, Function.Embedding.inl_apply, hp, image_id']

/-- Private fake-edge replacement discharges every asymptotic conversion
condition from labeled to ordinary pair refiners. -/
theorem HasSparseLabeledPairRefiners.toSimple {k : ℕ} (hk : 3 ≤ k)
    (h : HasSparseLabeledPairRefiners k) : HasSparsePairRefiners k := by
  classical
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, F, hF, hfresh, hsig⟩ := exists_positive_fake_edge_signature k hk
  let M := F.card
  refine ⟨C*(N+2), ?_⟩
  intro ε hε
  let η : ℝ := ε / (C+1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηε : η ≤ ε := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  have hCη : (C : ℝ)*η ≤ ε := by
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨δ₀, hδ₀, hbudget⟩ := eventually_sparse_embedding_budgets 2 N M η hη
  let δ := min δ₀ ε
  have hδ : 0 < δ := lt_min hδ₀ hε
  obtain ⟨ρ, hρ, href⟩ := hC δ hδ
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [href, hbudget] with n href hbudget
  intro X hX hXdeg
  obtain ⟨m, p, R, H, hp, hR, hpairs, hpiece, hpart, hdeg, hRc, hHc⟩ := href X hX hXdeg
  obtain ⟨T, Z, D, hT, hD, hTZ, hspace, hηbound⟩ := hbudget
  have hδn : δ*(n : ℝ) ≤ δ₀*n :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
  have hdn : ∀ v, labeledPairDegree p (X.map Function.Embedding.inl ∪ R) v ≤ D :=
    fun v => hD _ ((hdeg v).trans hδn)
  have hcount : 2*M*R.card ≤ T*Z := by
    have hc := hRc.trans (mul_le_mul_of_nonneg_right (min_le_left δ₀ ε) (sq_nonneg (n : ℝ)))
    have hm := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2*M by positivity)
    exact_mod_cast (show 2*(M : ℝ)*R.card ≤ (T : ℝ)*Z by nlinarith)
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
  have hηn : ((D+T+M+M*D : ℕ) : ℝ) ≤ η*n := hηbound
  refine ⟨R', H', hR', hu, hsupport, ?_, ?_, ?_⟩
  · intro v
    have hd : Pseudorandom.degree (X ∪ R') v ≤ D+T+M+M*D := by
      have hsum := degree_union_le X R' v
      have hx := hXbound v
      have hr := hR'deg v
      change Pseudorandom.degree R' v ≤ T+M+M*D at hr
      omega
    exact (Nat.cast_le.mpr hd).trans (hηn.trans
      (mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg n)))
  · intro v
    have hi : ((H'.filter (fun Q => v ∈ Q.biUnion id)).card : ℝ) ≤
        (C : ℝ)*(D+T+M+M*D : ℕ) := by exact_mod_cast hinc v
    have hmul := mul_le_mul_of_nonneg_left hηn (Nat.cast_nonneg C)
    have hfinal := mul_le_mul_of_nonneg_right hCη (Nat.cast_nonneg n)
    nlinarith
  · exact (Nat.cast_le.mpr hH'c).trans (hHc.trans
      (mul_le_mul_of_nonneg_right (min_le_right δ₀ ε) (sq_nonneg (n : ℝ))))

end ExistenceOfSteinerSystems
