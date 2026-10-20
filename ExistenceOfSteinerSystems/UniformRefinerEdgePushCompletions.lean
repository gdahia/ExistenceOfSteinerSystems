/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerEdgePushGlobalPool
public import ExistenceOfSteinerSystems.UniformPartialCliquePoolFractionDense

/-! # Bounded-incidence clique completions for arbitrary bounded multiplicity -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter
universe u v

theorem exists_edgePush_pool_completion_fraction_constants (r k μ b : ℕ) (hb : 0 < b)
    (hr : 0 < r) (hk : r < k) :
    ∃ q K : ℕ, 0 < q ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type u) [DecidableEq α] (ι : Type v) [DecidableEq ι]
        (V : Finset α) (X : Finset ι) (p : ι → Finset α) (U : Finset α) (D : ℕ),
        V.card = n → U ⊆ V → n ≤ b * U.card → 0 < D →
        (∀ i ∈ X, p i ⊆ V) → (∀ i ∈ X, (p i).card = r) →
        HasSupportMultiplicity p X μ →
        (∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D) →
        ∃ S : ι → Finset α,
          (∀ i ∈ X, (S i).card = k ∧ p i ⊆ S i ∧ S i ⊆ p i ∪ U) ∧
          (∀ s, s.card = r - 1 → (X.filter (fun i => s ⊆ S i)).card ≤ K * D) ∧
          (∀ s, s.card = r → (X.filter (fun i => s ⊆ S i)).card ≤ μ + q) := by
  obtain ⟨q, K, hq, hK, hembed⟩ := exists_dense_partialClique_pool_embedding_fraction_constants
    r r (k - r) hr (by omega) b hb ((μ : ℝ) + 1) (by positivity)
  refine ⟨q, 1 + q * K, hq, by positivity, ?_⟩
  filter_upwards [hembed, eventually_ge_atTop 1] with n hn hnpos
  intro α _ ι _ V X p U D hV hUV hU hD hpV hpr hmult hdegree
  let D' := min D ((μ + 1) * n)
  have hD' : 0 < D' := lt_min hD (by positivity)
  have hcap : (D' : ℝ) ≤ ((μ : ℝ) + 1) * n := by
    exact_mod_cast (min_le_right D ((μ + 1) * n))
  have hdeg' (s : Finset α) (hs : s.card = r - 1) :
      (X.filter (fun i => s ⊆ p i)).card ≤ D' := by
    apply le_min (hdegree s hs)
    have h := root_codegree_le_multiplicity_order V X p r μ hr hpV hpr hmult s hs
    rw [hV] at h
    exact h.trans (Nat.mul_le_mul_right n (Nat.le_succ μ))
  obtain ⟨fresh, hfresh, hoverlap, hpartial⟩ := hn α ι V X p U D' hV hUV hU hpV
    hD' hcap (fun i hi => by rw [hpr i hi]; exact ⟨Nat.sub_le _ _, le_rfl⟩) hdeg'
  let S := fun i => p i ∪ fresh i
  have hsize (i : ι) (hi : i ∈ X) : (S i).card = k := by
    rw [card_union_of_disjoint (hfresh i hi).2.1, hpr i hi, (hfresh i hi).2.2]
    omega
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨hsize i hi, subset_union_left, union_subset_union (Subset.refl _) (hfresh i hi).1⟩
  · intro s hs
    have h := completion_incidence_le r X p fresh (fun i hi => by rw [hsize i hi]; exact hk.le)
      q hoverlap s (by omega)
    have hp := (hpartial s hs).trans (Nat.mul_le_mul_left K (min_le_left _ _))
    have hd := hdegree s hs
    change (X.filter (fun i => s ⊆ p i)).card ≤ D at hd
    change (X.filter (fun i => s ⊆ S i)).card ≤ (1 + q * K) * D
    calc
      _ ≤ _ := h
      _ ≤ D + q * (K * D) := Nat.add_le_add hd (Nat.mul_le_mul_left q hp)
      _ = _ := by ring
  · intro s hs
    have h := completion_full_rank_incidence_le r X p fresh
      (fun i hi => by rw [hsize i hi]; exact hk.le) q hoverlap s hs
    have heq : X.filter (fun i => s ⊆ p i) = X.filter (fun i => p i = s) := by
      apply filter_congr
      intro i hi
      constructor
      · intro hsi
        exact (eq_of_subset_of_card_le hsi (by rw [hpr i hi, hs])).symm
      · intro heq
        rw [heq]
    exact h.trans (Nat.add_le_add_right (by rw [heq]; exact hmult s) q)

/-- The one-third-pool specialization. -/
theorem exists_edgePush_pool_completion_constants (r k μ : ℕ)
    (hr : 0 < r) (hk : r < k) :
    ∃ q K : ℕ, 0 < q ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type u) [DecidableEq α] (ι : Type v) [DecidableEq ι]
        (V : Finset α) (X : Finset ι) (p : ι → Finset α) (U : Finset α) (D : ℕ),
        V.card = n → U ⊆ V → n ≤ 3 * U.card → 0 < D →
        (∀ i ∈ X, p i ⊆ V) → (∀ i ∈ X, (p i).card = r) →
        HasSupportMultiplicity p X μ →
        (∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D) →
        ∃ S : ι → Finset α,
          (∀ i ∈ X, (S i).card = k ∧ p i ⊆ S i ∧ S i ⊆ p i ∪ U) ∧
          (∀ s, s.card = r - 1 → (X.filter (fun i => s ⊆ S i)).card ≤ K * D) ∧
          (∀ s, s.card = r → (X.filter (fun i => s ⊆ S i)).card ≤ μ + q) :=
  exists_edgePush_pool_completion_fraction_constants r k μ 3 (by norm_num) hr hk

end SteinerSystems.Uniform
