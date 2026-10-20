/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerSimpleReduction
public import ExistenceOfDesigns.UniformRefinerRefinedConversion
public import ExistenceOfDesigns.UniformRefinerEmbeddingExistence
public import ExistenceOfDesigns.UniformOmniAbsorberExistence

/-! # The quantitative placement obligation for removing parallel labels -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- Refiners with bounded pieces and arbitrarily small codegrees of both their
reserve and their family of vertex supports. -/
def HasRefinedSparseRefiners (r k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard r →
      HasCodegreeBound r X (ρ * n) →
      ∃ R : Finset (Finset (Fin n)), ∃ H : Finset (Finset (Finset (Fin n))),
        IsRefiner r k R X H ∧ Pseudorandom.IsUniform (X ∪ R) r ∧
        (∀ Q ∈ H, (Q.biUnion id).card ≤ C) ∧ HasCodegreeBound r R (δ * n) ∧
        (∀ s, s.card = r - 1 → ((H.filter (fun Q => s ⊆ Q.biUnion id)).card : ℝ) ≤ δ * n) ∧
        (∀ e, Pseudorandom.degree H e ≤ C)

theorem HasSparseLabeledRefiners.toRefinedSimple {r k : ℕ} (hrk : r ≤ k)
    (h : HasSparseLabeledRefiners r k)
    (hembed : ∀ C N, 0 < C → 0 < N → HasSparseRefinerEmbeddings r C N) :
    HasRefinedSparseRefiners r k := by
  classical
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, M, hN, hfake⟩ := exists_positive_fake_edge_refined_conversion_constants r k hrk
  obtain ⟨K, hK, γ, hγ, hembed⟩ := hembed (C + 1) N (by omega) hN
  refine ⟨(C + 1) * (r + N), ?_⟩
  intro δ hδ
  let η : ℝ := min (γ / 4) (δ / (4 * ((K : ℝ) + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηγ : η ≤ γ / 4 := min_le_left _ _
  have hηδ : η ≤ δ / (4 * ((K : ℝ) + 1)) := min_le_right _ _
  obtain ⟨ρ, hρ, href⟩ := hC η hη
  refine ⟨ρ, hρ, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [href, hembed, hlim.eventually_ge_atTop (1 / η)] with n hnref hnembed hnη
  intro X hX hXdegree
  obtain ⟨m, p, R, H, hp, hR, hunif, hcard, hpart, hdegree, hfamily⟩ := hnref X hX hXdegree
  let D := ⌊η * n⌋₊ + 1
  have hD : 0 < D := by dsimp [D]; omega
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hηn : 1 ≤ η * n := by
    have hh := (div_le_iff₀ hη).mp hnη
    nlinarith
  have hDup : (D : ℝ) ≤ 2 * η * n := by
    have hh := Nat.floor_le (show 0 ≤ η * n by positivity)
    dsimp [D]
    push_cast
    linarith
  have hDγ : (D : ℝ) ≤ γ * n := by
    have hh := mul_le_mul_of_nonneg_right hηγ hnnonneg
    nlinarith
  have hDdegree : ∀ s, s.card = r - 1 →
      labeledSubsetDegree p (X.map Function.Embedding.inl ∪ R) s ≤ D := by
    intro s hs
    exact (Nat.le_floor (hdegree s hs)).trans (Nat.le_succ _)
  have hDfamily : ∀ s, s.card = r - 1 → refinementSubsetDegree p H s ≤ D := by
    intro s hs
    exact (Nat.le_floor (hfamily s hs)).trans (Nat.le_succ _)
  obtain ⟨fresh, root, hfresh, havoid, hprivate, hload, hproot, htroot, hsize, hrootload⟩ :=
    hnembed (Finset (Fin n) ⊕ Fin m) p R (X.map Function.Embedding.inl) H D
      hD hDγ hR.disjoint hunif hR.subset (fun Q hQ => (hcard Q hQ).trans (Nat.le_succ C))
      (fun i => (hpart i).trans (Nat.le_succ C)) hR.reserve_mem_piece hDdegree hDfamily
  have hinj : Set.InjOn p
      (X.map (Function.Embedding.inl : Finset (Fin n) ↪ Finset (Fin n) ⊕ Fin m)) := by
    intro i hi j hj hij
    obtain ⟨e, _, rfl⟩ := mem_map.mp hi
    obtain ⟨f, _, rfl⟩ := mem_map.mp hj
    change p (Sum.inl e) = p (Sum.inl f) at hij
    rw [hp, hp] at hij
    exact congrArg Sum.inl hij
  obtain ⟨R', H', href', hunif', _, _, hsize', hdegree', hfamily', _, hpart'⟩ :=
    hfake (Fin n) (Finset (Fin n) ⊕ Fin m) p R (X.map Function.Embedding.inl) H
      fresh root ((C + 1) * (r + N)) C (K * D : ℕ) (K * D : ℕ) hR hpart hunif hinj
      hfresh havoid hprivate (fun s hs => Nat.cast_le.mpr (hload s hs))
      hproot htroot hsize (fun s hs => Nat.cast_le.mpr (hrootload s hs))
  have himage : (X.map Function.Embedding.inl).image p = X := by
    rw [map_eq_image, image_image]
    simp only [Function.comp_def, Function.Embedding.inl_apply, hp, image_id']
  rw [himage] at href' hunif'
  have hbudget : ((K * D : ℕ) : ℝ) ≤ δ * n := by
    have hh := (le_div_iff₀ (show 0 < 4 * ((K : ℝ) + 1) by positivity)).mp hηδ
    have h1 := mul_le_mul_of_nonneg_right hh hnnonneg
    have h2 := mul_le_mul_of_nonneg_left hDup (Nat.cast_nonneg K)
    push_cast
    nlinarith [mul_nonneg hη.le hnnonneg]
  refine ⟨R', H', href', hunif', hsize', hdegree'.mono_bound hbudget,
    (fun s hs => (hfamily' s hs).trans hbudget), ?_⟩
  intro e
  exact (hpart' e).trans (by nlinarith)

/-- Arbitrary-uniformity simple refiners retain bounded edge participation. -/
theorem has_refined_sparse_refiners (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k) :
    HasRefinedSparseRefiners r k :=
  (has_sparse_labeled_refiners r k (by omega) hrk).toRefinedSimple hrk.le
    (fun C N hC hN => has_sparse_refiner_embeddings r C N hr hC hN)

end ExistenceOfDesigns.Uniform
