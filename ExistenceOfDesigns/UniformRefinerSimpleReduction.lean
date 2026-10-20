/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformSparseLabeledRefiners
public import ExistenceOfDesigns.UniformRefinerFakeEdgeConversion
public import ExistenceOfDesigns.UniformSparseAbsorberAsymptotics

/-! # The quantitative placement obligation for removing parallel labels -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- Private partial cliques replace all reserve labels, while the enlarged
supports of pieces retain a linear incidence bound. -/
def HasSparseRefinerEmbeddings (r C N : ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (p : ι → Finset (Fin n)) (R X : Finset ι) (H : Finset (Finset ι)) (D : ℕ),
      0 < D → (D : ℝ) ≤ γ * n →
      Disjoint R X →
      (∀ i ∈ X ∪ R, (p i).card = r) →
      (∀ Q ∈ H, Q ⊆ X ∪ R) →
      (∀ Q ∈ H, Q.card ≤ C) →
      (∀ i, Pseudorandom.degree H i ≤ C) →
      (∀ i ∈ R, ∃ Q ∈ H, i ∈ Q) →
      (∀ s, s.card = r - 1 → labeledSubsetDegree p (X ∪ R) s ≤ D) →
      (∀ s, s.card = r - 1 → refinementSubsetDegree p H s ≤ D) →
      ∃ fresh : ι → Finset (Fin n), ∃ root : Finset ι → Finset (Fin n),
        (∀ i ∈ R, (fresh i).card = N ∧ Disjoint (p i) (fresh i)) ∧
        (∀ i ∈ R, Disjoint (partialClique r (p i) (fresh i)) (X.image p)) ∧
        (R : Set ι).PairwiseDisjoint (fun i => partialClique r (p i) (fresh i)) ∧
        (∀ s, s.card = r - 1 →
          subsetDegree (R.biUnion (fun i => partialClique r (p i) (fresh i))) s ≤ K * D) ∧
        (∀ Q ∈ H, ∀ i ∈ Q, p i ⊆ root Q) ∧
        (∀ Q ∈ H, ∀ i ∈ Q, i ∈ R → fresh i ⊆ root Q) ∧
        (∀ Q ∈ H, (root Q).card ≤ C * (r + N)) ∧
        (∀ s, s.card = r - 1 → (H.filter (fun Q => s ⊆ root Q)).card ≤ K * D)

lemma IsLabeledRefiner.reserve_mem_piece {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {r k : ℕ} {p : ι → Finset α} {R X : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledRefiner r k p R X H) :
    ∀ i ∈ R, ∃ Q ∈ H, i ∈ Q := by
  obtain ⟨J, hJ, _, hcover⟩ := h.refine ∅ (empty_subset _) (by
    intro s hs
    simp [labeledSubsetDegree])
  rw [union_empty] at hcover
  intro i hi
  rw [← hcover] at hi
  obtain ⟨Q, hQ, hi⟩ := mem_biUnion.mp hi
  exact ⟨Q, hJ hQ, hi⟩

theorem HasSparseLabeledRefiners.toSimple {r k : ℕ} (hrk : r ≤ k)
    (h : HasSparseLabeledRefiners r k)
    (hembed : ∀ C N, 0 < C → 0 < N → HasSparseRefinerEmbeddings r C N) :
    HasSparseRefiners r k := by
  classical
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, M, hN, hfake⟩ := exists_positive_fake_edge_conversion_constants r k hrk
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
  obtain ⟨R', H', href', hunif', _, _, hsize', hdegree', hfamily', _⟩ :=
    hfake (Fin n) (Finset (Fin n) ⊕ Fin m) p R (X.map Function.Embedding.inl) H
      fresh root ((C + 1) * (r + N)) (K * D : ℕ) (K * D : ℕ) hR hunif hinj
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
  exact ⟨R', H', href', hunif', hsize', hdegree'.mono_bound hbudget,
    fun s hs => (hfamily' s hs).trans hbudget⟩

end ExistenceOfDesigns.Uniform
