/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformFiniteAbsorber
public import ExistenceOfSteinerSystems.UniformIntegralDecomposition
public import ExistenceOfSteinerSystems.AbsorberEmbedding

/-! # Every divisible uniform hypergraph has a finite absorber

Add isolated vertices to meet the integral lattice theorem's size condition,
apply signed clique switching, and absorb the padding into the fresh summand.
-/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A divisible uniform hypergraph has an integer clique incidence vector. -/
lemma exists_integralCliqueIncidence (r k : ℕ) (hr : 0 < r) (hrk : r < k)
    (hn : k + r ≤ Fintype.card α) {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard r) (hdiv : IsDivisible r k L) :
    ∃ w, integralCliqueIncidence r k w = integerIndicator L := by
  obtain ⟨w, hw⟩ := exists_integral_clique_decomposition r k hr hrk hn hL hdiv
  refine ⟨w, ?_⟩
  ext e
  by_cases he : e.card = r
  · have h := hw e (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
    simpa [integralCliqueIncidence, integerIndicator, mem_powersetCard, he] using h
  · have heL : e ∉ L := fun h => he (mem_powersetCard.mp (hL h)).2
    simp [integralCliqueIncidence, integerIndicator, mem_powersetCard, he, heL]

/-- Expand an integral decomposition into signed clique occurrences. -/
theorem exists_signedCliquePresentation (r k : ℕ) (hr : 0 < r) (hrk : r < k)
    (hn : k + r ≤ Fintype.card α) {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard r) (hdiv : IsDivisible r k L) :
    Nonempty (SignedCliquePresentation r k L) := by
  obtain ⟨w, hw⟩ := exists_integralCliqueIncidence r k hr hrk hn hL hdiv
  exact exists_signedCliquePresentation_of_incidence r k w hw

/-- Finite absorbers exist for every divisible uniform hypergraph, without a lower
bound on the size of its original vertex set. -/
theorem exists_finite_absorber (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (L : Finset (Finset α)) (hL : Pseudorandom.IsUniform L r)
    (hdiv : IsDivisible r k L) :
    ∃ N : ℕ, ∃ A : Finset (Finset (α ⊕ Fin N)), IsRootedAbsorber r k L A := by
  classical
  obtain hlt | heq := lt_or_eq_of_le hrk
  swap
  · subst k
    refine ⟨0, ∅, ?_, ⟨∅, IsDecomposition.empty r r⟩, ?_⟩
    · simp
    · refine ⟨L.map (mapEmbedding Function.Embedding.inl).toEmbedding, ?_⟩
      simpa only [empty_union] using (IsDecomposition.self hL).map
        (Function.Embedding.inl : α ↪ α ⊕ Fin 0)
  let β := α ⊕ Fin (k + r)
  let i : α ↪ β := Function.Embedding.inl
  let L' := L.map (mapEmbedding i).toEmbedding
  have hL' : L' ⊆ (univ : Finset β).powersetCard r := by
    intro e he
    obtain ⟨e, heL, rfl⟩ := mem_map.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa using hL e heL⟩
  obtain ⟨S⟩ := exists_signedCliquePresentation r k hr hlt (α := β)
    (by simp [β, Fintype.card_sum]) hL' (hdiv.map i)
  obtain ⟨N, A, hfresh, ⟨BO, hBO⟩, ⟨BI, hBI⟩⟩ :=
    exists_finite_absorber_of_signedCliquePresentation r k hr hrk L'
      (fun e he => (mem_powersetCard.mp (hL' he)).2) S
  let flat := flattenExtension α (k + r) N
  let Aflat := A.map (mapEmbedding flat.toEmbedding).toEmbedding
  have hLflat : (L'.map (mapEmbedding Function.Embedding.inl).toEmbedding).map
      (mapEmbedding flat.toEmbedding).toEmbedding =
        L.map (mapEmbedding Function.Embedding.inl).toEmbedding := by
    ext e
    simp only [L', mem_map]
    constructor
    · rintro ⟨q, ⟨t, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, (flattenExtension_map_old α (k + r) N s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(s.map i).map Function.Embedding.inl,
        ⟨s.map i, ⟨s, hs, rfl⟩, rfl⟩, flattenExtension_map_old α (k + r) N s⟩
  refine ⟨k + r + N, Aflat, ?_, ⟨_, hBO.map flat.toEmbedding⟩, ?_⟩
  · intro q hq
    obtain ⟨q, hqA, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh q hqA
    obtain ⟨w, hw⟩ := flattenExtension_fresh α (k + r) N (Sum.inr v) (by simp)
    exact ⟨w, mem_map.mpr ⟨Sum.inr v, hv, hw⟩⟩
  · have h := hBI.map flat.toEmbedding
    rw [map_union, hLflat] at h
    exact ⟨_, h⟩

/-- Finite absorbers exist for every `0 < r ≤ k`. -/
theorem has_finite_absorbers (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k) : HasFiniteAbsorbers r k := by
  intro n L hL hdiv
  obtain ⟨N, A, hA⟩ := exists_finite_absorber r k hr hrk L
    (fun e he => (mem_powersetCard.mp (hL he)).2) hdiv
  exact ⟨N, A, hA⟩

end SteinerSystems.Uniform
