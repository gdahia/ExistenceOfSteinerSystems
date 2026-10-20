/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformSteinerSystem
public import ExistenceOfSteinerSystems.UniformMultiplicityLayers

/-! # Designs with prescribed edge multiplicities -/

@[expose] public section
namespace Hypergraph

/-- A simple block design: each `r`-set of vertices lies in exactly `ℓ` distinct
blocks, and every block has size `k`. -/
def IsDesign {α : Type*} (H : Hypergraph α) (r k ℓ : ℕ) : Prop :=
  (∀ e ∈ E(H), e.ncard = k) ∧
    ∀ s : Finset α, (s : Set α) ⊆ V(H) → s.card = r →
      {e : Set α | e ∈ E(H) ∧ (s : Set α) ⊆ e}.ncard = ℓ

end Hypergraph

namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- A finite family of distinct `k`-blocks realizes the prescribed multiplicity
at each `r`-edge of the ambient vertex set. -/
structure IsMultiplicityDecomposition (r k : ℕ) (V : Finset α)
    (m : Finset α → ℕ) (B : Finset (Finset α)) : Prop where
  blocks : B ⊆ V.powersetCard k
  degree : ∀ e ∈ V.powersetCard r, subsetDegree B e = m e

lemma blockHypergraph_incidence_ncard (B : Finset (Finset α)) (s : Finset α) :
    {e : Set α | e ∈ (blockHypergraph B).edgeSet ∧ (s : Set α) ⊆ e}.ncard = subsetDegree B s := by
  classical
  have heq : {e : Set α | e ∈ (blockHypergraph B).edgeSet ∧ (s : Set α) ⊆ e} =
      (fun b : Finset α => (b : Set α)) '' (↑(B.filter (s ⊆ ·)) : Set (Finset α)) := by
    ext e
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hsb⟩
      exact ⟨b, mem_filter.mpr ⟨hb, hsb⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨hb, hsb⟩ := mem_filter.mp hb
      exact ⟨⟨b, hb, rfl⟩, hsb⟩
  rw [heq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  rfl

/-- A complete finite multiplicity decomposition produces a design on all
ambient vertices. Distinctness is retained by the finite block family. -/
theorem IsMultiplicityDecomposition.isDesign [Fintype α] {r k ℓ : ℕ}
    {B : Finset (Finset α)}
    (h : IsMultiplicityDecomposition r k univ (fun _ => ℓ) B) :
    (blockHypergraph B).IsDesign r k ℓ := by
  constructor
  · rintro e ⟨b, hb, rfl⟩
    simpa using (mem_powersetCard.mp (h.blocks hb)).2
  · intro s _ hs
    rw [blockHypergraph_incidence_ncard]
    exact h.degree s (mem_powersetCard.mpr ⟨subset_univ _, hs⟩)

/-- Exact finite incidence equations are sufficient for a hypergraph design. -/
theorem exists_design_of_block_degrees [Fintype α] (r k ℓ : ℕ)
    (B : Finset (Finset α)) (hB : B ⊆ univ.powersetCard k)
    (hdegree : ∀ e ∈ univ.powersetCard r, subsetDegree B e = ℓ) :
    ∃ H : Hypergraph α, H.vertexSet = Set.univ ∧ H.IsDesign r k ℓ :=
  ⟨blockHypergraph B, rfl, (IsMultiplicityDecomposition.mk hB hdegree).isDesign⟩

end SteinerSystems.Uniform
