/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformTransversalPolynomials
public import ExistenceOfSteinerSystems.UniformDecomposition

/-!
# Polynomial transversal decompositions

Prescribing the highest coefficient of a polynomial of degree at most `r`
gives a decomposition of all transversal `r`-edges into full transversal
blocks. Interpolation supplies the unique block through each edge.
-/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]

/-- All `r`-sets choosing at most one vertex from each part. -/
def transversalEdges (r : ℕ) : Finset (Finset (ι × F)) :=
  (univ.powersetCard r).filter (fun e => Set.InjOn Prod.fst (e : Set (ι × F)))

/-- Polynomial graphs with one fixed highest coefficient. -/
noncomputable def transversalBlocks (r : ℕ) (x : ι → F) (c : F) :
    Finset (Finset (ι × F)) := univ.image (transversalBlock r x c)

lemma transversalBlock_edges_subset (r : ℕ) (x : ι → F) (c : F) (a : Fin r → F) :
    (transversalBlock r x c a).powersetCard r ⊆
      (transversalEdges r : Finset (Finset (ι × F))) := by
  intro e he
  obtain ⟨hesub, hecard⟩ := mem_powersetCard.mp he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hecard⟩,
    (transversalBlock_part_injective r x c a).mono hesub⟩

lemma transversalBlocks_unique_cover (r : ℕ) (hr : 0 < r) (x : ι ↪ F) (c : F)
    {e : Finset (ι × F)} (he : e ∈ transversalEdges r) :
    ∃! b, b ∈ transversalBlocks r x c ∧ e ⊆ b := by
  obtain ⟨he, hinj⟩ := mem_filter.mp he
  have hx : Set.InjOn (fun v : ι × F => x v.1) e := by
    intro u hu v hv huv
    exact hinj hu hv (x.injective huv)
  obtain ⟨a, ha, huniq⟩ := existsUnique_transversal_interpolation hr e
    (mem_powersetCard.mp he).2 (fun v => x v.1) hx Prod.snd c
  refine ⟨transversalBlock r x c a, ⟨mem_image.mpr ⟨a, mem_univ _, rfl⟩, ?_⟩, ?_⟩
  · intro v hv
    exact (mem_transversalBlock r x c a v).mpr (ha v hv).symm
  · rintro b ⟨hb, heb⟩
    obtain ⟨a', _, rfl⟩ := mem_image.mp hb
    have heq : a' = a := huniq a' (fun v hv =>
      ((mem_transversalBlock r x c a' v).mp (heb hv)).symm)
    rw [heq]

/-- Polynomial interpolation gives a transversal decomposition in every
positive uniformity. -/
theorem transversalBlocks_decompose (r : ℕ) (hr : 0 < r) (x : ι ↪ F) (c : F) :
    IsDecomposition r (Fintype.card ι) (transversalEdges r) (transversalBlocks r x c) := by
  apply IsDecomposition.of_unique_cover
  · intro e he
    exact (mem_powersetCard.mp (mem_filter.mp he).1).2
  · intro b hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp hb
    exact transversalBlock_card r x c a
  · intro b hb
    obtain ⟨a, _, rfl⟩ := mem_image.mp hb
    exact transversalBlock_edges_subset r x c a
  · exact fun _ he => transversalBlocks_unique_cover r hr x c he

end SteinerSystems.Uniform
