/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledComplement
public import ExistenceOfDesigns.UniformFiniteLabeledNormalize
public import ExistenceOfDesigns.UniformFiniteAbsorberExistence

/-! # Finite absorbers for divisible labeled uniform hypergraphs -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype α]

omit [Fintype α] in
/-- Parallel input edges can be absorbed while retaining their distinct labels. -/
theorem exists_finite_labeled_absorber [Finite α] (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (p : ι → Finset α) (X : Finset ι) (hp : ∀ i ∈ X, (p i).card = r)
    (hdiv : IsLabeledDivisible r k p X) :
    ∃ N m : ℕ, ∃ p' : (ι ⊕ Fin m) → Finset (α ⊕ Fin N), ∃ A,
      IsRootedLabeledAbsorber r k p X N m p' A := by
  let := Fintype.ofFinite α
  classical
  let ν := Σ _i : X, Fin (k-r)
  let β := α ⊕ ν
  let G : Finset (Finset β) := univ.biUnion (privateComplementGraph r k p X)
  have hGfresh : ∀ e ∈ G, ∃ v, Sum.inr v ∈ e := by
    intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    exact privateComplementGraph_fresh hp i e hei
  have hGuni : Pseudorandom.IsUniform G r := by
    intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    rw [privateComplementGraph_eq] at hei
    exact (mem_powersetCard.mp (mem_erase.mp hei).2).2
  have hGdiv : IsDivisible r k G := privateComplement_divisible hrk p X hp hdiv
  obtain ⟨M, A, hA⟩ := exists_finite_absorber r k hr hrk G hGuni hGdiv
  let β' := β ⊕ Fin M
  let : DecidableEq β' := inferInstance
  let : DecidableEq (Finset β') := inferInstance
  let : DecidableEq (ι ⊕ Finset β') := inferInstance
  let j : β ↪ β' := Function.Embedding.inl
  let p₀ : ι → Finset β := fun i => (p i).map Function.Embedding.inl
  let p₁ : ι → Finset β' := fun i => (p₀ i).map j
  let q₀ := extendedEdgeSupport p₀
  let q₁ := extendedEdgeSupport p₁
  let E : Finset (ι ⊕ Finset β') :=
    (A ∪ G.map (mapEmbedding j).toEmbedding).map Function.Embedding.inr
  obtain ⟨HO, hHO⟩ := hA.off
  obtain ⟨HI, hHI⟩ := hA.on
  have hoff : ∃ H, IsLabeledCliqueDecomposition r k q₁ E H := by
    exact ⟨_, hHI.toLabeled.map_labels q₁ Function.Embedding.inr (fun _ => rfl)⟩
  have hAoff := hHO.toLabeled.map_labels q₁ Function.Embedding.inr (fun _ => rfl)
  obtain ⟨HC, hHC⟩ := privateComplement_decomposition hrk p X hp
  let lab : (ι ⊕ Finset β) ↪ (ι ⊕ Finset β') :=
    Function.Embedding.sumMap (Function.Embedding.refl ι) (mapEmbedding j).toEmbedding
  have hlab : ∀ a : ι ⊕ Finset β, q₁ (lab a) = (q₀ a).map j := by
    intro a
    cases a <;> rfl
  have hC := (hHC.map_vertices j).map_labels q₁ lab hlab
  have hXmap : (X.map (Function.Embedding.inl : ι ↪ ι ⊕ Finset β)).map lab =
      X.map Function.Embedding.inl := by rw [map_map]; rfl
  have hGmap : (G.map (Function.Embedding.inr : Finset β ↪ ι ⊕ Finset β)).map lab =
      (G.map (mapEmbedding j).toEmbedding).map Function.Embedding.inr := by
    rw [map_map, map_map]
    rfl
  change IsLabeledCliqueDecomposition r k q₁
    ((X.map Function.Embedding.inl ∪ G.map Function.Embedding.inr).map lab) _ at hC
  rw [map_union, hXmap, hGmap] at hC
  have hAG : Disjoint A (G.map (mapEmbedding j).toEmbedding) :=
    fresh_graph_disjoint_old A G hA.fresh
  have hdisj : Disjoint
      (X.map Function.Embedding.inl ∪
        (G.map (mapEmbedding j).toEmbedding).map Function.Embedding.inr)
      (A.map (Function.Embedding.inr : Finset β' ↪ ι ⊕ Finset β')) := by
    apply disjoint_union_left.mpr
    constructor
    · apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨e, he, heq⟩ := mem_map.mp hb
      cases heq
    · exact (disjoint_map (f := Function.Embedding.inr)).mpr hAG.symm
  have hon : ∃ H, IsLabeledCliqueDecomposition r k q₁
      (E ∪ X.map Function.Embedding.inl) H := by
    have h := hC.union hAoff hdisj
    have heq : (X.map Function.Embedding.inl ∪
        (G.map (mapEmbedding j).toEmbedding).map Function.Embedding.inr) ∪
          A.map Function.Embedding.inr = E ∪ X.map Function.Embedding.inl := by
      dsimp [E]
      rw [map_union]
      ac_rfl
    rw [heq] at h
    exact ⟨_, h⟩
  let flat : β' ↪ α ⊕ (ν ⊕ Fin M) := (Equiv.sumAssoc α ν (Fin M)).toEmbedding
  let q : (ι ⊕ Finset β') → Finset (α ⊕ (ν ⊕ Fin M)) := fun a => (q₁ a).map flat
  apply normalize_rooted_labeled_absorber r k p X q E
  · intro i
    change ((p i).map Function.Embedding.inl |>.map j).map flat = _
    rw [map_map, map_map]
    rfl
  · intro a ha
    obtain ⟨e, he, rfl⟩ := mem_map.mp ha
    exact ⟨e, rfl⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := mem_map.mp ha
    change ∃ v, Sum.inr v ∈ e.map flat
    rcases mem_union.mp he with he | he
    · obtain ⟨v, hv⟩ := hA.fresh e he
      exact ⟨Sum.inr v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
    · obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
      obtain ⟨v, hv⟩ := hGfresh e₀ he₀
      refine ⟨Sum.inl v, mem_map.mpr ⟨Sum.inl (Sum.inr v), ?_, rfl⟩⟩
      exact mem_map.mpr ⟨Sum.inr v, hv, rfl⟩
  · obtain ⟨H, hH⟩ := hoff
    refine ⟨H, ?_⟩
    convert hH.map_vertices flat using 1
  · obtain ⟨H, hH⟩ := hon
    refine ⟨H, ?_⟩
    convert hH.map_vertices flat using 1

end ExistenceOfDesigns.Uniform
