/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledComplement
public import ExistenceOfDesigns.UniformRefinerPacket

/-! # Positive fake edges for arbitrary uniformity

A common multiple minus one private clique complements has the divisibility
signature of one positive edge. Every edge of the replacement meets new vertices.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma HasEdgeSignature.map [Finite α] {r k : ℕ}
    {e : Finset α} {F : Finset (Finset α)}
    (h : HasEdgeSignature r k e F) (f : α ↪ β) :
    HasEdgeSignature r k (e.map f) (F.map (mapEmbedding f).toEmbedding) := by
  classical
  let := Fintype.ofFinite α
  constructor
  intro s hs
  by_cases hsf : s ⊆ univ.map f
  · obtain ⟨t, _, rfl⟩ := subset_map_iff.mp hsf
    simpa only [card_map, subsetDegree_map, map_subset_map] using
      h.degree t (by simpa using hs)
  · have hse : ¬s ⊆ e.map f := fun hse =>
      hsf (hse.trans (map_subset_map.mpr (subset_univ _)))
    have hz : (F.map (mapEmbedding f).toEmbedding).filter (s ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro q hq hsq
      obtain ⟨q, _, rfl⟩ := mem_map.mp hq
      exact hsf (hsq.trans (map_subset_map.mpr (subset_univ _)))
    simp [subsetDegree, hz, hse, Nat.ModEq]

/-- The fixed root template can replace a positive edge without using any edge
entirely within the roots. Its size depends only on `r,k`. -/
theorem exists_positive_fake_edge_signature (r k : ℕ) (hrk : r ≤ k) :
    ∃ N : ℕ, ∃ F : Finset (Finset (Fin r ⊕ Fin N)),
      Pseudorandom.IsUniform F r ∧
      (∀ e ∈ F, ∃ v, Sum.inr v ∈ e) ∧
      HasEdgeSignature r k ((univ : Finset (Fin r)).map Function.Embedding.inl) F := by
  classical
  let M := multiplicityPacketSize r k
  let m := M - 1
  let X : Finset (Fin m) := univ
  let p : Fin m → Finset (Fin r) := fun _ => univ
  let ν := Σ _i : X, Fin (k - r)
  let β := Fin r ⊕ ν
  let G : Finset (Finset β) := univ.biUnion (privateComplementGraph r k p X)
  let e : Finset β := (univ : Finset (Fin r)).map Function.Embedding.inl
  have hp : ∀ i ∈ X, (p i).card = r := by simp [p]
  have hGuni : Pseudorandom.IsUniform G r := by
    intro q hq
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
    rw [privateComplementGraph_eq] at hi
    exact (mem_powersetCard.mp (mem_erase.mp hi).2).2
  have hGfresh : ∀ q ∈ G, ∃ v, Sum.inr v ∈ q := by
    intro q hq
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
    exact privateComplementGraph_fresh hp i q hi
  have hsig : HasEdgeSignature r k e G := by
    constructor
    intro s hs
    let q : Fin m ⊕ Finset β → Finset β :=
      extendedEdgeSupport (fun i => (p i).map Function.Embedding.inl)
    obtain ⟨H, hH⟩ := privateComplement_decomposition hrk p X hp
    have hd := hH.divisible s hs
    have hdis : Disjoint
        (X.map (Function.Embedding.inl : Fin m ↪ Fin m ⊕ Finset β))
        (G.map Function.Embedding.inr) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      obtain ⟨t, _, ht⟩ := mem_map.mp hb
      cases ht
    change (k - s.card).choose (r - s.card) ∣
      labeledSubsetDegree q (X.map Function.Embedding.inl ∪
        G.map Function.Embedding.inr) s at hd
    rw [labeledSubsetDegree_union q hdis,
      labeledSubsetDegree_map_preserving_support (fun _ : Fin m => e) q
        Function.Embedding.inl (fun _ => rfl),
      labeledSubsetDegree_map_preserving_support id q
        Function.Embedding.inr (fun _ => rfl)] at hd
    have hcount : labeledSubsetDegree (fun _ : Fin m => e) X s =
        m * (if s ⊆ e then 1 else 0) := by
      by_cases hse : s ⊆ e <;> simp [labeledSubsetDegree, X, hse]
    rw [hcount] at hd
    change (k - s.card).choose (r - s.card) ∣
      m * (if s ⊆ e then 1 else 0) + subsetDegree G s at hd
    have hM : (k - s.card).choose (r - s.card) ∣ M :=
      modulus_dvd_multiplicityPacketSize r k s.card hs
    have hMpos : 0 < M := multiplicityPacketSize_pos r k hrk
    have heq : m + 1 = M := by dsimp [m]; omega
    have hd' : (k - s.card).choose (r - s.card) ∣
        m * (if s ⊆ e then 1 else 0) + (if s ⊆ e then 1 else 0) := by
      have hmul := hM.trans (dvd_mul_right M (if s ⊆ e then 1 else 0))
      rw [← heq] at hmul
      simpa only [Nat.add_mul, Nat.one_mul] using hmul
    exact Nat.ModEq.add_left_cancel' _
      (hd.modEq_zero_nat.trans hd'.modEq_zero_nat.symm)
  let f : β ↪ Fin r ⊕ Fin (Fintype.card ν) :=
    Function.Embedding.sumMap (Function.Embedding.refl _) (Fintype.equivFin ν).toEmbedding
  have hemap : e.map f = (univ : Finset (Fin r)).map Function.Embedding.inl := by
    dsimp [e]
    rw [map_map]
    rfl
  refine ⟨Fintype.card ν, G.map (mapEmbedding f).toEmbedding, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨t, htG, rfl⟩ := mem_map.mp ht
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hGuni t htG
  · intro t ht
    obtain ⟨t, htG, rfl⟩ := mem_map.mp ht
    obtain ⟨v, hv⟩ := hGfresh t htG
    exact ⟨Fintype.equivFin ν v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · simpa only [hemap] using hsig.map f

end ExistenceOfDesigns.Uniform
