/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegralDecomposition.SignedPresentation
import ExistenceOfSteinerSystems.Booster.Private
import ExistenceOfSteinerSystems.Embedding.FiniteExtension
import ExistenceOfSteinerSystems.FiniteAbsorber.Pushforward
import ExistenceOfSteinerSystems.FiniteAbsorber.Switching
import ExistenceOfSteinerSystems.Hinge.Private
import ExistenceOfSteinerSystems.PairDecomposition.Map
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TypeStar

/-!
# Finite absorbers from signed clique decompositions

## Main statements

* `exists_finite_absorber_of_signedCliquePresentation`: orthogonal boosters and independent hinges
  turn an integral presentation into a finite absorber whose edges all meet a fresh vertex.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- Orthogonal boosters and independent hinges turn an integral presentation
into a finite absorber with the whole original vertex set independent. Each signed clique copy
contributes at most `7 * k ^ 4` fresh vertices. -/
theorem exists_finite_absorber_of_signedCliquePresentation [Finite α] (k : ℕ) (hk : 3 ≤ k)
    (L : Finset (Finset α)) (hL : Pseudorandom.IsUniform L 2)
    (S : SignedCliquePresentation k L) :
    ∃ N ≤ (Fintype.card S.Positive + Fintype.card S.Negative) * (7 * k ^ 4),
      ∃ A : Finset (Finset (α ⊕ Fin N)),
        (∀ e ∈ A, ∃ v, Sum.inr v ∈ e) ∧
        (∃ B, IsPairDecomposition k A B) ∧
        ∃ B, IsPairDecomposition k
          (A ∪ L.map (mapEmbedding Function.Embedding.inl).toEmbedding) B := by
  let := Fintype.ofFinite α
  classical
  let I := S.Positive ⊕ S.Negative
  let root : I → Finset α := Sum.elim S.positive S.negative
  have hroot : ∀ i, (root i).card = k := by
    intro i
    cases i with
    | inl i => exact S.positive_card i
    | inr i => exact S.negative_card i
  obtain ⟨N, hN, ⟨F⟩⟩ := exists_private_boosters k hk root hroot
  let β := α ⊕ Fin N
  let J := S.NegativeIncidence
  let negPort : J → Finset β := fun j => F.port (Sum.inr j.1) j.2
  let posPort : J → Finset β := fun j =>
    F.port (Sum.inl (S.matchedPositive j).1) (S.matchedPositive j).2
  let edge : J → Finset β := fun j => j.2.val.map Function.Embedding.inl
  have hnegCard (j : J) : (negPort j).card = k :=
    (F.on (Sum.inr j.1)).1 _ (F.port_mem _ _)
  have hposCard (j : J) : (posPort j).card = k :=
    (F.on (Sum.inl (S.matchedPositive j).1)).1 _ (F.port_mem _ _)
  have heCard (j : J) : (edge j).card = 2 := by
    simpa only [edge, card_map] using (mem_powersetCard.mp j.2.property).2
  have hports (j : J) : negPort j ∩ posPort j = edge j := by
    have h := F.port_inter (Sum.inr j.1) (Sum.inl (S.matchedPositive j).1)
      (by simp) j.2 (S.matchedPositive j).2
    simpa only [S.matchedPositive_edge j, inter_self] using h
  obtain ⟨M, hM, H, hH, hfreshH, hdisjH⟩ :=
    exists_private_hinges k hk negPort posPort edge hnegCard hposCard heCard hports
  let Γ := β ⊕ Fin M
  let iB : β ↪ Γ := Function.Embedding.inl
  let iA : α ↪ Γ := (Function.Embedding.inl : α ↪ β).trans iB
  let G : I → Finset (Finset Γ) := fun i =>
    (F.graph i).map (mapEmbedding iB).toEmbedding
  let B : I → Finset (Finset Γ) := fun i =>
    (F.blocks i).map (mapEmbedding iB).toEmbedding
  let port : ∀ i, {e // e ∈ (root i).powersetCard 2} → Finset Γ :=
    fun i e => (F.port i e).map iB
  have hportMem : ∀ i e, port i e ∈ B i := fun i e =>
    mem_map.mpr ⟨F.port i e, F.port_mem i e, rfl⟩
  have hportInj : ∀ i, Function.Injective (port i) := fun i e f h =>
    F.port_injective i ((map_injective iB) h)
  let fN : J ↪ (Σ i : S.Negative, {b // b ∈ B (Sum.inr i)}) :=
    indexedPortEmbedding (r := S.negative) (fun i => B (Sum.inr i))
      (fun i => port (Sum.inr i)) (fun i => hportMem (Sum.inr i))
      (fun i => hportInj (Sum.inr i))
  let fP : J ↪ (Σ i : S.Positive, {b // b ∈ B (Sum.inl i)}) :=
    S.matchedPositive.trans
      (indexedPortEmbedding (r := S.positive) (fun i => B (Sum.inl i))
        (fun i => port (Sum.inl i)) (fun i => hportMem (Sum.inl i))
        (fun i => hportInj (Sum.inl i)))
  have hGBooster (i : I) : IsOrthogonalBooster k ((root i).map iA) (G i) := by
    simpa only [map_map] using (F.booster i).map iB
  have hGOn (i : I) : IsPairDecomposition k
      (G i ∪ ((root i).map iA).powersetCard 2) (B i) := by
    have h := (F.on i).map iB
    simpa only [map_union, ← powersetCard_map, map_map] using h
  have hGdisj : Pairwise (fun i j => Disjoint (G i) (G j)) := by
    intro i j hij
    change Disjoint ((F.graph i).map (mapEmbedding iB).toEmbedding)
      ((F.graph j).map (mapEmbedding iB).toEmbedding)
    rw [disjoint_map]
    exact F.disjoint hij
  have hHG (j : J) (i : I) : Disjoint (H j) (G i) :=
    fresh_graph_disjoint_old (H j) (F.graph i) (hfreshH j)
  let AG := univ.biUnion G
  let AH := univ.biUnion H
  let A := AG ∪ AH
  let L' := L.map (mapEmbedding iA).toEmbedding
  have hGuniform (i : I) : Pseudorandom.IsUniform (G i) 2 := by
    obtain ⟨D, hD⟩ := (hGBooster i).off
    exact hD.uniform_pairs
  have hAuniform : Pseudorandom.IsUniform A 2 := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
      exact hGuniform i e hei
    · obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he
      exact (hH j).toIsCliqueHinge.uniform_pairs e hej
  have hLuniform : Pseudorandom.IsUniform L' 2 := by
    intro e he
    obtain ⟨e, heL, rfl⟩ := mem_map.mp he
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hL e heL
  have hGAH : Disjoint AG AH := by
    apply (disjoint_biUnion_left _ _ _).mpr
    intro i hi
    apply (disjoint_biUnion_right _ _ _).mpr
    intro j hj
    exact (hHG j i).symm
  have hAtotal : integerIndicator A =
      (∑ i : S.Positive, integerIndicator (G (Sum.inl i))) +
      (∑ i : S.Negative, integerIndicator (G (Sum.inr i))) +
        ∑ j, integerIndicator (H j) := by
    rw [integerIndicator_union hGAH]
    rw [integerIndicator_biUnion univ G (fun i _ j _ hij => hGdisj hij),
      integerIndicator_biUnion univ H (fun i _ j _ hij => hdisjH hij),
      Fintype.sum_sum_type]
  have hGL (i : I) : Disjoint (G i) L' := by
    have h := fresh_graph_disjoint_old (F.graph i) L (F.fresh i)
    have hm := (disjoint_map (f := (mapEmbedding iB).toEmbedding)).mpr h
    simpa only [map_graph_map] using hm
  have hHL (j : J) : Disjoint (H j) L' := by
    have h := fresh_graph_disjoint_old (H j)
      (L.map (mapEmbedding (Function.Embedding.inl : α ↪ β)).toEmbedding) (hfreshH j)
    simpa only [map_graph_map] using h
  have hAL : Disjoint A L' := by
    apply disjoint_union_left.mpr
    constructor
    · exact (disjoint_biUnion_left _ _ _).mpr (fun i _ => hGL i)
    · exact (disjoint_biUnion_left _ _ _).mpr (fun j _ => hHL j)
  have hnegative : (∑ i, integerIndicator ((S.negative i).map iA |>.powersetCard 2)) =
      ∑ j : J, Pi.single ((edge j).map iB) 1 := by
    have h := congrArg (integerPushforward iA) S.sum_negative_incidence_edges
    simpa only [map_sum, integerPushforward_indicator, integerPushforward_single,
      ← powersetCard_map, edge, map_map] using h.symm
  have hbalance : (∑ i, integerIndicator ((S.positive i).map iA |>.powersetCard 2)) -
      (∑ i, integerIndicator ((S.negative i).map iA |>.powersetCard 2)) = integerIndicator L' := by
    have h := congrArg (integerPushforward iA) S.balance
    simpa only [map_sub, map_sum, integerPushforward_indicator, ← powersetCard_map] using h
  obtain ⟨⟨BO, hBO⟩, ⟨BI, hBI⟩⟩ := signed_clique_switching k (by omega)
    (fun i => (S.positive i).map iA) (fun i => (S.negative i).map iA)
    (fun i => G (Sum.inl i)) (fun i => G (Sum.inr i))
    (fun i => hGBooster (Sum.inl i)) (fun i => hGBooster (Sum.inr i))
    (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i))
    (fun i => hGOn (Sum.inl i)) (fun i => hGOn (Sum.inr i))
    fP fN (fun j => (edge j).map iB) H
    (fun j => (hH j).toIsCliqueHinge) A L' hAuniform hLuniform hAL hAtotal hnegative hbalance
  let flat := flattenExtension α N M
  let Aflat := A.map (mapEmbedding flat.toEmbedding).toEmbedding
  have hold (t : Finset α) : (t.map iA).map flat.toEmbedding = t.map Function.Embedding.inl := by
    simpa only [map_map] using flattenExtension_map_old α N M t
  have hLflat : L'.map (mapEmbedding flat.toEmbedding).toEmbedding =
      L.map (mapEmbedding Function.Embedding.inl).toEmbedding := by
    ext e
    simp only [L', mem_map]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, (hold r).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.map iA, ⟨r, hr, rfl⟩, hold r⟩
  refine ⟨N + M, ?_, Aflat, ?_, ⟨_, hBO.map flat.toEmbedding⟩, ?_⟩
  · have hJ : Fintype.card J = Fintype.card S.Negative * k.choose 2 := by
      simp only [J, Fintype.card_sigma, Fintype.card_coe, card_powersetCard, S.negative_card,
        sum_const, card_univ, smul_eq_mul]
    rw [hJ] at hM
    rw [Fintype.card_sum] at hN
    grw [hN, hM, Nat.choose_le_pow k 2]
    nlinarith [Nat.pow_le_pow_right (by omega : 0 < k) (by omega : 2 ≤ 4)]
  · intro q hq
    obtain ⟨q, hqA, rfl⟩ := mem_map.mp hq
    have hfresh : ∃ v ∈ q, ∀ a : α, v ≠ Sum.inl (Sum.inl a) := by
      rcases mem_union.mp hqA with hqG | hqH
      · obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hqG
        obtain ⟨e, he, rfl⟩ := mem_map.mp hqi
        obtain ⟨v, hv⟩ := F.fresh i e he
        exact ⟨Sum.inl (Sum.inr v), mem_map.mpr ⟨Sum.inr v, hv, rfl⟩, by simp⟩
      · obtain ⟨j, hj, hqj⟩ := mem_biUnion.mp hqH
        obtain ⟨v, hv⟩ := hfreshH j q hqj
        exact ⟨Sum.inr v, hv, by simp⟩
    obtain ⟨v, hv, hvo⟩ := hfresh
    obtain ⟨w, hw⟩ := flattenExtension_fresh α N M v hvo
    exact ⟨w, mem_map.mpr ⟨v, hv, hw⟩⟩
  · have h := hBI.map flat.toEmbedding
    rw [map_union, hLflat] at h
    exact ⟨_, h⟩

end ExistenceOfSteinerSystems
