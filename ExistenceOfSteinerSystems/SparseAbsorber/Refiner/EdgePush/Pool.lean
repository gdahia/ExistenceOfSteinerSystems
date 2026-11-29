/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.EdgePush.Labels
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.EdgePush.Degrees
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.EdgePush.Global
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.PairCompletions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Pushing every edge into a prescribed vertex pool

## Main statements

* `exists_edgePush_pool_refiner`: one edge-push phase makes every remainder edge meet the pool.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

private lemma globalEdgePushReserve_support_subset {M : ℕ} (p S : ι → Finset α)
    (I : Finset ι) (W : Finset α) (hS : ∀ i ∈ I, S i ⊆ W) :
    ∀ j ∈ globalEdgePushReserve M p S I, globalEdgePushSupport p M j ⊆ W := by
  intro j hj
  obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hji
  rw [globalEdgePushSupport_embedding]
  cases x with
  | none => exact False.elim (none_notMem_edgePushReserve M (S i) (p i) hx)
  | some x =>
    exact (mem_powersetCard.mp (mem_erase.mp (mem_edgePushReserve.mp hx)).2).1.trans (hS i hi)

/-- A single edge-push phase makes every remainder edge meet the chosen pool. -/
theorem exists_edgePush_pool_refiner (k M : ℕ) (hk : 3 ≤ k) (hM : 0 < M)
    (hMc : k.choose 2 ∣ M) (hMd : k - 1 ∣ M)
    (p : ι → Finset α) (X : Finset ι) (W U : Finset α)
    (hX : ∀ i ∈ X, (p i).card = 2) (hXW : ∀ i ∈ X, p i ⊆ W)
    (hUW : U ⊆ W) (hU : k - 2 ≤ U.card) :
    ∃ R Y : Finset (GlobalEdgePushLabel α ι M),
    ∃ H : Finset (Finset (GlobalEdgePushLabel α ι M)),
      IsLabeledPairRefinerWithRemainder k (globalEdgePushSupport p M)
        R (X.map Function.Embedding.inl) Y H ∧
      RefinesEverySubset R (X.map Function.Embedding.inl) Y H ∧
      HasRefinementParticipation (k.choose 2 + 1) R (X.map Function.Embedding.inl) Y H ∧
      (∀ i, Sum.inl i ∉ R) ∧
      (∀ j ∈ X.map Function.Embedding.inl ∪ R,
        (globalEdgePushSupport p M j).card = 2 ∧ globalEdgePushSupport p M j ⊆ W) ∧
      (∀ j ∈ Y, ∃ v ∈ globalEdgePushSupport p M j, v ∈ U) ∧
      (∀ v, labeledPairDegree (globalEdgePushSupport p M) R v ≤
        M * (k - 1) * (labeledPairDegree p X v + X.card * (k - 2) / U.card + 1)) ∧
      (∀ v, (H.filter (fun Q => v ∈ Q.biUnion (globalEdgePushSupport p M))).card ≤
        labeledPairDegree p X v + X.card * (k - 2) / U.card + 1) ∧
      R.card ≤ M * k.choose 2 * X.card ∧ H.card ≤ X.card := by
  classical
  let I := X.filter (fun i => Disjoint (p i) U)
  have hIX : I ⊆ X := filter_subset _ _
  have heI : ∀ i ∈ I, (p i).card = 2 := fun i hi => hX i (hIX hi)
  obtain ⟨S, hScard, hroot, hpool, hload⟩ := exists_balanced_pair_completions_on
    k hk I p U heI (fun i hi => (mem_filter.mp hi).2) hU
  have hpair : ∀ i ∈ I, p i ∈ (S i).powersetCard 2 :=
    fun i hi => mem_powersetCard.mpr ⟨hroot i hi, heI i hi⟩
  have hSW : ∀ i ∈ I, S i ⊆ W :=
    fun i hi => (hpool i hi).trans (union_subset (hXW i (hIX hi)) hUW)
  have hload' (v : α) : (I.filter (fun i => v ∈ S i)).card ≤
      labeledPairDegree p X v + X.card * (k - 2) / U.card + 1 := by
    have hdeg : (I.filter (fun i => v ∈ p i)).card ≤ labeledPairDegree p X v :=
      card_le_card (filter_subset_filter _ hIX)
    have hcard : I.card * (k - 2) / U.card ≤ X.card * (k - 2) / U.card :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (card_le_card hIX))
    exact (hload v).trans (by omega)
  obtain ⟨href, hall⟩ := global_edgePush_refiner hM p S I X hIX hScard hpair hMc hMd
  have hpart := global_edgePush_participation hM p S I X hIX hScard hpair hMc hMd
  refine ⟨globalEdgePushReserve M p S I,
    globalEdgePushReserve M p S I ∪ (X \ I).map Function.Embedding.inl,
    globalEdgePushFamily hM p S I, href, hall, hpart, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact disjoint_left.mp (globalEdgePushReserve_disjoint_input M p S I {i}) hi
      (by simp)
  · intro j hj
    rcases mem_union.mp hj with hjX | hjR
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hjX
      exact ⟨hX i hi, hXW i hi⟩
    · exact ⟨globalEdgePushReserve_uniform p S I j hjR,
        globalEdgePushReserve_support_subset p S I W hSW j hjR⟩
  · intro j hj
    rcases mem_union.mp hj with hjR | hjX
    · exact globalEdgePushReserve_meets_pool p S I U heI hpool j hjR
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hjX
      obtain ⟨hiX, hiI⟩ := mem_sdiff.mp hi
      have hn : ¬Disjoint (p i) U := fun hd => hiI (mem_filter.mpr ⟨hiX, hd⟩)
      exact not_disjoint_iff.mp hn
  · intro v
    exact (globalEdgePushReserve_degree_le p S I hScard v).trans
      (Nat.mul_le_mul_left _ (hload' v))
  · intro v
    exact (globalEdgePushFamily_vertex_incidence_le hM p S I hpair v).trans (hload' v)
  · exact (globalEdgePushReserve_card_le p S I hScard).trans
      (Nat.mul_le_mul_left _ (card_le_card hIX))
  · exact card_image_le.trans (card_le_card hIX)

end ExistenceOfSteinerSystems
