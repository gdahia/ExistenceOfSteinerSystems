/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.WeakStep
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Step
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.EdgePush.Pool
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ExtensionComposition
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.PhaseDegrees
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.StepRelabeling
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Participation
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.PoolPartition
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Stages
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# A weak refine-down step from three finite phases

## Main statements

* `weak_refine_down_of_star_phase`: edge pushes make every edge meet one pool, local star refiners
  move the remainder into two pools, and parallel-class refinement caps multiplicity.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

/-- Edge completions first make every edge meet one pool, local star refiners
move the remainder into two pools, and parallel-class refinement caps multiplicity. -/
theorem weak_refine_down_of_star_phase (k : ℕ) (hk : 3 ≤ k)
    (hstar : PairStarRefinementStep k (starPhaseConstant k)) : HasWeakPairRefineDown k := by
  let q := multiplicityPacketSize k
  let T := starPhaseConstant k
  let E := q * (k - 1) * (8 * (k - 2) + 2)
  let B := 2 * 2 ^ (2 * q + 1)
  let D := E + 10 * T * (E + 2) + q * (E + 1 + 10 * T * (E + 2))
  let C := D + (k.choose 2 + 1) + T + B + 1
  have hEC : k.choose 2 + 1 ≤ C := by
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hTC : T ≤ C := by
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hBC : B ≤ C := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hDC : D ≤ C := by
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  change WeakPairRefineDownStep k C (8 * k + 8)
  intro α ι instFα instDα instFι instDι p X S d hS hs _hdmult hd
  obtain ⟨U,W,hUS,hWS,hUW,hUsize,hWsize,hUpos,hWpos,hUratio,hWratio,hZsize⟩ :=
    exists_refiner_pools k S hS
  obtain ⟨R₁,Y₁,H₁,hr₁,_hall₁,hc₁,hnew₁,hs₁,hmeet₁,hd₁,_hv₁,_hRc₁,_hHc₁⟩ :=
    exists_edgePush_pool_refiner k q hk (multiplicityPacketSize_pos k hk)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) p X S U
      (fun i hi => (mem_powersetCard.mp (hs i hi)).2)
      (fun i hi => (mem_powersetCard.mp (hs i hi)).1) hUS hUsize
  let p₁ := globalEdgePushSupport p q
  have hR₁ : ∀ v, labeledPairDegree p₁ R₁ v ≤ E * (d + 1) := by
    intro v
    exact (hd₁ v).trans (edge_push_degree_budget hs hd hUratio hUpos v)
  have hX₁ : ∀ v, labeledPairDegree p₁ (X.map Function.Embedding.inl) v ≤ d := by
    intro v
    rw [labeledPairDegree_map_preserving_support p p₁ Function.Embedding.inl (fun _ => rfl)]
    exact hd v
  have hY₁ : ∀ v, labeledPairDegree p₁ Y₁ v ≤ (E + 1) * (d + 1) := by
    intro v
    exact (refiner_remainder_degree_le hr₁ hX₁ hR₁ v).trans (by nlinarith)
  have hsY₁ : ∀ i ∈ Y₁, p₁ i ∈ S.powersetCard 2 := by
    intro i hi
    obtain ⟨hc,hsupp⟩ := hs₁ i (hr₁.remainder_subset hi)
    exact mem_powersetCard.mpr ⟨hsupp,hc⟩
  obtain ⟨κ,instFκ,instDκ,p₂,R₂,Y₂,H₂,hp₂,hnew₂,hr₂,hc₂,hs₂,hY₂,hd₂⟩ :=
    hstar α (GlobalEdgePushLabel α ι q) p₁ Y₁ S U W hsY₁ hUS hWS hUW hWsize hmeet₁
  let : Fintype κ := instFκ
  let : DecidableEq κ := instDκ
  let : DecidableEq α := instDα
  let : DecidableEq ι := instDι
  let : DecidableEq (GlobalEdgePushLabel α ι q ⊕ κ) := instDecidableEqSum
  let : DecidableEq ((GlobalEdgePushLabel α ι q ⊕ κ) × Fin q) := instDecidableEqProd
  let : DecidableEq (MultiplicityLabel (GlobalEdgePushLabel α ι q ⊕ κ) q) := instDecidableEqSum
  have hR₂ : ∀ v, labeledPairDegree p₂ R₂ v ≤ 10 * T * ((E + 1) * (d + 1) + 1) := by
    intro v
    exact (hd₂ v).trans (star_phase_degree_budget hsY₁ hY₁ hWratio hWpos v)
  have hX₂ : ∀ v, labeledPairDegree p₂ (Y₁.map Function.Embedding.inl) v ≤
      (E + 1) * (d + 1) := by
    intro v
    rw [labeledPairDegree_map_preserving_support p₁ p₂ Function.Embedding.inl hp₂]
    exact hY₁ v
  have hdegY₂ := refiner_remainder_degree_le hr₂ hX₂ hR₂
  let R₁₂ := R₁.map Function.Embedding.inl ∪ R₂
  let H₁₂ := H₁.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ H₂
  obtain ⟨hr₁₂,hc₁₂⟩ := compose_refiner_extension hr₁ (hc₁.mono hEC) hp₂ hr₂
    (hc₂.mono hTC) hnew₂
  have hR₁₂ := labeledPairDegree_mapped_union_le p₁ p₂ hp₂ R₁ R₂ _ _ hR₁ hR₂
  obtain ⟨Y₃,H₃,hr₃,hY₃R,hm₃,hQ₃,hpart₃,_hv₃,_hall₃⟩ :=
    exists_global_multiplicity_refiner k q p₂ Y₂ (multiplicityPacketSize_pos k hk)
      (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  let p₃ := multiplicitySupport p₂ q
  let R₃ := multiplicityReserve Y₂ q
  have hc₃ := (multiplicity_refinement_participation Y₂ q Y₃ H₃ hY₃R hQ₃ hpart₃).mono hBC
  have hnew₃ : ∀ i, Sum.inl i ∉ R₃ := fun i => mem_multiplicityReserve_inl Y₂ q i
  obtain ⟨hr,hc⟩ := compose_refiner_extension hr₁₂ hc₁₂ (p' := p₃) (fun _ => rfl)
    hr₃ hc₃ hnew₃
  let R := R₁₂.map Function.Embedding.inl ∪ R₃
  let H := H₁₂.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ H₃
  have hR₃ : ∀ v, labeledPairDegree p₃ R₃ v ≤
      q * ((E + 1) * (d + 1) + 10 * T * ((E + 1) * (d + 1) + 1)) := by
    intro v
    rw [degree_multiplicityReserve]
    exact Nat.mul_le_mul_left q (hdegY₂ v)
  have hR : ∀ v, labeledPairDegree p₃ R v ≤ C * (d + 1) := by
    intro v
    have hbound := labeledPairDegree_mapped_union_le p₂ p₃ (fun _ => rfl)
      R₁₂ R₃ _ _ hR₁₂ hR₃ v
    exact hbound.trans ((three_phase_degree_budget E T q d).trans
      (Nat.mul_le_mul_right (d + 1) hDC))
  have hs₁₂ : ∀ i ∈ (X.map Function.Embedding.inl).map Function.Embedding.inl ∪ R₁₂,
      p₂ i ∈ S.powersetCard 2 := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      change p₂ (Sum.inl j) ∈ S.powersetCard 2
      rw [hp₂]
      obtain ⟨hc,hsupp⟩ := hs₁ j (mem_union_left _ hj)
      exact mem_powersetCard.mpr ⟨hsupp,hc⟩
    · rcases mem_union.mp hi with hi | hi
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        change p₂ (Sum.inl j) ∈ S.powersetCard 2
        rw [hp₂]
        obtain ⟨hc,hsupp⟩ := hs₁ j (mem_union_right _ hj)
        exact mem_powersetCard.mpr ⟨hsupp,hc⟩
      · exact hs₂ i (mem_union_right _ hi)
  have hsY₂ : ∀ i ∈ Y₂, p₂ i ∈ S.powersetCard 2 :=
    fun i hi => hs₂ i (hr₂.remainder_subset hi)
  have hsR₃ : ∀ i ∈ R₃, p₃ i ∈ S.powersetCard 2 := by
    intro i hi
    cases i with
    | inl j => exact False.elim (hnew₃ j hi)
    | inr j => exact hsY₂ j.1 ((mem_multiplicityReserve_inr Y₂ q j).mp hi)
  let old : ι ↪ MultiplicityLabel ((GlobalEdgePushLabel α ι q) ⊕ κ) q :=
    (Function.Embedding.inl.trans Function.Embedding.inl).trans Function.Embedding.inl
  have hXold : ((X.map Function.Embedding.inl).map Function.Embedding.inl).map
      Function.Embedding.inl = X.map old := by rw [map_map,map_map]; rfl
  change IsLabeledPairRefinerWithRemainder k p₃ R _ Y₃ H at hr
  change HasRefinementParticipation C R _ Y₃ H at hc
  rw [hXold] at hr hc
  have hsfinal : ∀ i ∈ X.map old ∪ R, p₃ i ∈ S.powersetCard 2 := by
    intro i hi
    rw [← hXold] at hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact hs₁₂ j (mem_union_left _ hj)
    · rcases mem_union.mp hi with hi | hi
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact hs₁₂ j (mem_union_right _ hj)
      · exact hsR₃ i hi
  have hfresh : ∀ i, old i ∉ R := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · have hi₁₂ : Sum.inl (Sum.inl i) ∈ R₁₂ := by simpa [old] using hi
      rcases mem_union.mp hi₁₂ with hi₁ | hi₂
      · exact hnew₁ i (by simpa using hi₁)
      · exact hnew₂ (Sum.inl i) hi₂
    · exact hnew₃ (Sum.inl (Sum.inl i)) hi
  have hYfinal : ∀ i ∈ Y₃, p₃ i ⊆ U ∪ W := by
    intro i hi
    have hiR := hY₃R hi
    cases i with
    | inl j => exact False.elim (hnew₃ j hiR)
    | inr j => exact hY₂ j.1 ((mem_multiplicityReserve_inr Y₂ q j).mp hiR)
  let β := ι × (Fin q × Finset α)
  let γ := (GlobalEdgePushLabel α ι q ⊕ κ) × Fin q
  let m := Fintype.card (β ⊕ (κ ⊕ γ))
  let e := normalizeThreeLabelExtensions ι β κ γ
  obtain ⟨p',R',Y',H',hout⟩ := transport_weak_refinement p X S (U ∪ W) old e
    (fun _ => rfl) p₃ R Y₃ H (fun i => by change p₂ (Sum.inl (Sum.inl i)) = p i; rw [hp₂]; rfl)
    hfresh hr hc hsfinal (union_subset hUS hWS) hZsize hYfinal hm₃ hR
  exact ⟨m,p',R',Y',H',U ∪ W,hout⟩

end ExistenceOfSteinerSystems
