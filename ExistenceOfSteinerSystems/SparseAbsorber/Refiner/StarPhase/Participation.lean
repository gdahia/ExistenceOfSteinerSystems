/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Certificates
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Load
import Aesop.Frontend.Tactic
import Aesop.Main
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ParticipationComposition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Participation and degree bounds for the assembled star phase

## Main statements

* `starPhaseLocalReserve_degree`: the reserve degree of one placed component.
* `starPhaseLocalFamily_degree`: the pieces of one placed component at a vertex are bounded by
  the weights of its preimages.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {s q M : ℕ} {m : Fin s → ℕ}

open Classical in
private lemma starPhase_biUnion_input (input : StarPhaseInput m ↪ ι) :
    univ.biUnion (starPhaseLocalInput (q := q) (M := M) input) =
      (univ.biUnion (starPhaseInputFiber input)).map Function.Embedding.inl := by
  classical
  ext e
  simp only [starPhaseLocalInput, mem_biUnion, mem_univ, true_and, mem_map]
  aesop

open Classical in
lemma starPhase_participation {C : ℕ} (input : StarPhaseInput m ↪ ι)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (X B : Finset ι) (hcover : X = B ∪ univ.biUnion (starPhaseInputFiber input))
    (hB : Disjoint B (univ.biUnion (starPhaseInputFiber input)))
    (hJ : ∀ i, (J i).biUnion id = matchingReserve (m i) q)
    (hpart : ∀ i, HasRefinementParticipation C
      (starPhaseLocalReserve (M := M) input H J i) (starPhaseLocalInput input i)
      (starPhaseLocalRemainder (M := M) input H J i) (starPhaseLocalFamily (M := M) input H i))
    (hsub : ∀ i Q, Q ∈ starPhaseLocalFamily (M := M) input H i →
      Q ⊆ starPhaseLocalInput input i ∪ starPhaseLocalReserve (M := M) input H J i) :
    HasRefinementParticipation C (univ.biUnion (starPhaseLocalReserve (M := M) input H J))
      (X.map Function.Embedding.inl)
      (B.map Function.Embedding.inl ∪ univ.biUnion (starPhaseLocalRemainder (M := M) input H J))
      (univ.biUnion (starPhaseLocalFamily (M := M) input H)) := by
  classical
  have hY : ∀ i, starPhaseLocalRemainder (M := M) input H J i ⊆
      starPhaseLocalInput input i ∪ starPhaseLocalReserve (M := M) input H J i := by
    intro i
    exact (map_subset_map.mpr (filter_subset _ _)).trans subset_union_right
  have hp := HasRefinementParticipation.biUnion C univ _ _ _ _ (fun i _ => hpart i)
    (fun i _ => hsub i) (fun i _ => hY i) (starPhase_ambient_private input H J)
  have hsuball : ∀ Q ∈ univ.biUnion (starPhaseLocalFamily (M := M) input H),
      Q ⊆ univ.biUnion (starPhaseLocalInput input) ∪
        univ.biUnion (starPhaseLocalReserve (M := M) input H J) := by
    intro Q hQ
    obtain ⟨i, _, hiQ⟩ := mem_biUnion.mp hQ
    intro e he
    rcases mem_union.mp (hsub i Q hiQ he) with hei | hei
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hei⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hei⟩)
  have hB' : Disjoint (B.map (Function.Embedding.inl : ι ↪ ι ⊕ StarPhaseNewLabel m q M))
      (univ.biUnion (starPhaseLocalInput input) ∪
        univ.biUnion (starPhaseLocalReserve (M := M) input H J)) := by
    apply disjoint_union_right.mpr
    constructor
    · rw [starPhase_biUnion_input, disjoint_map]
      exact hB
    · apply disjoint_left.mpr
      intro e heB heR
      obtain ⟨i, _, hei⟩ := mem_biUnion.mp heR
      exact disjoint_left.mp (starPhaseReserve_disjoint_old input H J hJ i B) hei heB
  have hp' := hp.add_untouched hsuball hB'
  rw [starPhase_biUnion_input, ← map_union, ← union_comm B, ← hcover] at hp'
  simpa only [union_comm] using hp'

omit [DecidableEq ι] in
open Classical in
lemma starPhaseLocalReserve_pair_support (p : ι → Finset α)
    (input : StarPhaseInput m ↪ ι) (c : Fin s → α)
    (g : ∀ i, MatchingTemplateVertex (m i) q → α)
    (hp : ∀ i j, p (input ⟨i, j⟩) = {c i, g i (Sum.inl j)})
    (hc : ∀ i v, g i v ≠ c i)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (hJ : ∀ i, J i ⊆ H i) (hg : ∀ i T, T ∈ H i → Set.InjOn (g i) T)
    (i : Fin s) {e : ι ⊕ StarPhaseNewLabel m q M}
    (he : e ∈ starPhaseLocalReserve input H J i) :
    (starPhaseSupport p (fun i => starVertexMap (c i) (g i)) e).card = 2 := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  rw [starPhaseSupport_labelMap p _ input hp]
  rw [card_image_of_injOn (localStarReserve_injOn (hJ i) (c i) (g i) (hg i) (hc i) hx)]
  exact localStarReserve_support_card hx

omit [DecidableEq ι] in
open Classical in
lemma starPhaseLocalRemainder_support (p : ι → Finset α)
    (input : StarPhaseInput m ↪ ι) (c : Fin s → α)
    (g : ∀ i, MatchingTemplateVertex (m i) q → α)
    (hp : ∀ i j, p (input ⟨i, j⟩) = {c i, g i (Sum.inl j)})
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (Z : Finset α) (hg : ∀ i v, g i v ∈ Z) (i : Fin s)
    {e : ι ⊕ StarPhaseNewLabel m q M}
    (he : e ∈ starPhaseLocalRemainder input H J i) :
    starPhaseSupport p (fun i => starVertexMap (c i) (g i)) e ⊆ Z := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  rw [starPhaseSupport_labelMap p _ input hp]
  intro v hv
  obtain ⟨w, rfl⟩ := localStarRemainder_mapped_support (c i) (g i) hx hv
  exact hg i w

omit [DecidableEq ι] in
open Classical in
lemma starPhaseLocalReserve_degree (p : ι → Finset α)
    (input : StarPhaseInput m ↪ ι) (c : Fin s → α)
    (g : ∀ i, MatchingTemplateVertex (m i) q → α)
    (hp : ∀ i j, p (input ⟨i, j⟩) = {c i, g i (Sum.inl j)})
    (hc : ∀ i v, g i v ≠ c i)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (hH : ∀ i, IsUniform (H i) q) (hJ : ∀ i, J i ⊆ H i)
    (hg : ∀ i T, T ∈ H i → Set.InjOn (g i) T)
    (D : ℕ) (hD : ∀ i v, degree (H i) v ≤ D) (hcard : ∀ i, (H i).card ≤ m i * D)
    (i : Fin s) (v : α) :
    labeledPairDegree (starPhaseSupport p (fun i => starVertexMap (c i) (g i)))
      (starPhaseLocalReserve (M := M) input H J i) v ≤
      (D * ((M + 1) * q)) *
        ∑ a ∈ (univ : Finset (Option (MatchingTemplateVertex (m i) q))).filter
          (starVertexMap (c i) (g i) · = v), starPhaseVertexWeight (m i) a := by
  classical
  rw [starPhaseLocalReserve,
    labeledPairDegree_map_preserving_support _ _ (starPhaseLabelMap input i)
      (starPhaseSupport_labelMap p _ input hp i)]
  exact labeledPairDegree_map_vertices_le_weight (localStarSupport M) _ _
    (fun x hx => localStarReserve_injOn (hJ i) (c i) (g i) (hg i) (hc i) hx) _ _
    (localStarReserve_vertex_weight (hH i) (hJ i) (hD i) (hcard i)) v

omit [DecidableEq ι] in
open Classical in
lemma starPhaseLocalFamily_degree (p : ι → Finset α)
    (input : StarPhaseInput m ↪ ι) (c : Fin s → α)
    (g : ∀ i, MatchingTemplateVertex (m i) q → α)
    (hp : ∀ i j, p (input ⟨i, j⟩) = {c i, g i (Sum.inl j)})
    (H : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (D : ℕ) (hD : ∀ i v, degree (H i) v ≤ D) (hcard : ∀ i, (H i).card ≤ m i * D)
    (i : Fin s) (v : α) :
    refinementVertexDegree (starPhaseSupport p (fun i => starVertexMap (c i) (g i)))
      (starPhaseLocalFamily (M := M) input H i) v ≤ D *
        ∑ a ∈ (univ : Finset (Option (MatchingTemplateVertex (m i) q))).filter
          (starVertexMap (c i) (g i) · = v), starPhaseVertexWeight (m i) a := by
  classical
  rw [starPhaseLocalFamily,
    refinementVertexDegree_map_labels _ _ (starPhaseLabelMap input i)
      (starPhaseSupport_labelMap p _ input hp i)]
  exact refinementVertexDegree_map_vertices_le_weight (localStarSupport M) _ _ _ _
    (localStarFamily_vertex_weight (hD i) (hcard i)) v

end ExistenceOfSteinerSystems
