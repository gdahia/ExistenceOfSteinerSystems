/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Construction
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Map
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ParticipationComposition
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Degrees
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Labels
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Load
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Certificates for a simultaneous star phase

## Main definitions

* `starPhaseLocalReserve`: the reserve of one local star component in the global label space.
* `starPhaseLocalFamily`: the pieces of one local star component in the global label space.

## Main statements

* `starPhase_isRefiner`: the assembled star family refines every divisible original input.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {s q M : ℕ} {m : Fin s → ℕ}

/-- The input labels of one component embedded in the star-phase label space. -/
@[expose]
noncomputable def starPhaseLocalInput (input : StarPhaseInput m ↪ ι) (i : Fin s) :
    Finset (ι ⊕ StarPhaseNewLabel m q M) :=
  (starPhaseInputFiber input i).map Function.Embedding.inl

/-- The reserve of one local star component embedded in the global label space. -/
@[expose] noncomputable def starPhaseLocalReserve (input : StarPhaseInput m ↪ ι)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q))) (i : Fin s) :=
  (localStarReserve M (H i) (J i)).map (starPhaseLabelMap input i)

/-- The remainder of one local star component embedded in the global label space. -/
@[expose]
noncomputable def starPhaseLocalRemainder (input : StarPhaseInput m ↪ ι)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q))) (i : Fin s) :=
  (localStarRemainder M (H i) (J i)).map (starPhaseLabelMap input i)

/-- The refinement pieces of one local star component embedded in the global label space. -/
@[expose]
noncomputable def starPhaseLocalFamily (input : StarPhaseInput m ↪ ι)
    (H : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q))) (i : Fin s) :=
  (localStarFamily M (H i)).map (mapEmbedding (starPhaseLabelMap input i)).toEmbedding

open Classical in
private lemma starPhaseLocalInput_eq (input : StarPhaseInput m ↪ ι) (i : Fin s) :
    starPhaseLocalInput (q := q) (M := M) input i =
      ((matchingInput (m i) q).map Function.Embedding.inl).map (starPhaseLabelMap input i) := by
  classical
  rw [starPhaseLabelMap_input]
  ext x
  simp only [starPhaseLocalInput, starPhaseInputFiber, mem_map, mem_image, mem_univ,
    true_and]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨input ⟨i, j⟩, ⟨j, rfl⟩, rfl⟩

open Classical in
lemma starPhaseLocalRefiner {k : ℕ} (p : ι → Finset α)
    (input : StarPhaseInput m ↪ ι) (c : Fin s → α)
    (g : ∀ i, MatchingTemplateVertex (m i) q → α)
    (hp : ∀ i j, p (input ⟨i, j⟩) = {c i, g i (Sum.inl j)})
    (hc : ∀ i v, g i v ≠ c i)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (hJ : ∀ i, J i ⊆ H i)
    (hwindow : ∀ i T, T ∈ H i → ∃ j < m i, T ⊆ matchingTemplateWindow (m i) q j)
    (hg : ∀ i j, Set.InjOn (g i) (matchingTemplateWindow (m i) q j))
    (hstar : ∀ i, IsLabeledStarRefiner k (localStarSupport M)
      (localStarReserve M (H i) (J i)) ((matchingInput (m i) q).map Function.Embedding.inl)
      (localStarRemainder M (H i) (J i)) (localStarFamily M (H i))) (i : Fin s) :
    IsLabeledStarRefiner k (starPhaseSupport (M := M) p (fun i => starVertexMap (c i) (g i)))
      (starPhaseLocalReserve (M := M) input H J i) (starPhaseLocalInput input i)
      (starPhaseLocalRemainder (M := M) input H J i) (starPhaseLocalFamily (M := M) input H i) := by
  classical
  have hinj : ∀ T ∈ H i, Set.InjOn (g i) T := by
    intro T hT
    obtain ⟨j, _, hTj⟩ := hwindow i T hT
    exact (hg i j).mono hTj
  have hmap := (hstar i).map_vertices (starVertexMap (c i) (g i)) ?_
  · have hlabels := hmap.map_labels (starPhaseSupport (M := M) p (fun i => starVertexMap (c i)
    (g i)))
      (starPhaseLabelMap input i)
      (starPhaseSupport_labelMap p (fun i => starVertexMap (c i) (g i)) input hp i)
    rw [starPhaseLocalInput_eq]
    exact hlabels
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨v, _, rfl⟩ := mem_map.mp hx
      exact localStarInput_injOn M (c i) (g i) (hc i) v
    · exact localStarReserve_injOn (hJ i) (c i) (g i) hinj (hc i) hx

open Classical in
lemma starPhaseLocalParticipation {k D : ℕ} (hk : 2 ≤ k)
    (input : StarPhaseInput m ↪ ι)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (hH : ∀ i, IsUniform (H i) (k - 1))
    (hX : ∀ i T, T ∈ H i → (T ∩ matchingInput (m i) q).card ≤ 1)
    (hD : ∀ i v, degree (H i) v ≤ D) (i : Fin s) :
    HasRefinementParticipation (max (k.choose 2) D)
      (starPhaseLocalReserve (M := M) input H J i) (starPhaseLocalInput input i)
      (starPhaseLocalRemainder (M := M) input H J i) (starPhaseLocalFamily (M := M) input H i) := by
  classical
  rw [starPhaseLocalInput_eq]
  exact (localStarFamily_participation (M := M) (J := J i) hk (hH i) (hX i) (hD i)).map_labels
    (starPhaseLabelMap input i)

open Classical in
lemma starPhase_ambient_private (input : StarPhaseInput m ↪ ι)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q))) :
    (↑(univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
      (fun i => starPhaseLocalInput (M := M) input i ∪ starPhaseLocalReserve (M := M) input H J
        i) := by
  classical
  simp only [starPhaseLocalInput_eq, starPhaseLocalReserve, ← map_union]
  simpa only [coe_univ] using starPhaseLabelMap_private input
    (fun i => (matchingInput (m i) q).map Function.Embedding.inl ∪
      localStarReserve M (H i) (J i))

open Classical in
/-- The assembled star family refines every globally divisible original
input, because each center sees exactly its own input labels. -/
theorem starPhase_isRefiner {k : ℕ} (p : ι → Finset α)
    (input : StarPhaseInput m ↪ ι) (c : Fin s → α)
    (g : ∀ i, MatchingTemplateVertex (m i) q → α)
    (H J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    (X B : Finset ι) (hB : B ⊆ X)
    (hinput : ∀ i, starPhaseInputFiber input i ⊆ X)
    (hcover : X ⊆ B ∪ univ.biUnion (starPhaseInputFiber input))
    (hcenter : ∀ i, X.filter (c i ∈ p ·) = starPhaseInputFiber input i)
    (hJ : ∀ i, (J i).biUnion id = matchingReserve (m i) q)
    (hstar : ∀ i, IsLabeledStarRefiner k
      (starPhaseSupport (M := M) p (fun i => starVertexMap (c i) (g i)))
      (starPhaseLocalReserve (M := M) input H J i) (starPhaseLocalInput input i)
      (starPhaseLocalRemainder (M := M) input H J i) (starPhaseLocalFamily (M := M) input H i)) :
    IsLabeledPairRefinerWithRemainder k
      (starPhaseSupport (M := M) p (fun i => starVertexMap (c i) (g i)))
      (univ.biUnion (starPhaseLocalReserve (M := M) input H J)) (X.map Function.Embedding.inl)
      (B.map Function.Embedding.inl ∪ univ.biUnion (starPhaseLocalRemainder (M := M) input H J))
      (univ.biUnion (starPhaseLocalFamily (M := M) input H)) := by
  classical
  apply assemble_star_refiners _ univ _ _ _ _ _ _ (fun i _ => hstar i)
  · exact fun i _ => map_subset_map.mpr (hinput i)
  · exact map_subset_map.mpr hB
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    rcases mem_union.mp (hcover hx) with hxB | hxS
    · exact mem_union_left _ (mem_map.mpr ⟨x, hxB, rfl⟩)
    · obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxS
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_map.mpr ⟨x, hxi, rfl⟩⟩)
  · apply disjoint_left.mpr
    intro e heR heX
    obtain ⟨i, _, hei⟩ := mem_biUnion.mp heR
    exact disjoint_left.mp (starPhaseReserve_disjoint_old input H J hJ i X) hei heX
  · exact starPhase_ambient_private input H J
  · intro L hL hdiv i _
    apply star_center_divisibility _ (c i) ?_ hL hdiv
    change (X.map Function.Embedding.inl).filter
      (fun e => c i ∈ starPhaseSupport (M := M) p (fun i => starVertexMap (c i) (g i)) e) = _
    rw [filter_map]
    change (X.filter (c i ∈ p ·)).map Function.Embedding.inl = _
    rw [hcenter i]
    rfl

end ExistenceOfSteinerSystems
