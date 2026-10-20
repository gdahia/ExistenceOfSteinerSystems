/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerFlatness
public import ExistenceOfSteinerSystems.UniformRefinerLocalAssembly

/-! # Assembling one phase that decreases flatness -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- The untouched input consists of edges already flatter than the current
phase. Link refiners for all full centers cover every other input edge. -/
theorem assemble_flat_refinement_phase {r k i : ℕ} (hi : 0 < i)
    (p : ι → Finset α) (X : Finset ι) (V Z : Finset α)
    (R Y : Finset α → Finset ι) (H : Finset α → Finset (Finset ι))
    (hflat : IsFlat p X Z i) (hambient : ∀ e ∈ X, p e ⊆ V)
    (hlocal : ∀ S ∈ (V \ Z).powersetCard i,
      IsLocalRefiner r k S p (R S) (labeledLinkEdges p X S) (Y S) (H S))
    (hnew : Disjoint (((V \ Z).powersetCard i).biUnion R) X)
    (hprivate : (((V \ Z).powersetCard i : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint
      (fun S => labeledLinkEdges p X S ∪ R S))
    (hsupport : ∀ S ∈ (V \ Z).powersetCard i, ∀ e ∈ Y S, p e ⊆ S ∪ Z)
    (hmissing : ∀ S ∈ (V \ Z).powersetCard i, ∀ e ∈ Y S, ¬ S ⊆ p e) :
    let B := X.filter (fun e => (p e \ Z).card < i)
    IsLabeledRefinerWithRemainder r k p (((V \ Z).powersetCard i).biUnion R) X
      (B ∪ ((V \ Z).powersetCard i).biUnion Y)
      (((V \ Z).powersetCard i).biUnion H) ∧
    IsFlat p (B ∪ ((V \ Z).powersetCard i).biUnion Y) Z (i - 1) := by
  dsimp only
  constructor
  · apply assemble_local_refiners p ((V \ Z).powersetCard i) id X
      (X.filter (fun e => (p e \ Z).card < i)) (labeledLinkEdges p X) R Y H
      hlocal
    · exact fun S _ => filter_subset _ _
    · exact filter_subset _ _
    · intro e he
      by_cases hlt : (p e \ Z).card < i
      · exact mem_union_left _ (mem_filter.mpr ⟨he, hlt⟩)
      · obtain ⟨S, hS, heS⟩ := flat_links_cover hflat hambient he (by omega)
        exact mem_union_right _ (mem_biUnion.mpr ⟨S, hS, heS⟩)
    · exact hnew
    · exact hprivate
    · intro L hLX hL S _
      exact hL.link_subgraph hLX S
  · intro e he
    rcases mem_union.mp he with heB | heY
    · have hlt := (mem_filter.mp heB).2
      omega
    · obtain ⟨S, hS, heS⟩ := mem_biUnion.mp heY
      obtain ⟨hSZ, hScard⟩ := mem_powersetCard.mp hS
      apply flatness_decreases_of_missing_center hi hScard (hsupport S hS e heS)
        _ (hmissing S hS e heS)
      exact disjoint_left.mpr (fun v hv hvZ => (mem_sdiff.mp (hSZ hv)).2 hvZ)

end SteinerSystems.Uniform
