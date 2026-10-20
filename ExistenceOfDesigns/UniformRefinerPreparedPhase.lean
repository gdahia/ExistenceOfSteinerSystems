/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementData
public import ExistenceOfDesigns.UniformRefinerLocalAssembly
public import ExistenceOfDesigns.UniformRefinerFlatness
public import ExistenceOfDesigns.RefinerParticipationAssembly

/-! # Private local refiners ready for simultaneous placement -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- Algebraic and geometric data for one nonzero center-size phase. The local
families share original input labels and have disjoint auxiliary labels. -/
structure PreparedFlatPhase (α ι : Type) [DecidableEq α] [DecidableEq ι]
    (r k i C K U C₀ D DL : ℕ) where
  /-- The pool placement system underlying the prepared phase. -/
  placement : PoolPlacementSystem α (Finset ι) ι r i k U D DL
  /-- The reserve labels used by the construction. -/
  reserve : Finset α → Finset ι
  /-- The labels left for a subsequent refinement step. -/
  remainder : Finset α → Finset ι
  rank_pos : 0 < i
  centers_eq : placement.centers = (placement.V \ placement.Z).powersetCard i
  input_flat : IsFlat placement.support placement.input placement.Y i
  local_refiner : ∀ S ∈ placement.centers,
    IsLocalRefiner r k S placement.support (reserve S)
      (labeledLinkEdges placement.support placement.input S) (remainder S) (placement.pieces S)
  participation : ∀ S ∈ placement.centers,
    HasRefinementParticipation C (reserve S)
      (labeledLinkEdges placement.support placement.input S) (remainder S) (placement.pieces S)
  reserve_disjoint : Disjoint (placement.centers.biUnion reserve) placement.input
  components_disjoint : (placement.centers : Set (Finset α)).PairwiseDisjoint
    (fun S => labeledLinkEdges placement.support placement.input S ∪ reserve S)
  root_eq : ∀ S ∈ placement.centers, ∀ Q ∈ placement.pieces S,
    Q.biUnion placement.support = S ∪ placement.root S Q
  reserve_bound : ∀ S ∈ placement.centers, ∀ s,
    labeledSubsetDegree placement.support (reserve S) s ≤
      K * ((placement.pieces S).filter (fun Q => s ⊆ S ∪ placement.root S Q)).card
  reserve_uniform : ∀ S ∈ placement.centers, ∀ e ∈ reserve S,
    (placement.support e).card = r ∧ placement.support e ⊆ placement.V
  reserve_fresh : ∀ S ∈ placement.centers, ∀ e ∈ reserve S,
    (placement.support e ∩ (placement.Z \ placement.Y)).Nonempty
  remainder_flat : ∀ S ∈ placement.centers,
    IsFlat placement.support (remainder S) placement.Z (i - 1)
  old_upper : ∀ S ∈ placement.centers, ∀ s ⊆ placement.Y, s.card = r - i →
    ((placement.pieces S).filter (fun Q => s ⊆ placement.root S Q)).card ≤ C₀

end ExistenceOfDesigns.Uniform
