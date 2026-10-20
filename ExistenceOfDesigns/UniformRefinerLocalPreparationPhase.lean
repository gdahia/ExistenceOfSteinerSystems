/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalPreparationPrivate
public import ExistenceOfDesigns.UniformRefinerPreparedPhase

/-! # Assembling prepared components for simultaneous placement -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Tagging each local auxiliary type gives the exact common-label data required
by the simultaneous placement theorem. -/
theorem prepare_flat_phase {r k i C K U C₀ D DL : ℕ}
    (V Y Z : Finset α) (p : ι → Finset α) (X : Finset ι)
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hYZ : Y ⊆ Z) (hZV : Z ⊆ V)
    (hflat : IsFlat p X Y i) (hXV : ∀ e ∈ X, p e ⊆ V)
    (hXr : ∀ e ∈ X, (p e).card = r)
    (hXD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (κ : ↥((V \ Z).powersetCard i) → Type) [∀ S, DecidableEq (κ S)]
    (F : ∀ S : ↥((V \ Z).powersetCard i),
      PreparedLocalRefiner α ι (κ S) r k i C K U C₀ DL S Y Z p (labeledLinkEdges p X S)) :
    ∃ P : PreparedFlatPhase α (ι ⊕ Sigma κ) r k i C K U C₀ D DL,
      P.placement.V = V ∧ P.placement.Y = Y ∧ P.placement.Z = Z ∧
      P.placement.input = X.map Function.Embedding.inl ∧
      (∀ e, P.placement.support (Sum.inl e) = p e) ∧
      (∀ S ∈ P.placement.centers, ∀ e ∈ P.reserve S, ∃ a, e = Sum.inr a) := by
  classical
  let I := (V \ Z).powersetCard i
  let q := privateRefinerSupport p (fun S => (F S).support)
  let G := privatePreparedComponent κ F
  let R (S : Finset α) := if hS : S ∈ I then (G ⟨S, hS⟩).reserve else ∅
  let A (S : Finset α) := if hS : S ∈ I then (G ⟨S, hS⟩).remainder else ∅
  let H (S : Finset α) := if hS : S ∈ I then (G ⟨S, hS⟩).family else ∅
  let t (S : Finset α) := if hS : S ∈ I then (G ⟨S, hS⟩).root else fun _ => ∅
  have hq (e) : q (Sum.inl e) = p e := rfl
  have hGsupport (S : ↥I) : (G S).support = q := rfl
  have hlink (S) : labeledLinkEdges q (X.map Function.Embedding.inl) S =
      (labeledLinkEdges p X S).map Function.Embedding.inl := labeledLinkEdges_map_inl q hq S
  have hR (S) (hS : S ∈ I) : R S = (G ⟨S, hS⟩).reserve := dite_eq_left hS
  have hA (S) (hS : S ∈ I) : A S = (G ⟨S, hS⟩).remainder := dite_eq_left hS
  have hH (S) (hS : S ∈ I) : H S = (G ⟨S, hS⟩).family := dite_eq_left hS
  have ht (S) (hS : S ∈ I) : t S = (G ⟨S, hS⟩).root := dite_eq_left hS
  have hcard (S) (hS : S ∈ I) : S.card = i := (mem_powersetCard.mp hS).2
  have hSV (S) (hS : S ∈ I) : S ⊆ V :=
    (mem_powersetCard.mp hS).1.trans sdiff_subset
  have hSZ (S) (hS : S ∈ I) : Disjoint S Z :=
    disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hS).1
  have hnew (S) (hS : S ∈ I) (e) (he : e ∈ R S) : ∃ a, e = Sum.inr a := by
    rw [hR S hS] at he
    exact (G ⟨S, hS⟩).new_labels e he
  let P : PoolPlacementSystem α (Finset (ι ⊕ Sigma κ)) (ι ⊕ Sigma κ) r i k U D DL := {
    V := V, Y := Y, Z := Z, centers := I, pieces := H, root := t
    input := X.map Function.Embedding.inl, support := q
    rank_lt := hir, rank_le := hrk, old_subset := hYZ, pool_subset := hZV
    centers_uniform := fun S hS => mem_powersetCard.mpr ⟨hSV S hS, hcard S hS⟩
    centers_outside := hSZ
    root_subset := by
      intro S hS Q hQ
      rw [hH S hS] at hQ
      rw [ht S hS]
      exact (G ⟨S, hS⟩).root_subset Q hQ
    root_card := by
      intro S hS Q hQ
      rw [hH S hS] at hQ
      rw [ht S hS]
      exact (G ⟨S, hS⟩).root_card Q hQ
    flat := by
      intro S hS Q hQ
      rw [hH S hS] at hQ
      rw [ht S hS]
      exact (G ⟨S, hS⟩).root_flat Q hQ
    old_input := by
      intro S hS Q hQ hc
      rw [hH S hS] at hQ
      rw [ht S hS] at hc ⊢
      obtain ⟨e, he, hp⟩ := (G ⟨S, hS⟩).old_input Q hQ hc
      exact ⟨Sum.inl e, mem_map.mpr ⟨e, (mem_filter.mp he).1, rfl⟩, hp⟩
    input_subset := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_map.mp he
      exact hXV a ha
    input_card := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_map.mp he
      exact hXr a ha
    input_degree := by
      intro s hs
      change labeledSubsetDegree q (X.map Function.Embedding.inl) s ≤ D
      rw [labeledSubsetDegree_map_on p q Function.Embedding.inl X (fun e _ => hq e)]
      exact hXD s hs
    lower_degree := by
      intro S hS s hs
      rw [hH S hS, ht S hS]
      exact (G ⟨S, hS⟩).lower_degree s hs
    upper_degree := by
      intro S hS s hs
      rw [hH S hS, ht S hS]
      exact (G ⟨S, hS⟩).upper_degree s hs }
  have hlocal (S) (hS : S ∈ I) : IsLocalRefiner r k S q (R S)
      (labeledLinkEdges q (X.map Function.Embedding.inl) S) (A S) (H S) := by
    rw [hR S hS, hA S hS, hH S hS, hlink]
    exact (G ⟨S, hS⟩).local_refiner
  have hpart (S) (hS : S ∈ I) : HasRefinementParticipation C (R S)
      (labeledLinkEdges q (X.map Function.Embedding.inl) S) (A S) (H S) := by
    rw [hR S hS, hA S hS, hH S hS, hlink]
    exact (G ⟨S, hS⟩).participation
  have hdisj : Disjoint (I.biUnion R) (X.map Function.Embedding.inl) := by
    apply disjoint_left.mpr
    intro e he hx
    obtain ⟨S, hS, he⟩ := mem_biUnion.mp he
    obtain ⟨a, rfl⟩ := hnew S hS e he
    obtain ⟨b, hb, hba⟩ := mem_map.mp hx
    cases hba
  have hcomponents : (I : Set (Finset α)).PairwiseDisjoint
      (fun S => labeledLinkEdges q (X.map Function.Embedding.inl) S ∪ R S) := by
    intro S hS T hT hne
    change Disjoint (labeledLinkEdges q (X.map Function.Embedding.inl) S ∪ R S)
      (labeledLinkEdges q (X.map Function.Embedding.inl) T ∪ R T)
    rw [hlink S, hlink T, hR S hS, hR T hT]
    exact privateRefiner_components_disjoint (⟨S, hS⟩ : ↥I) ⟨T, hT⟩
      (fun h => hne (congrArg Subtype.val h)) _ _ _ _
      (flat_links_disjoint hflat (hcard S hS) (hcard T hT)
        ((hSZ S hS).mono_right hYZ) ((hSZ T hT).mono_right hYZ) hne)
      (F ⟨S, hS⟩).new_labels (F ⟨T, hT⟩).new_labels
  let Q : PreparedFlatPhase α (ι ⊕ Sigma κ) r k i C K U C₀ D DL := {
    placement := P, reserve := R, remainder := A, rank_pos := hi, centers_eq := rfl
    input_flat := hflat.map_labels_on q Function.Embedding.inl (fun e _ => hq e)
    local_refiner := hlocal, participation := hpart
    reserve_disjoint := hdisj, components_disjoint := hcomponents
    root_eq := by
      intro S hS Q hQ
      change Q ∈ H S at hQ
      change Q.biUnion q = S ∪ t S Q
      rw [hH S hS] at hQ
      rw [ht S hS]
      exact (G ⟨S, hS⟩).root_eq Q hQ
    reserve_bound := by
      intro S hS s
      change labeledSubsetDegree q (R S) s ≤ K * ((H S).filter (fun Q => s ⊆ S ∪ t S Q)).card
      rw [hR S hS, hH S hS, ht S hS]
      exact (G ⟨S, hS⟩).reserve_bound s
    reserve_uniform := by
      intro S hS e he
      change e ∈ R S at he
      rw [hR S hS] at he
      obtain ⟨hc, hsub⟩ := (G ⟨S, hS⟩).reserve_uniform e he
      exact ⟨hc, hsub.trans (union_subset (hSV S hS) hZV)⟩
    reserve_fresh := by
      intro S hS e he
      change e ∈ R S at he
      rw [hR S hS] at he
      exact (G ⟨S, hS⟩).reserve_fresh e he
    remainder_flat := by
      intro S hS
      change IsFlat q (A S) Z (i - 1)
      rw [hA S hS]
      exact (G ⟨S, hS⟩).remainder_flat
    old_upper := by
      intro S hS s hsY hs
      change ((H S).filter (fun Q => s ⊆ t S Q)).card ≤ C₀
      rw [hH S hS, ht S hS]
      exact (G ⟨S, hS⟩).old_degree s hsY hs }
  exact ⟨Q, rfl, rfl, rfl, rfl, hq, hnew⟩

end ExistenceOfDesigns.Uniform
