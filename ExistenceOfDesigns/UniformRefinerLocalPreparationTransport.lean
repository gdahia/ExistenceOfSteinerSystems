/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalPreparationData
public import ExistenceOfDesigns.RefinerParticipationAssembly
public import ExistenceOfDesigns.UniformRefinerLocalMap
public import ExistenceOfDesigns.UniformRefinerLocalPreparationMap

/-! # Transporting prepared local components to shared private labels -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι κ κ' : Type} [DecidableEq α] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq κ'] {r k i C K U C₀ DL : ℕ}
  {S Y Z : Finset α} {p : ι → Finset α} {X : Finset ι}

/-- Transport a prepared local refiner along a label embedding that fixes the original labels. -/
noncomputable def PreparedLocalRefiner.mapAux
    (F : PreparedLocalRefiner α ι κ r k i C K U C₀ DL S Y Z p X)
    (f : ι ⊕ κ ↪ ι ⊕ κ') (q : ι ⊕ κ' → Finset α)
    (hroot : ∀ e, q (Sum.inl e) = p e)
    (hfinl : ∀ e, f (Sum.inl e) = Sum.inl e)
    (hfnew : ∀ a, ∃ b, f (Sum.inr a) = Sum.inr b)
    (hf : ∀ a, q (f a) = F.support a) :
    PreparedLocalRefiner α ι κ' r k i C K U C₀ DL S Y Z p X := by
  classical
  let g := (mapEmbedding f).toEmbedding
  let t := preparedPieceRoot g F.root
  have hinput : (X.map Function.Embedding.inl).map f = X.map Function.Embedding.inl := by
    rw [map_map]
    congr 1
    ext e
    exact hfinl e
  have ht (Q) : t (g Q) = F.root Q := preparedPieceRoot_apply g F.root Q
  have hc (s) : ((F.family.map g).filter (fun Q => s ⊆ t Q)).card =
      (F.family.filter (fun Q => s ⊆ F.root Q)).card :=
    preparedPieceRoot_incidence g F.root F.family s
  have hec (s) : ((F.family.map g).filter (fun Q => s ⊆ S ∪ t Q)).card =
      (F.family.filter (fun Q => s ⊆ S ∪ F.root Q)).card := by
    rw [filter_map, card_map]
    simp only [Function.comp_apply, ht]
  refine {
    support := q
    roots := hroot
    reserve := F.reserve.map f
    remainder := F.remainder.map f
    family := F.family.map g
    root := t
    local_refiner := ?_
    participation := ?_
    new_labels := ?_
    reserve_uniform := ?_
    reserve_fresh := ?_
    remainder_flat := F.remainder_flat.map_labels_on q f (fun a _ => hf a)
    root_subset := ?_
    root_card := ?_
    root_flat := ?_
    old_input := ?_
    root_eq := ?_
    lower_degree := fun s hs => (hc s).le.trans (F.lower_degree s hs)
    upper_degree := fun s hs => (hc s).le.trans (F.upper_degree s hs)
    old_degree := fun s hsY hs => (hc s).le.trans (F.old_degree s hsY hs)
    reserve_bound := ?_ }
  · simpa only [hinput] using F.local_refiner.map_labels q f hf
  · simpa only [hinput] using F.participation.map_labels f
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    obtain ⟨b, rfl⟩ := F.new_labels a ha
    exact hfnew b
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    rw [hf]
    exact F.reserve_uniform a ha
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    rw [hf]
    exact F.reserve_fresh a ha
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [ht]
    exact F.root_subset Q hQH
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [ht]
    exact F.root_card Q hQH
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [ht]
    exact F.root_flat Q hQH
  · intro Q hQ hcard
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [ht] at hcard ⊢
    exact F.old_input Q hQH hcard
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [ht]
    change (Q.map f).biUnion q = _
    rw [biUnion_support_map_on F.support q f Q (fun a _ => hf a)]
    exact F.root_eq Q hQH
  · intro s
    rw [labeledSubsetDegree_map_on F.support q f _ (fun a _ => hf a), hec]
    exact F.reserve_bound s

end ExistenceOfDesigns.Uniform
