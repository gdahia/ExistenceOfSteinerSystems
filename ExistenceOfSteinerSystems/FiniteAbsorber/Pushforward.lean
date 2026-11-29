/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegralDecomposition.Nonnegative
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relabeling and assembling finite signed absorbers

## Main definitions

* `integerPushforward`: the pushforward of an integer incidence vector along an injective map.
* `indexedPortEmbedding`: the injection between occurrence types given by a port selection.

## Main statements

* `integerPushforward_indicator`: the pushforward of an indicator is the indicator of the image.
* `fresh_graph_disjoint_old`: a graph whose edges meet fresh vertices avoids every old graph.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [Fintype α]

/-- Push an integer incidence vector forward along an injective vertex map. -/
def integerPushforward (f : α ↪ β) : (Finset α → ℤ) →ₗ[ℤ] (Finset β → ℤ) where
  toFun w e := ∑ d : Finset α, if d.map f = e then w d else 0
  map_add' w z := by
    ext e
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    split_ifs <;> simp
  map_smul' c w := by
    ext e
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl
    intro d hd
    split_ifs <;> simp

lemma integerPushforward_single (f : α ↪ β) (a : Finset α) :
    integerPushforward f (Pi.single a 1) = Pi.single (a.map f) 1 := by
  ext e
  change (∑ d : Finset α, if d.map f = e then Pi.single a 1 d else 0) = _
  rw [sum_eq_single a]
  · simp [Pi.single_apply, eq_comm]
  · intro d hd hda
    simp [hda]
  · simp

lemma integerPushforward_indicator (f : α ↪ β) (E : Finset (Finset α)) :
    integerPushforward f (integerIndicator E) =
      integerIndicator (E.map (mapEmbedding f).toEmbedding) := by
  rw [integerIndicator_eq_sum_single, map_sum, integerIndicator_eq_sum_single, sum_map]
  apply sum_congr rfl
  intro e he
  exact integerPushforward_single f e

omit [Fintype α] in
lemma integerIndicator_biUnion (I : Finset ι)
    (E : ι → Finset α) (hd : (I : Set ι).PairwiseDisjoint E) :
    integerIndicator (I.biUnion E) = ∑ i ∈ I, integerIndicator (E i) := by
  rw [integerIndicator_eq_sum_single, sum_biUnion hd]
  exact sum_congr rfl (fun i _ => (integerIndicator_eq_sum_single (E i)).symm)

/-- Turn an injective port selection inside each block family into an
injection between the two dependent occurrence types. -/
@[expose] def indexedPortEmbedding {I : Type*} {r : I → Finset α}
    (B : I → Finset (Finset β))
    (port : ∀ i, {e // e ∈ (r i).powersetCard 2} → Finset β)
    (hmem : ∀ i e, port i e ∈ B i) (hinj : ∀ i, Function.Injective (port i)) :
    (Σ i : I, {e // e ∈ (r i).powersetCard 2}) ↪
      (Σ i : I, {b // b ∈ B i}) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) (fun i =>
    ⟨fun e => ⟨port i e, hmem i e⟩, fun _e _f h => hinj i (congrArg Subtype.val h)⟩)

omit [DecidableEq α] [DecidableEq β] [Fintype α] in
lemma map_graph_map {δ : Type*} (E : Finset (Finset α)) (f : α ↪ β) (g : β ↪ δ) :
    (E.map (mapEmbedding f).toEmbedding).map (mapEmbedding g).toEmbedding =
      E.map (mapEmbedding (f.trans g)).toEmbedding := by
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro e
  exact map_map f g e

omit [DecidableEq α] [Fintype α] in
lemma fresh_graph_disjoint_old {δ : Type*}
    (H : Finset (Finset (α ⊕ δ))) (F : Finset (Finset α))
    (hfresh : ∀ q ∈ H, ∃ v, Sum.inr v ∈ q) :
    Disjoint H (F.map (mapEmbedding Function.Embedding.inl).toEmbedding) := by
  apply disjoint_left.mpr
  intro q hqH hqF
  obtain ⟨e, he, rfl⟩ := mem_map.mp hqF
  obtain ⟨v, hv⟩ := hfresh _ hqH
  obtain ⟨u, hu, huv⟩ := mem_map.mp hv
  cases huv

end ExistenceOfSteinerSystems
