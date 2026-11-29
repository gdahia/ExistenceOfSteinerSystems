/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hinge.Independent
import ExistenceOfSteinerSystems.Embedding.Private
import ExistenceOfSteinerSystems.Hinge.IndependentExistence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.TypeStar

/-!
# Simultaneous independent hinges

A finite family of hinge requests can be realized with private fresh vertices
for every request and pairwise edge-disjoint hinge graphs.

## Main statements

* `exists_private_hinges`: all hinges live on a common extension by at most `5 * k ^ 2` fresh
  vertices per hinge and are edge-disjoint.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- All hinge graphs live on a common extension by at most `5 * k ^ 2` fresh vertices per hinge
and have disjoint edges. -/
theorem exists_private_hinges (k : ℕ) (hk : 3 ≤ k)
    (s t e : ι → Finset α) (hs : ∀ i, (s i).card = k)
    (ht : ∀ i, (t i).card = k) (he : ∀ i, (e i).card = 2)
    (hst : ∀ i, s i ∩ t i = e i) :
    ∃ N ≤ Fintype.card ι * (5 * k ^ 2), ∃ H : ι → Finset (Finset (α ⊕ Fin N)),
      (∀ i, IsIndependentCliqueHinge k ((s i).map Function.Embedding.inl)
        ((t i).map Function.Embedding.inl) ((e i).map Function.Embedding.inl) (H i)) ∧
      (∀ i, ∀ q ∈ H i, ∃ v, Sum.inr v ∈ q) ∧
      Pairwise (fun i j => Disjoint (H i) (H j)) := by
  classical
  choose n hn H hH hfresh using fun i =>
    exists_independent_hinge k hk (s i) (t i) (e i) (hs i) (ht i) (he i) (hst i)
  let β := fun i => Fin (n i)
  let Γ := Σ i, β i
  let N := Fintype.card Γ
  let g : α ⊕ Γ ↪ α ⊕ Fin N :=
    Function.Embedding.sumMap (Function.Embedding.refl α) (Fintype.equivFin Γ).toEmbedding
  let f : ∀ i, α ⊕ β i ↪ α ⊕ Fin N := fun i => (privateEmbedding β i).trans g
  have hold (i : ι) (u : Finset α) :
      (u.map Function.Embedding.inl).map (f i) = u.map Function.Embedding.inl := by
    rw [map_map]
    rfl
  refine ⟨N, ?_, fun i => (H i).map (mapEmbedding (f i)).toEmbedding, ?_, ?_, ?_⟩
  · simpa [N, Γ, β] using sum_le_card_nsmul univ n _ (fun i _ => hn i)
  · intro i
    simpa only [hold] using (hH i).map (f i)
  · intro i q hq
    obtain ⟨q, hqH, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh i q hqH
    exact ⟨Fintype.equivFin Γ ⟨i, v⟩, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · intro i j hij
    have hd := private_graphs_disjoint β H hfresh hij
    have hd' : Disjoint
        (((H i).map (mapEmbedding (privateEmbedding β i)).toEmbedding).map
          (mapEmbedding g).toEmbedding)
        (((H j).map (mapEmbedding (privateEmbedding β j)).toEmbedding).map
          (mapEmbedding g).toEmbedding) := by
      rw [disjoint_map]
      exact hd
    have hcomp (i : ι) :
        (mapEmbedding (privateEmbedding β i)).toEmbedding.trans
          (mapEmbedding g).toEmbedding = (mapEmbedding (f i)).toEmbedding := by
      apply Function.Embedding.ext
      intro u
      exact map_map _ _ _
    simpa only [map_map, hcomp] using hd'

end ExistenceOfSteinerSystems
