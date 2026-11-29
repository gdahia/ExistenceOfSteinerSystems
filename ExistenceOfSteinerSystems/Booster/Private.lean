/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Booster.Basic
import ExistenceOfSteinerSystems.Booster.Ports
import ExistenceOfSteinerSystems.Booster.Rooted
import ExistenceOfSteinerSystems.Embedding.Private
import ExistenceOfSteinerSystems.PairDecomposition.Map
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.TypeStar

/-!
# Private boosters for a finite family of roots

Each occurrence receives its own fresh vertices. Ports belonging to different
occurrences intersect exactly in the intersection of their prescribed pairs.

## Main definitions

* `PrivateBoosterFamily`: simultaneously chosen boosters and their on-decomposition ports.

## Main statements

* `exists_private_boosters`: a finite family of cliques admits pairwise private boosters with at
  most `2 * k ^ 2` fresh vertices each.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Simultaneously chosen boosters and their selected on-decomposition ports. -/
structure PrivateBoosterFamily (k : ℕ) (s : ι → Finset α) (N : ℕ) where
  /-- The edge set of each private booster. -/
  graph : ι → Finset (Finset (α ⊕ Fin N))
  /-- The prescribed blocks of each private booster. -/
  blocks : ι → Finset (Finset (α ⊕ Fin N))
  /-- The port assigned to each root edge of a private booster. -/
  port : ∀ i, {e // e ∈ (s i).powersetCard 2} → Finset (α ⊕ Fin N)
  booster : ∀ i, IsOrthogonalBooster k ((s i).map Function.Embedding.inl) (graph i)
  fresh : ∀ i, ∀ q ∈ graph i, ∃ v, Sum.inr v ∈ q
  disjoint : Pairwise (fun i j => Disjoint (graph i) (graph j))
  on : ∀ i, IsPairDecomposition k
    (graph i ∪ ((s i).map Function.Embedding.inl).powersetCard 2) (blocks i)
  port_mem : ∀ i e, port i e ∈ blocks i
  port_old : ∀ i e, port i e ∩ univ.map Function.Embedding.inl =
    e.val.map Function.Embedding.inl
  port_injective : ∀ i, Function.Injective (port i)
  port_inter : ∀ i j, i ≠ j → ∀ e f,
    port i e ∩ port j f = (e.val ∩ f.val).map Function.Embedding.inl

omit [DecidableEq ι] in
/-- A finite family of cliques admits pairwise private boosters, with at most `2 * k ^ 2` fresh
vertices per booster. -/
theorem exists_private_boosters (k : ℕ) (hk : 3 ≤ k)
    (s : ι → Finset α) (hs : ∀ i, (s i).card = k) :
    ∃ N ≤ Fintype.card ι * (2 * k ^ 2), Nonempty (PrivateBoosterFamily k s N) := by
  classical
  choose p hp hpk A hA hfresh using fun i => exists_rooted_orthogonal_booster k hk (s i) (hs i)
  let β := fun i => Fin k × ZMod (p i)
  let : ∀ i, NeZero (p i) := fun i => ⟨(hp i).ne_zero⟩
  choose B hB C hC hOld hInj using fun i => (hA i).exists_ports (by omega) (hfresh i)
  let Γ := Σ i, β i
  let N := Fintype.card Γ
  let g : α ⊕ Γ ↪ α ⊕ Fin N :=
    Function.Embedding.sumMap (Function.Embedding.refl α) (Fintype.equivFin Γ).toEmbedding
  let f : ∀ i, α ⊕ β i ↪ α ⊕ Fin N := fun i => (privateEmbedding β i).trans g
  have hold (i : ι) (t : Finset α) :
      (t.map Function.Embedding.inl).map (f i) = t.map Function.Embedding.inl := by
    rw [map_map]
    rfl
  have hgold (t : Finset α) :
      (t.map Function.Embedding.inl).map g = t.map Function.Embedding.inl := by
    rw [map_map]
    rfl
  refine ⟨N, ?_, ⟨{
    graph := fun i => (A i).map (mapEmbedding (f i)).toEmbedding
    blocks := fun i => (B i).map (mapEmbedding (f i)).toEmbedding
    port := fun i e => (C i e).map (f i)
    booster := ?_
    fresh := ?_
    disjoint := ?_
    on := ?_
    port_mem := ?_
    port_old := ?_
    port_injective := ?_
    port_inter := ?_
  }⟩⟩
  · have hle (i : ι) : k * p i ≤ 2 * k ^ 2 := by
      grw [hpk i]
      grind
    simpa [N, Γ, β] using sum_le_card_nsmul univ _ _ (fun i _ => hle i)
  · intro i
    simpa only [hold] using (hA i).map (f i)
  · intro i q hq
    obtain ⟨q, hqA, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh i q hqA
    exact ⟨Fintype.equivFin Γ ⟨i, v⟩, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · intro i j hij
    have hd := private_graphs_disjoint β A hfresh hij
    have hd' : Disjoint
        (((A i).map (mapEmbedding (privateEmbedding β i)).toEmbedding).map
          (mapEmbedding g).toEmbedding)
        (((A j).map (mapEmbedding (privateEmbedding β j)).toEmbedding).map
          (mapEmbedding g).toEmbedding) := by
      rw [disjoint_map]
      exact hd
    have hcomp (i : ι) :
        (mapEmbedding (privateEmbedding β i)).toEmbedding.trans
          (mapEmbedding g).toEmbedding = (mapEmbedding (f i)).toEmbedding := by
      apply Function.Embedding.ext
      intro t
      exact map_map _ _ _
    simpa only [map_map, hcomp] using hd'
  · intro i
    have h := (hB i).map (f i)
    rw [map_union, ← powersetCard_map, hold] at h
    exact h
  · intro i e
    exact mem_map.mpr ⟨C i e, hC i e, rfl⟩
  · intro i e
    rw [← hold i univ, ← map_inter, hOld i e, hold]
  · intro i e e' he
    exact hInj i ((map_injective (f i)) he)
  · intro i j hij e e'
    have h := private_sets_inter β hij (C i e) (C j e') e.val e'.val
      (hOld i e) (hOld j e')
    have h' := congrArg (fun t => t.map g) h
    rw [map_inter, map_map, map_map, hgold] at h'
    exact h'

end ExistenceOfSteinerSystems
