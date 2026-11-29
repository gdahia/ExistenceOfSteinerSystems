/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

/-!
# Transversal clique decompositions from affine functions

Assign a distinct field element to each vertex part. For a fixed quadratic
coefficient, affine functions plus that quadratic term give blocks that
decompose all pairs from distinct parts.

## Main definitions

* `transversalBlock`: one point in each part, given by an affine function plus a fixed quadratic.
* `transversalPairs`: the pairs of the complete multipartite graph.
* `transversalBlocks`: all blocks with the same quadratic coefficient.

## Main statements

* `transversalBlocks_decompose`: the blocks with a prescribed quadratic term decompose the
  complete multipartite graph.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {F : Type*} [Field F]

/-- Two values uniquely determine the affine part of a quadratic with prescribed
leading coefficient. -/
private lemma existsUnique_affine_interpolation (c x y u v : F) (hxy : x ≠ y) :
    ∃! ab : F × F, ab.1 * x + ab.2 + c * x ^ 2 = u ∧
      ab.1 * y + ab.2 + c * y ^ 2 = v := by
  let a := (u - v - c * (x ^ 2 - y ^ 2)) / (x - y)
  let b := u - a * x - c * x ^ 2
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have ha : a * (x - y) = u - v - c * (x ^ 2 - y ^ 2) :=
    div_mul_cancel₀ _ hdiff
  have hx : a * x + b + c * x ^ 2 = u := by dsimp [b]; ring
  have hy : a * y + b + c * y ^ 2 = v := by
    dsimp [b]
    linear_combination -ha
  refine ⟨(a, b), ⟨hx, hy⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hx', hy'⟩
  have heqa : a' = a := by
    apply mul_right_cancel₀ hdiff
    linear_combination hx' - hy' - hx + hy
  apply Prod.ext heqa
  dsimp at hx'
  rw [heqa] at hx'
  linear_combination hx' - hx

/-- A nonzero quadratic cannot vanish at three distinct points. -/
private lemma quadratic_coefficient_eq_zero_of_three_roots
    (a b c x y z : F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a * x + b + c * x ^ 2 = 0)
    (hy : a * y + b + c * y ^ 2 = 0)
    (hz : a * z + b + c * z ^ 2 = 0) : c = 0 := by
  have hxy' : (x - y) * (a + c * (x + y)) = 0 := by linear_combination hx - hy
  have hxz' : (x - z) * (a + c * (x + z)) = 0 := by linear_combination hx - hz
  have h1 := (mul_eq_zero.mp hxy').resolve_left (sub_ne_zero.mpr hxy)
  have h2 := (mul_eq_zero.mp hxz').resolve_left (sub_ne_zero.mpr hxz)
  have h3 : c * (y - z) = 0 := by linear_combination h1 - h2
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hyz)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- One point in each part, given by an affine function plus a fixed quadratic. -/
@[expose]
def transversalBlock (x : ι → F) (c a b : F) : Finset (ι × F) :=
  univ.image (fun i => (i, a * x i + b + c * (x i) ^ 2))

private lemma mem_transversalBlock (x : ι → F) (c a b : F) (v : ι × F) :
    v ∈ transversalBlock x c a b ↔ v.2 = a * x v.1 + b + c * (x v.1) ^ 2 := by
  rcases v with ⟨i, y⟩
  simp [transversalBlock, eq_comm]

lemma transversalBlock_card (x : ι → F) (c a b : F) :
    (transversalBlock x c a b).card = Fintype.card ι := by
  rw [transversalBlock, card_image_of_injective]
  · exact card_univ
  · intro i j h
    exact congrArg Prod.fst h

private lemma transversalBlock_part_injective (x : ι → F) (c a b : F) :
    Set.InjOn Prod.fst (transversalBlock x c a b : Set (ι × F)) := by
  intro u hu v hv hfirst
  apply Prod.ext hfirst
  change u ∈ transversalBlock x c a b at hu
  change v ∈ transversalBlock x c a b at hv
  rw [mem_transversalBlock] at hu hv
  rw [hu, hv, hfirst]

private lemma transversalBlock_common_root (x : ι → F) (c a b c' a' b' : F)
    {v : ι × F} (hv : v ∈ transversalBlock x c a b)
    (hv' : v ∈ transversalBlock x c' a' b') :
    (a - a') * x v.1 + (b - b') + (c - c') * (x v.1) ^ 2 = 0 := by
  rw [mem_transversalBlock] at hv hv'
  linear_combination hv' - hv

/-- Blocks with different quadratic coefficients share at most two vertices.
Thus a block from one decomposition contains at most one pair from a block
of the other decomposition. -/
lemma transversalBlock_inter_card_le (x : ι ↪ F) (c a b c' a' b' : F) (hcc : c ≠ c') :
    ((transversalBlock x c a b) ∩ (transversalBlock x c' a' b')).card ≤ 2 := by
  by_contra h
  have hlt : 2 < ((transversalBlock x c a b) ∩ (transversalBlock x c' a' b')).card := by omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := two_lt_card.mp hlt
  obtain ⟨hu, hu'⟩ := mem_inter.mp hu
  obtain ⟨hv, hv'⟩ := mem_inter.mp hv
  obtain ⟨hw, hw'⟩ := mem_inter.mp hw
  have hinj := transversalBlock_part_injective (x : ι → F) c a b
  have hxy : x u.1 ≠ x v.1 := fun h => huv (hinj hu hv (x.injective h))
  have hxz : x u.1 ≠ x w.1 := fun h => huw (hinj hu hw (x.injective h))
  have hyz : x v.1 ≠ x w.1 := fun h => hvw (hinj hv hw (x.injective h))
  have hzero := quadratic_coefficient_eq_zero_of_three_roots
    (a - a') (b - b') (c - c') (x u.1) (x v.1) (x w.1) hxy hxz hyz
    (transversalBlock_common_root x c a b c' a' b' hu hu')
    (transversalBlock_common_root x c a b c' a' b' hv hv')
    (transversalBlock_common_root x c a b c' a' b' hw hw')
  exact hcc (sub_eq_zero.mp hzero)

variable [Fintype F]

/-- The complete multipartite graph, represented as a finite family of pairs. -/
def transversalPairs : Finset (Finset (ι × F)) :=
  (univ.powersetCard 2).filter (fun e => Set.InjOn Prod.fst (e : Set (ι × F)))

/-- All blocks with the same quadratic coefficient. -/
@[expose]
def transversalBlocks (x : ι → F) (c : F) : Finset (Finset (ι × F)) :=
  univ.image (fun ab : F × F => transversalBlock x c ab.1 ab.2)

lemma transversalBlock_pairs_subset (x : ι → F) (c a b : F) :
    (transversalBlock x c a b).powersetCard 2 ⊆ (transversalPairs : Finset (Finset (ι × F))) := by
  intro e he
  obtain ⟨hesub, hecard⟩ := mem_powersetCard.mp he
  apply mem_filter.mpr
  exact ⟨mem_powersetCard.mpr ⟨subset_univ _, hecard⟩,
    (transversalBlock_part_injective x c a b).mono hesub⟩

/-- Every pair in different parts is contained in a unique block of a fixed
quadratic-coefficient family. -/
private lemma transversalBlocks_unique_cover (x : ι ↪ F) (c : F)
    {e : Finset (ι × F)} (he : e ∈ transversalPairs) :
    ∃! b, b ∈ transversalBlocks x c ∧ e ⊆ b := by
  obtain ⟨he, hinj⟩ := mem_filter.mp he
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  have hparts : u.1 ≠ v.1 := by
    intro h
    exact huv (hinj (by simp) (by simp) h)
  obtain ⟨ab, hab, huniq⟩ :=
    existsUnique_affine_interpolation c (x u.1) (x v.1) u.2 v.2
      (fun h => hparts (x.injective h))
  refine ⟨transversalBlock x c ab.1 ab.2, ?_, ?_⟩
  · constructor
    · exact mem_image.mpr ⟨ab, mem_univ _, rfl⟩
    · rw [insert_subset_iff, singleton_subset_iff, mem_transversalBlock, mem_transversalBlock]
      exact ⟨hab.1.symm, hab.2.symm⟩
  · rintro b ⟨hb, heb⟩
    obtain ⟨ab', _, rfl⟩ := mem_image.mp hb
    have hu := (mem_transversalBlock x c ab'.1 ab'.2 u).mp
      (heb (by simp : u ∈ ({u, v} : Finset (ι × F))))
    have hv := (mem_transversalBlock x c ab'.1 ab'.2 v).mp
      (heb (by simp : v ∈ ({u, v} : Finset (ι × F))))
    have h := huniq ab' ⟨hu.symm, hv.symm⟩
    rw [h]

/-- Affine functions with a prescribed quadratic term decompose the complete
multipartite graph into transversal cliques. -/
theorem transversalBlocks_decompose (x : ι ↪ F) (c : F) :
    IsPairDecomposition (Fintype.card ι) transversalPairs (transversalBlocks x c) := by
  apply IsPairDecomposition.of_unique_cover
  · intro e he
    exact (mem_powersetCard.mp (mem_filter.mp he).1).2
  · intro b hb
    obtain ⟨ab, _, rfl⟩ := mem_image.mp hb
    exact transversalBlock_card x c ab.1 ab.2
  · intro b hb
    obtain ⟨ab, _, rfl⟩ := mem_image.mp hb
    exact transversalBlock_pairs_subset x c ab.1 ab.2
  · exact fun _ he => transversalBlocks_unique_cover x c he

end ExistenceOfSteinerSystems
