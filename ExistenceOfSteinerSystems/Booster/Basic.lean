/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Booster.AffineTransversal
public import Mathlib.Data.Nat.Prime.Defs
import ExistenceOfSteinerSystems.PairDecomposition.Map
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Orthogonal clique boosters

A booster decomposes both with and without a distinguished clique. In the
decomposition that includes its pairs, each block meets the distinguished
clique in at most one pair.

For pair designs, affine and quadratic transversal decompositions give this
directly. This is the booster ingredient used in the absorber construction
of Delcourt, Kelly, and Postle, arXiv:2412.09710, specialized to pairs.

## Main definitions

* `IsOrthogonalBooster`: a graph that decomposes both with and without a distinguished clique,
  spreading that clique's pairs among distinct blocks.

## Main statements

* `transversal_orthogonal_booster`: a transversal design without its zero affine block is a
  booster.
* `exists_orthogonal_booster`: every block size `k ≥ 3` admits an orthogonal booster over a prime
  field of order at most `2 * k`.
* `IsOrthogonalBooster.map`: an injective vertex map preserves orthogonal boosters.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- A decomposable graph that can also absorb a distinguished clique, spreading
that clique's pairs among distinct blocks in its second decomposition. -/
structure IsOrthogonalBooster (k : ℕ) (s : Finset α) (A : Finset (Finset α)) : Prop where
  root_card : s.card = k
  disjoint : Disjoint A (s.powersetCard 2)
  off : ∃ B, IsPairDecomposition k A B
  on : ∃ B, IsPairDecomposition k (A ∪ s.powersetCard 2) B ∧
    ∀ b ∈ B, (b.powersetCard 2 ∩ s.powersetCard 2).card ≤ 1

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]

/-- Remove the zero affine block from a transversal design. Quadratic blocks
give the orthogonal decomposition after restoring that block's pairs. -/
theorem transversal_orthogonal_booster (x : ι ↪ F) (hk : 3 ≤ Fintype.card ι) :
    IsOrthogonalBooster (Fintype.card ι) (transversalBlock x 0 0 0)
      (transversalPairs \ (transversalBlock x 0 0 0).powersetCard 2) := by
  have hroot : transversalBlock x 0 0 0 ∈ transversalBlocks x 0 :=
    mem_image.mpr ⟨(0, 0), mem_univ _, rfl⟩
  have hsub := transversalBlock_pairs_subset x 0 0 0
  refine ⟨transversalBlock_card x 0 0 0, disjoint_sdiff_self_left, ?_, ?_⟩
  · exact ⟨(transversalBlocks x 0).erase (transversalBlock x 0 0 0),
      (transversalBlocks_decompose x 0).erase_block (by omega) hroot⟩
  · refine ⟨transversalBlocks x 1, ?_, ?_⟩
    · rw [sdiff_union_of_subset hsub]
      exact transversalBlocks_decompose x 1
    · intro b hb
      obtain ⟨ab, _, rfl⟩ := mem_image.mp hb
      rw [← powersetCard_inter, card_powersetCard]
      have h := Nat.choose_le_choose 2
        (transversalBlock_inter_card_le x 1 ab.1 ab.2 0 0 0 one_ne_zero)
      simpa using h

/-- Every block size at least three admits a finite orthogonal booster over a prime field of
order at most `2 * k`. -/
theorem exists_orthogonal_booster (k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * k ∧ ∃ s : Finset (Fin k × ZMod p),
      ∃ A : Finset (Finset (Fin k × ZMod p)), IsOrthogonalBooster k s A := by
  obtain ⟨p, hp, hkp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by grind)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (ZMod p) := by
    simpa using hkp.le
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨p, hp, hp2, transversalBlock x 0 0 0,
    transversalPairs \ (transversalBlock x 0 0 0).powersetCard 2, ?_⟩
  simpa only [Fintype.card_fin] using transversal_orthogonal_booster x (by simpa using hk)

end ExistenceOfSteinerSystems

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- An injective vertex map preserves orthogonal boosters. -/
lemma IsOrthogonalBooster.map {k : ℕ} {s : Finset α}
    {A : Finset (Finset α)} (h : IsOrthogonalBooster k s A) (f : α ↪ β) :
    IsOrthogonalBooster k (s.map f) (A.map (mapEmbedding f).toEmbedding) := by
  refine ⟨by simpa using h.root_card, ?_, ?_, ?_⟩
  · rw [powersetCard_map, disjoint_map]
    exact h.disjoint
  · obtain ⟨B, hB⟩ := h.off
    exact ⟨_, hB.map f⟩
  · obtain ⟨B, hB, horth⟩ := h.on
    refine ⟨B.map (mapEmbedding f).toEmbedding, ?_, ?_⟩
    · simpa only [map_union, powersetCard_map] using hB.map f
    · intro b hb
      obtain ⟨b, hbB, rfl⟩ := mem_map.mp hb
      change ((b.map f).powersetCard 2 ∩ (s.map f).powersetCard 2).card ≤ 1
      simpa only [powersetCard_map, ← map_inter, card_map] using horth b hbB

end ExistenceOfSteinerSystems
