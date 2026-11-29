/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SplittingFamily.Intersections
public import ExistenceOfSteinerSystems.SplittingFamily.Signed
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Old vertices in signed splitting blocks

Quadratic blocks meet the old vertices in at most two points. The remaining affine
blocks meet them in at most one. Thus opposite signs within one attachment cannot
both contain an old edge.

## Main statements

* `not_two_le_card_inter_of_opposite_blocks`: blocks of opposite signs from one attachment do not
  both meet the old vertices in two points.
-/

public section

namespace SimpleGraph.SplittingFamily

open SplittingSwitch

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] {q : ℕ}

private lemma card_map_block_inter_oldVertices_le (C : ι → Finset α)
    (hC : ∀ i, (C i).card = q) (i : ι) (positive : Bool)
    {s : Finset (Fin q × ZMod (p q))} (hs : s ∈ blocks q positive) :
    (s.map (embedding C hC i) ∩ oldVertices α ι q).card ≤ if positive then 2 else 1 := by
  cases positive
  · obtain ⟨hne, a, d, rfl⟩ := (by simpa [blocks] using hs :
      s ≠ Q₀ q 0 0 ∧ ∃ a d, Q₀ q a d = s)
    exact card_map_Q₀_inter_oldVertices_le_one C hC i a d hne
  · obtain ⟨a, d, rfl⟩ := mem_D₁.mp (by simpa [blocks] using hs)
    exact card_map_Q₁_inter_oldVertices_le_two C hC i a d

private lemma card_splitClique_inter_oldVertices_le_two (C : ι → Finset α)
    (hC : ∀ i, (C i).card = q) {positive : ι → Bool} (b : BlockCopies q positive) :
    (splitClique C hC b ∩ oldVertices α ι q).card ≤ 2 := by
  obtain ⟨i, s, hs⟩ := b
  exact (card_map_block_inter_oldVertices_le C hC i (positive i) hs).trans (by grind)

/-- Opposite signs from one attachment cannot both be near cliques. -/
lemma not_two_le_card_inter_of_opposite_blocks (C : ι → Finset α)
    (hC : ∀ i, (C i).card = q) (i : ι) (positive : Bool)
    {s t : Finset (Fin q × ZMod (p q))} (hs : s ∈ blocks q positive)
    (ht : t ∈ blocks q (!positive))
    (hs₂ : 2 ≤ (s.map (embedding C hC i) ∩ oldVertices α ι q).card) :
    ¬2 ≤ (t.map (embedding C hC i) ∩ oldVertices α ι q).card := by
  have hs₁ := card_map_block_inter_oldVertices_le C hC i positive hs
  have ht₁ := card_map_block_inter_oldVertices_le C hC i (!positive) ht
  cases positive <;> grind

end SimpleGraph.SplittingFamily
