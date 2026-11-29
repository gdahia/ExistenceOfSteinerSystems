/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SplittingFamily.Basic
import ExistenceOfSteinerSystems.Switch.Splitting.Intersections
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The old vertices of an attached block

A block of an attached switch meets the old vertices in the part of the switch root that
it contains. A quadratic block meets them in at most two vertices, and an affine block
other than the root in at most one. A vertex of the switch root is attached to the old
vertex it represents, and every other vertex is attached to a fresh one.

## Main definitions

* `blockOld`: the old vertices of a block of an attached switch.

## Main statements

* `card_blockOld_le_one`: an affine block other than the root has at most one old vertex.
* `embedding_ne_rootInclusion`: a vertex outside the switch root is attached to a fresh vertex.
-/

public section

namespace SimpleGraph.SplittingFamily

open SplittingSwitch

variable {α ι : Type*} {q : ℕ}

/-- The old vertices of a block of an attached switch. -/
noncomputable def blockOld (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι)
    (s : Finset (Fin q × ZMod (p q))) : Finset (Vertex α ι q) :=
  (s ∩ Q₀ q 0 0).map (embedding C hC i)

/-- The old vertices of a quadratic block number at most two. -/
private lemma card_blockOld_le_two (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι)
    {a d : ZMod (p q)} : (blockOld C hC i (Q₁ q a d)).card ≤ 2 := by
  classical
  rw [blockOld, Finset.card_map]
  exact card_inter_Q₁_Q₀_le_two q a d

/-- The old vertices of an affine block other than the root number at most one. -/
lemma card_blockOld_le_one (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι)
    {a d : ZMod (p q)} (hne : Q₀ q a d ≠ Q₀ q 0 0) :
    (blockOld C hC i (Q₀ q a d)).card ≤ 1 := by
  classical
  rw [blockOld, Finset.card_map]
  exact card_inter_Q₀_le_one q a d hne

/-- A vertex of the switch root is attached to the old vertex it represents. -/
private lemma embedding_eq_rootInclusion_iff (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι)
    {w : Fin q × ZMod (p q)} {x : α} (hw : w ∈ Q₀ q 0 0) :
    embedding C hC i w = rootInclusion α ι q x ↔
      rootEmbedding C hC i ⟨w, hw⟩ = x := by
  classical
  have h' : embedding C hC i w =
      rootInclusion α ι q (rootEmbedding C hC i ⟨w, hw⟩) := by
    rw [embedding, rootInclusion]
    exact VertexFamilyGluing.right_of_mem (rootEmbedding C hC) i hw
  constructor
  · intro h
    exact (rootInclusion α ι q).injective (h'.symm.trans h)
  · intro h
    exact h'.trans (congrArg (rootInclusion α ι q) h)

/-- A vertex outside the switch root is attached to a fresh vertex. -/
lemma embedding_ne_rootInclusion (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι)
    {w : Fin q × ZMod (p q)} {x : α} (hw : w ∉ Q₀ q 0 0) :
    embedding C hC i w ≠ rootInclusion α ι q x := by
  classical
  have h' : embedding C hC i w = Sum.inr ⟨i, ⟨w, hw⟩⟩ := by
    rw [embedding]
    simp [VertexFamilyGluing.right, hw]
  intro h
  rw [h'] at h
  have hinl : (rootInclusion α ι q) x = Sum.inl x := rfl
  rw [hinl] at h
  exact (Sum.inl_ne_inr h.symm).elim

end SimpleGraph.SplittingFamily
