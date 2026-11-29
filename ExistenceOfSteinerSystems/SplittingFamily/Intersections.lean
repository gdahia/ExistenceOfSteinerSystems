/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SplittingFamily.Basic
import ExistenceOfSteinerSystems.Gluing.GraphFamily
import ExistenceOfSteinerSystems.Switch.Splitting.Intersections
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Old vertices and edges in an attached splitting family

Quadratic blocks meet the old vertices in at most two vertices. Other affine blocks meet
them in at most one. Distinct attachments have disjoint edges outside the old vertices.

## Main definitions

* `oldVertices`: the vertices present before attaching the switches.

## Main statements

* `card_map_Q₁_inter_oldVertices_le_two`: a quadratic block has at most two old vertices.
* `card_map_Q₀_inter_oldVertices_le_one`: an affine block other than the root has at most one.
-/

public section

namespace SimpleGraph.SplittingFamily

open SplittingSwitch

variable {α ι : Type*} [Fintype α] {q : ℕ}

/-- The finite set of vertices present before attaching the switches. -/
@[expose]
def oldVertices (α ι : Type*) [Fintype α] (q : ℕ) : Finset (Vertex α ι q) :=
  Finset.univ.map (rootInclusion α ι q)

private lemma disjoint_sdiff_cliqueGraph_oldVertices (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    {i j : ι} (hij : i ≠ j) :
    Disjoint (((P q).map (embedding C hC i)) \ cliqueGraph (oldVertices α ι q))
      (((P q).map (embedding C hC j)) \ cliqueGraph (oldVertices α ι q)) := by
  simpa [oldVertices, rootInclusion, embedding] using
    VertexFamilyGluing.disjoint_sdiff_cliqueGraph_range_left (rootEmbedding C hC) (P q) (P q) hij

variable [DecidableEq α] [DecidableEq ι]

private lemma card_inter_oldVertices (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    (i : ι) (b : Finset (Fin q × ZMod (p q))) :
    (b.map (embedding C hC i) ∩ oldVertices α ι q).card = (b ∩ Q₀ q 0 0).card := by
  classical
  simpa [oldVertices, rootInclusion, embedding, ← Finset.filter_mem_eq_inter,
    Finset.mem_map, Set.mem_range] using
    VertexFamilyGluing.card_filter_map_range_left (rootEmbedding C hC) i b

lemma card_map_Q₁_inter_oldVertices_le_two (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    (i : ι) (a d : ZMod (p q)) :
    ((Q₁ q a d).map (embedding C hC i) ∩ oldVertices α ι q).card ≤ 2 := by
  rw [card_inter_oldVertices]
  exact card_inter_Q₁_Q₀_le_two q a d

lemma card_map_Q₀_inter_oldVertices_le_one (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    (i : ι) (a d : ZMod (p q)) (hne : Q₀ q a d ≠ Q₀ q 0 0) :
    ((Q₀ q a d).map (embedding C hC i) ∩ oldVertices α ι q).card ≤ 1 := by
  rw [card_inter_oldVertices]
  exact card_inter_Q₀_le_one q a d hne

end SimpleGraph.SplittingFamily
