/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Gluing.VertexFamily
public import ExistenceOfSteinerSystems.Switch.Splitting.Basic
import ExistenceOfSteinerSystems.CliqueDecomposition.Map
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Splitting switches attached to an indexed clique family

Each occurrence of a root clique receives a separate splitting switch. Their fresh vertices
are disjoint, even when two occurrences have the same root clique.

## Main definitions

* `SimpleGraph.SplittingFamily.Vertex`: the common vertices of an indexed family of splitting
  switches.
* `SimpleGraph.SplittingFamily.embedding`: the embedding of one splitting switch into the common
  vertex set.

## Main statements

* `SimpleGraph.SplittingFamily.isCliqueDecomposition_map_Q₁`: each attached switch keeps its
  quadratic decomposition.
* `SimpleGraph.SplittingFamily.card_vertex`: the number of common vertices.
-/

public section

namespace SimpleGraph.SplittingFamily

open SplittingSwitch

variable {α ι : Type*} {q : ℕ}

/-- The common ambient vertices for an indexed family of splitting switches. -/
abbrev Vertex (α ι : Type*) (q : ℕ) :=
  VertexFamilyGluing.Vertex α (fun _ : ι ↦ Q₀ q 0 0)

/-- Identify the canonical zero clique with the prescribed root of each copy. -/
@[expose]
noncomputable def rootEmbedding (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    (i : ι) : (Q₀ q 0 0) ↪ α :=
  (Finset.equivOfCardEq ((isNClique_Q₀ q 0 0).card_eq.trans (hC i).symm)).toEmbedding.trans
    (Function.Embedding.subtype (· ∈ C i))

private lemma range_rootEmbedding (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι) :
    Set.range (rootEmbedding C hC i) = (C i : Set α) := by
  simp [rootEmbedding, Set.range_comp]

/-- The embedding of one splitting switch into the common vertex set. -/
@[expose] noncomputable def embedding (C : ι → Finset α) (hC : ∀ i, (C i).card = q)
    (i : ι) : (Fin q × ZMod (p q)) ↪ Vertex α ι q :=
  VertexFamilyGluing.right (fun _ : ι ↦ Q₀ q 0 0) (rootEmbedding C hC) i

/-- The old vertices are included without changing their labels. -/
@[expose] def rootInclusion (α ι : Type*) (q : ℕ) : α ↪ Vertex α ι q :=
  VertexFamilyGluing.left (fun _ : ι ↦ Q₀ q 0 0)

lemma map_zero_eq_map_root (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι) :
    (Q₀ q 0 0).map (embedding C hC i) =
      (C i).map (VertexFamilyGluing.left (fun _ : ι ↦ Q₀ q 0 0)) := by
  exact VertexFamilyGluing.map_root_eq_map_left (rootEmbedding C hC) i
    (range_rootEmbedding C hC i)

private lemma isCliqueDecomposition_map_Q₀ (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι) :
    ((P q).map (embedding C hC i)).IsCliqueDecomposition q
      ((Finset.map (embedding C hC i)) '' {s | ∃ a d, Q₀ q a d = s}) := by
  exact (isCliqueDecomposition_Q₀ q).map (embedding C hC i)

lemma isCliqueDecomposition_map_Q₁ (C : ι → Finset α) (hC : ∀ i, (C i).card = q) (i : ι) :
    ((P q).map (embedding C hC i)).IsCliqueDecomposition q
      ((Finset.map (embedding C hC i)) '' {s | ∃ a d, Q₁ q a d = s}) := by
  exact (isCliqueDecomposition_Q₁ q).map (embedding C hC i)

lemma card_vertex [Fintype α] [Fintype ι] (q : ℕ) :
    Fintype.card (Vertex α ι q) = Fintype.card α + Fintype.card ι * (q * p q - q) := by
  rw [VertexFamilyGluing.card_vertex]
  simp [(isNClique_Q₀ q 0 0).card_eq]

end SimpleGraph.SplittingFamily
