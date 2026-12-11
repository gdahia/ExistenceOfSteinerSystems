/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Gluing.Vertex
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraph
public import ExistenceOfSteinerSystems.Switch.Splitting.Basic
import ExistenceOfSteinerSystems.Gluing.Graph
import Mathlib.Tactic.Lemma

/-!
# The cancellation switch

Two splitting switches are glued along a quadratic block in the first copy and the zero
block in the second. The quadratic `x ^ 2 - x` selects the two common root vertices.

## Main definitions

* `SimpleGraph.CancellationSwitch.Vertex`: the finite vertex set of the cancellation switch.
* `SimpleGraph.CancellationSwitch.T`: the union of the two splitting switches.
* `SimpleGraph.CancellationSwitch.Qplus`, `SimpleGraph.CancellationSwitch.Qminus`: the positive
  and negative roots.

## Main statements

* `SimpleGraph.CancellationSwitch.card_vertex`: gluing the two switches identifies exactly one
  block of size `q`.
-/

public section

namespace SimpleGraph.CancellationSwitch

open SplittingSwitch

/-- The quadratic block shared by the two splitting switches. -/
@[expose] def C (q : ℕ) := Q₁ q 0 (-1)

/-- The zero block in the second copy is identified with the quadratic block in the first. -/
@[expose] def rootEmbedding (q : ℕ) : (Q₀ q 0 0) ↪ (Fin q × ZMod (p q)) where
  toFun := fun ⟨(i, _), _⟩ ↦ (i, coordinate q i ^ 2 - coordinate q i)
  inj' := by
    rintro ⟨⟨i, y⟩, hi⟩ ⟨⟨j, z⟩, hj⟩ h
    simp only [mem_Q₀, zero_mul, add_zero] at hi hj
    grind

private lemma range_rootEmbedding (q : ℕ) : Set.range (rootEmbedding q) = (C q : Set _) := by
  ext ⟨i, y⟩
  constructor
  · rintro ⟨⟨⟨j, z⟩, hj⟩, h⟩
    simp only [rootEmbedding, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [C, sub_eq_add_neg]
  · intro h
    simp only [Finset.mem_coe, C, mem_Q₁, add_zero, neg_one_mul] at h
    refine ⟨⟨(i, 0), by simp⟩, ?_⟩
    simpa [rootEmbedding, sub_eq_add_neg] using h.symm

/-- The finite vertex set of the cancellation switch. -/
abbrev Vertex (q : ℕ) := VertexGluing.Vertex (Fin q × ZMod (p q)) (Q₀ q 0 0)

/-- The embedding of the first splitting switch. -/
@[expose] def left (q : ℕ) : (Fin q × ZMod (p q)) ↪ Vertex q := VertexGluing.left (Q₀ q 0 0)

/-- The embedding of the second splitting switch. -/
@[expose] def right (q : ℕ) : (Fin q × ZMod (p q)) ↪ Vertex q :=
  VertexGluing.right (Q₀ q 0 0) (rootEmbedding q)

/-- The union of the two splitting switches. -/
@[expose] def T (q : ℕ) : SimpleGraph (Vertex q) := (P q).map (left q) ⊔ (P q).map (right q)

/-- The positive root is the zero block in the first copy. -/
@[expose] def Qplus (q : ℕ) := (Q₀ q 0 0).map (left q)

/-- The negative root is the quadratic block in the second copy. -/
@[expose] def Qminus (q : ℕ) := (C q).map (right q)

lemma map_zero_right_eq_map_C_left (q : ℕ) :
    (Q₀ q 0 0).map (right q) = (C q).map (left q) := by
  ext v
  constructor
  · intro hv
    obtain ⟨⟨i, y⟩, hi, rfl⟩ := Finset.mem_map.mp hv
    rw [right, VertexGluing.right_of_mem (rootEmbedding q) hi]
    apply Finset.mem_map.mpr
    refine ⟨rootEmbedding q ⟨(i, y), hi⟩, ?_, rfl⟩
    rw [← Finset.mem_coe, ← range_rootEmbedding]
    exact ⟨⟨(i, y), hi⟩, rfl⟩
  · intro hmem
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hmem
    change w ∈ (C q : Set _) at hw
    rw [← range_rootEmbedding] at hw
    obtain ⟨⟨w, hw⟩, rfl⟩ := hw
    exact Finset.mem_map.mpr ⟨w, hw, VertexGluing.right_of_mem (rootEmbedding q) hw⟩

lemma inf_map_eq_cliqueGraph (q : ℕ) :
    (P q).map (left q) ⊓ (P q).map (right q) =
      cliqueGraph ((Q₀ q 0 0).map (right q)) := by
  apply VertexGluing.inf_map_eq_cliqueGraph
  · rw [range_rootEmbedding]
    exact (isNClique_Q₁ (q := q) 0 (-1)).isClique
  · exact (isNClique_Q₀ (q := q) 0 0).isClique

/-- Gluing the two switches identifies exactly one block of size `q`. -/
lemma card_vertex (q : ℕ) :
    Fintype.card (Vertex q) = q * p q + (q * p q - q) := by
  rw [VertexGluing.card_vertex, (isNClique_Q₀ (q := q) 0 0).card_eq]
  simp

lemma card_vertex_le (q : ℕ) :
    Fintype.card (Vertex q) ≤ 2 * (q * (q.factorial + 1)) := by
  rw [card_vertex]
  have hp := Nat.mul_le_mul_left q (p_le_factorial_add_one q)
  grind

end SimpleGraph.CancellationSwitch
