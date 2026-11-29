/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Switch.Cancellation.Basic
import ExistenceOfSteinerSystems.Switch.Cancellation.Decompositions
import Mathlib.Tactic.Lemma

/-!
# The roots of the cancellation switch

The two roots meet at the zeros of `x ^ 2 - x`. The gluing introduces no additional edges between
the two roots.

## Main statements

* `Qplus_inter_Qminus`: the two roots share exactly the vertices at coordinates zero and one.
* `inf_cliqueGraph_union_roots`: on the union of the roots, the switch has exactly the edges of
  the two roots.
-/

public section

namespace SimpleGraph.CancellationSwitch

open SplittingSwitch

lemma right_eq_left_iff (q : ℕ) (i j : Fin q) (y z : ZMod (p q)) :
    right q (i, y) = left q (j, z) ↔
      y = 0 ∧ i = j ∧ coordinate q i ^ 2 - coordinate q i = z := by
  rw [right, left, VertexGluing.right_eq_left_iff]
  simp [rootEmbedding, and_left_comm]

@[simp] private lemma left_mem_Qplus_iff (q : ℕ) (i : Fin q) (y : ZMod (p q)) :
    left q (i, y) ∈ Qplus q ↔ y = 0 := by
  simp [Qplus]

@[simp] private lemma right_mem_Qminus_iff (q : ℕ) (i : Fin q) (y : ZMod (p q)) :
    right q (i, y) ∈ Qminus q ↔ y = coordinate q i ^ 2 - coordinate q i := by
  simp [Qminus, C, sub_eq_add_neg]

private lemma left_mem_Qminus_iff (q : ℕ) (i : Fin q) (y : ZMod (p q)) :
    left q (i, y) ∈ Qminus q ↔ y = 0 ∧ coordinate q i ^ 2 - coordinate q i = 0 := by
  simp only [Qminus, Finset.mem_map, Prod.exists, C, mem_Q₁, right_eq_left_iff,
    add_zero, neg_one_mul]
  grind

private lemma right_mem_Qplus_iff (q : ℕ) (i : Fin q) (y : ZMod (p q)) :
    right q (i, y) ∈ Qplus q ↔ y = 0 ∧ coordinate q i ^ 2 - coordinate q i = 0 := by
  simp only [Qplus, Finset.mem_map, Prod.exists, mem_Q₀, zero_mul, add_zero]
  constructor
  · rintro ⟨j, z, rfl, h⟩
    obtain ⟨hy, hij, hp⟩ := (right_eq_left_iff q i j y 0).mp h.symm
    exact ⟨hy, hp⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨i, 0, rfl, ((right_eq_left_iff q i i 0 0).mpr ⟨rfl, rfl, hp⟩).symm⟩

private lemma coordinate_sq_sub_eq_zero_iff (q : ℕ) (i : Fin q) :
    coordinate q i ^ 2 - coordinate q i = 0 ↔ i.val = 0 ∨ i.val = 1 := by
  rw [pow_two, ← mul_sub_one, mul_eq_zero, sub_eq_zero]
  simpa [coordinate, Nat.mod_eq_of_lt (i.isLt.trans (lt_p q)),
    Nat.mod_eq_of_lt (prime_p q).one_lt] using
    or_congr (ZMod.natCast_eq_natCast_iff' i.val 0 (p q))
      (ZMod.natCast_eq_natCast_iff' i.val 1 (p q))

/-- The two root cliques share precisely the vertices at coordinates zero and one. -/
lemma Qplus_inter_Qminus (q : ℕ) (hq : 2 ≤ q) :
    Qplus q ∩ Qminus q =
      {left q (⟨0, by grind⟩, 0), left q (⟨1, by grind⟩, 0)} := by
  ext v
  constructor
  · intro hv
    obtain ⟨hp, hm⟩ := Finset.mem_inter.mp hv
    obtain ⟨⟨i, y⟩, hi, rfl⟩ := Finset.mem_map.mp hp
    simp only [mem_Q₀, zero_mul, add_zero] at hi
    subst y
    rw [left_mem_Qminus_iff, coordinate_sq_sub_eq_zero_iff] at hm
    grind
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;>
      simp [left_mem_Qminus_iff, coordinate]

lemma card_Qplus_inter_Qminus (q : ℕ) (hq : 2 ≤ q) :
    (Qplus q ∩ Qminus q).card = 2 := by
  rw [Qplus_inter_Qminus q hq]
  simp

private lemma left_mem_union_roots_iff (q : ℕ) (v : Fin q × ZMod (p q)) :
    left q v ∈ Qplus q ∪ Qminus q ↔ left q v ∈ Qplus q := by
  obtain ⟨i, y⟩ := v
  simp only [Finset.mem_union, left_mem_Qplus_iff, left_mem_Qminus_iff]
  grind

private lemma right_mem_union_roots_iff (q : ℕ) (v : Fin q × ZMod (p q)) :
    right q v ∈ Qplus q ∪ Qminus q ↔ right q v ∈ Qminus q := by
  obtain ⟨i, y⟩ := v
  simp only [Finset.mem_union, right_mem_Qplus_iff, right_mem_Qminus_iff]
  grind

/-- On the union of the roots, the switch has exactly the edges of the two root cliques. -/
lemma inf_cliqueGraph_union_roots (q : ℕ) :
    T q ⊓ cliqueGraph (Qplus q ∪ Qminus q : Finset _) =
      cliqueGraph (Qplus q) ⊔ cliqueGraph (Qminus q) := by
  ext x y
  constructor
  · rintro ⟨hxy, hroot⟩
    obtain ⟨hne, hx, hy⟩ := cliqueGraph_adj.mp hroot
    rcases hxy with hxy | hxy
    · obtain ⟨u, v, _, rfl, rfl⟩ := (map_adj (left q) (P q) x y).mp hxy
      left
      exact cliqueGraph_adj.mpr ⟨hne, (left_mem_union_roots_iff q u).mp hx,
        (left_mem_union_roots_iff q v).mp hy⟩
    · obtain ⟨u, v, _, rfl, rfl⟩ := (map_adj (right q) (P q) x y).mp hxy
      right
      exact cliqueGraph_adj.mpr ⟨hne, (right_mem_union_roots_iff q u).mp hx,
        (right_mem_union_roots_iff q v).mp hy⟩
  · intro hxy
    rcases hxy with hxy | hxy
    · obtain ⟨hne, hx, hy⟩ := cliqueGraph_adj.mp hxy
      exact ⟨(isNClique_Qplus q).isClique hx hy hne,
        cliqueGraph_adj.mpr ⟨hne, Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩⟩
    · obtain ⟨hne, hx, hy⟩ := cliqueGraph_adj.mp hxy
      exact ⟨(isNClique_Qminus q).isClique hx hy hne,
        cliqueGraph_adj.mpr ⟨hne, Finset.mem_union_right _ hx, Finset.mem_union_right _ hy⟩⟩

end SimpleGraph.CancellationSwitch
