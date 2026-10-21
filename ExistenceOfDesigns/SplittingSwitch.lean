/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.AffineBlocks
public import ExistenceOfDesigns.SwitchParameters
public import Mathlib.Algebra.Field.ZMod

/-!
# The two decompositions of the splitting switch

The switch is the complete $q$-partite graph with parts of size $p$.
Affine functions and their translates by the square function give its two decompositions.
The field size is the least prime factor of $q!+1$.
-/

@[expose] public section

namespace SimpleGraph.SplittingSwitch

instance (q : ℕ) : Fact (p q).Prime := ⟨prime_p q⟩

/-- The field coordinate of a part of the switch. -/
def coordinate (q : ℕ) (i : Fin q) : ZMod (p q) := i.val

lemma coordinate_injective (q : ℕ) : Function.Injective (coordinate q) := by
  intro i j h
  apply Fin.ext
  simpa [coordinate, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt
    (i.isLt.trans (lt_p q)), Nat.mod_eq_of_lt (j.isLt.trans (lt_p q))] using h

/-- The complete multipartite graph underlying the switch. -/
def P (q : ℕ) : SimpleGraph (Fin q × ZMod (p q)) :=
  (⊤ : SimpleGraph (Fin q)).comap Prod.fst

/-- The affine blocks of the first decomposition. -/
def Q₀ (q : ℕ) (a d : ZMod (p q)) : Finset (Fin q × ZMod (p q)) :=
  affineBlock (coordinate q) 0 a d

/-- The quadratic blocks of the second decomposition. -/
def Q₁ (q : ℕ) (a d : ZMod (p q)) : Finset (Fin q × ZMod (p q)) :=
  affineBlock (coordinate q) (fun i ↦ coordinate q i ^ 2) a d

@[simp] lemma mem_Q₀ (q : ℕ) (a d : ZMod (p q)) (i : Fin q) (y : ZMod (p q)) :
    (i, y) ∈ Q₀ q a d ↔ y = a + d * coordinate q i := by
  simp [Q₀]

@[simp] lemma mem_Q₁ (q : ℕ) (a d : ZMod (p q)) (i : Fin q) (y : ZMod (p q)) :
    (i, y) ∈ Q₁ q a d ↔ y = coordinate q i ^ 2 + a + d * coordinate q i := by
  simp [Q₁]

lemma isNClique_Q₀ (q : ℕ) (a d : ZMod (p q)) : (P q).IsNClique q (Q₀ q a d) := by
  simpa [P, Q₀] using isNClique_affineBlock (coordinate q) 0 a d

lemma isNClique_Q₁ (q : ℕ) (a d : ZMod (p q)) : (P q).IsNClique q (Q₁ q a d) := by
  simpa [P, Q₁] using isNClique_affineBlock (coordinate q)
    (fun i ↦ coordinate q i ^ 2) a d

lemma isCliqueDecomposition_Q₀ (q : ℕ) :
    (P q).IsCliqueDecomposition q {s | ∃ a d, Q₀ q a d = s} := by
  simpa [P, Q₀] using isCliqueDecomposition_affineBlocks (coordinate_injective q) 0

lemma isCliqueDecomposition_Q₁ (q : ℕ) :
    (P q).IsCliqueDecomposition q {s | ∃ a d, Q₁ q a d = s} := by
  simpa [P, Q₁] using isCliqueDecomposition_affineBlocks (coordinate_injective q)
    (fun i ↦ coordinate q i ^ 2)

/-- The finite family of affine blocks. -/
def D₀ (q : ℕ) : Finset (Finset (Fin q × ZMod (p q))) :=
  Finset.univ.image (fun (a, d) ↦ Q₀ q a d)

/-- The finite family of quadratic blocks. -/
def D₁ (q : ℕ) : Finset (Finset (Fin q × ZMod (p q))) :=
  Finset.univ.image (fun (a, d) ↦ Q₁ q a d)

@[simp] lemma mem_D₀ {q : ℕ} {s : Finset (Fin q × ZMod (p q))} :
    s ∈ D₀ q ↔ ∃ a d, Q₀ q a d = s := by
  simp [D₀]

@[simp] lemma mem_D₁ {q : ℕ} {s : Finset (Fin q × ZMod (p q))} :
    s ∈ D₁ q ↔ ∃ a d, Q₁ q a d = s := by
  simp [D₁]

lemma card_D₀_le (q : ℕ) : (D₀ q).card ≤ p q ^ 2 := by
  unfold D₀
  apply Finset.card_image_le.trans
  simp [sq]

lemma card_D₁_le (q : ℕ) : (D₁ q).card ≤ p q ^ 2 := by
  unfold D₁
  apply Finset.card_image_le.trans
  simp [sq]

lemma isCliqueDecomposition_D₀ (q : ℕ) : (P q).IsCliqueDecomposition q (D₀ q) := by
  convert isCliqueDecomposition_Q₀ q using 1
  ext s
  simp

lemma isCliqueDecomposition_D₁ (q : ℕ) : (P q).IsCliqueDecomposition q (D₁ q) := by
  convert isCliqueDecomposition_Q₁ q using 1
  ext s
  simp

lemma card_vertices_le (q : ℕ) :
    Fintype.card (Fin q × ZMod (p q)) ≤ q * (q.factorial + 1) := by
  simpa using Nat.mul_le_mul_left q (p_le_factorial_add_one q)

/-- Every other affine block meets the distinguished zero block in at most one vertex. -/
lemma card_inter_Q₀_le_one (q : ℕ) (a d : ZMod (p q))
    (h : Q₀ q a d ≠ Q₀ q 0 0) : (Q₀ q a d ∩ Q₀ q 0 0).card ≤ 1 := by
  exact (isCliqueDecomposition_Q₀ q).card_inter_le_one ⟨a, d, rfl⟩ ⟨0, 0, rfl⟩ h

end SimpleGraph.SplittingSwitch
