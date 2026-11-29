/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Switch.Splitting.AffineBlocks
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Lemma

/-!
# The two decompositions of the splitting switch

The switch is the complete `q`-partite graph with parts of size `p`. Affine functions and their
translates by the square function give its two decompositions. The field size `p` is the least
prime factor of `q.factorial + 1`, an explicit prime larger than `q`. The switch has `q * p`
vertices and `p ^ 2` cliques in each decomposition.

## Main definitions

* `SimpleGraph.SplittingSwitch.P`: the complete multipartite graph underlying the switch.
* `SimpleGraph.SplittingSwitch.D₀`: the affine blocks of the first decomposition.
* `SimpleGraph.SplittingSwitch.D₁`: the quadratic blocks of the second decomposition.

## Main statements

* `SimpleGraph.SplittingSwitch.isCliqueDecomposition_D₀`,
  `SimpleGraph.SplittingSwitch.isCliqueDecomposition_D₁`: both families decompose the switch.
* `SimpleGraph.SplittingSwitch.card_inter_Q₀_le_one`: every other affine block meets the zero
  block in at most one vertex.
-/

public section

namespace SimpleGraph.SplittingSwitch

/-- The prime used for the finite field in the splitting switch. -/
@[expose] def p (q : ℕ) : ℕ := (q.factorial + 1).minFac

lemma prime_p (q : ℕ) : (p q).Prime := by
  exact Nat.minFac_prime (ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos q)))

lemma lt_p (q : ℕ) : q < p q := by
  apply (Nat.coprime_factorial_iff
    (ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos q)))).mp
  simp

lemma p_le_factorial_add_one (q : ℕ) : p q ≤ q.factorial + 1 := by
  exact Nat.minFac_le (Nat.succ_pos _)

instance (q : ℕ) : Fact (p q).Prime := ⟨prime_p q⟩

/-- The field coordinate of a part of the switch. -/
@[expose] def coordinate (q : ℕ) (i : Fin q) : ZMod (p q) := i.val

lemma coordinate_injective (q : ℕ) : Function.Injective (coordinate q) := by
  intro i j h
  apply Fin.ext
  simpa [coordinate, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt
    (i.isLt.trans (lt_p q)), Nat.mod_eq_of_lt (j.isLt.trans (lt_p q))] using h

/-- The complete multipartite graph underlying the switch. -/
@[expose] def P (q : ℕ) : SimpleGraph (Fin q × ZMod (p q)) :=
  (⊤ : SimpleGraph (Fin q)).comap Prod.fst

/-- The affine blocks of the first decomposition. -/
@[expose] def Q₀ (q : ℕ) (a d : ZMod (p q)) : Finset (Fin q × ZMod (p q)) :=
  affineBlock (coordinate q) 0 a d

/-- The quadratic blocks of the second decomposition. -/
@[expose] def Q₁ (q : ℕ) (a d : ZMod (p q)) : Finset (Fin q × ZMod (p q)) :=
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

private lemma card_vertices_le (q : ℕ) :
    Fintype.card (Fin q × ZMod (p q)) ≤ q * (q.factorial + 1) := by
  simpa using Nat.mul_le_mul_left q (p_le_factorial_add_one q)

/-- Every other affine block meets the distinguished zero block in at most one vertex. -/
lemma card_inter_Q₀_le_one (q : ℕ) (a d : ZMod (p q))
    (h : Q₀ q a d ≠ Q₀ q 0 0) : (Q₀ q a d ∩ Q₀ q 0 0).card ≤ 1 := by
  exact (isCliqueDecomposition_Q₀ q).card_inter_le_one ⟨a, d, rfl⟩ ⟨0, 0, rfl⟩ h

end SimpleGraph.SplittingSwitch
