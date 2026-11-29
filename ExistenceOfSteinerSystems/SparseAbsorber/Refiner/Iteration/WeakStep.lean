/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Global
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Existence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The finite weak refine-down interface

A step halves the vertex set supporting the remainder. Its auxiliary degree
is bounded by a constant multiple of the current maximum degree plus one.
Fresh labels are explicitly separated from every pre-existing label. The constant of the step is
the explicit `weakRefinementConstant k ≤ 2 ^ (8 * k ^ 2)`, above the pool size `8 * k + 8`.

## Main definitions

* `WeakPairRefineDownStep`: the weak pair refinement assertion above a pool-size threshold.
* `weakRefinementConstant`: the degree and participation constant of the weak refinement step.
* `HasWeakPairRefineDown`: the weak pair refinement step with the constant
  `weakRefinementConstant k` above the pool size `8 * k + 8`.

## Main statements

* `weakRefinementConstant_add_two_le`: `weakRefinementConstant k + 2 ≤ 2 ^ (8 * k ^ 2)`.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

/-- The weak pair refinement assertion above a prescribed pool-size threshold. -/
@[expose] def WeakPairRefineDownStep (k C s₀ : ℕ) : Prop :=
    ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
      (p : ι → Finset α) (X : Finset ι) (S : Finset α) (d : ℕ),
      s₀ ≤ S.card →
      (∀ i ∈ X, p i ∈ S.powersetCard 2) →
      (∀ e, (X.filter (p · = e)).card ≤ multiplicityPacketSize k) →
      (∀ v, labeledPairDegree p X v ≤ d) →
      ∃ m : ℕ, ∃ p' : (ι ⊕ Fin m) → Finset α,
      ∃ R Y : Finset (ι ⊕ Fin m), ∃ H : Finset (Finset (ι ⊕ Fin m)),
      ∃ Z : Finset α,
        (∀ i, p' (Sum.inl i) = p i) ∧
        (∀ i ∈ R, ∃ j, i = Sum.inr j) ∧
        IsLabeledPairRefinerWithRemainder k p' R (X.map Function.Embedding.inl) Y H ∧
        HasRefinementParticipation C R (X.map Function.Embedding.inl) Y H ∧
        (∀ i ∈ X.map Function.Embedding.inl ∪ R, p' i ∈ S.powersetCard 2) ∧
        Z ⊆ S ∧ Z.card ≤ S.card / 2 ∧
        (∀ i ∈ Y, p' i ⊆ Z) ∧
        (∀ e, (Y.filter (p' · = e)).card ≤ multiplicityPacketSize k) ∧
        (∀ v, labeledPairDegree p' R v ≤ C * (d + 1))

/-- The degree and participation constant of the weak refinement step. It collects the
remainder degree `E` of the edge pushes, the star-phase constant `T`, the multiplicity packets
of size `q`, and the participation bound of the parallel-class refinement. -/
@[expose] def weakRefinementConstant (k : ℕ) : ℕ :=
  let q := multiplicityPacketSize k
  let T := starPhaseConstant k
  let E := q * (k - 1) * (8 * (k - 2) + 2)
  E + 10 * T * (E + 2) + q * (E + 1 + 10 * T * (E + 2)) + (k.choose 2 + 1) + T +
    2 * 2 ^ (2 * q + 1) + 1

/-- The weak pair refinement step with the constant `weakRefinementConstant k` above the pool
size `8 * k + 8`. -/
@[expose] def HasWeakPairRefineDown (k : ℕ) : Prop :=
  WeakPairRefineDownStep k (weakRefinementConstant k) (8 * k + 8)

lemma weakRefinementConstant_pos (k : ℕ) : 0 < weakRefinementConstant k :=
  Nat.succ_pos _

/-- A crude bound on the constant of the weak refinement step. -/
lemma weakRefinementConstant_add_two_le {k : ℕ} (hk : 3 ≤ k) :
    weakRefinementConstant k + 2 ≤ 2 ^ (8 * k ^ 2) := by
  have hq : multiplicityPacketSize k + 1 ≤ k ^ 2 := by
    grw [multiplicityPacketSize_le k hk]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hy : k ^ 2 < 2 ^ k ^ 2 := Nat.lt_two_pow_self
  have hy₉ : 2 ^ 9 ≤ 2 ^ k ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hE : multiplicityPacketSize k * (k - 1) * (8 * (k - 2) + 2) ≤ 8 * (2 ^ k ^ 2) ^ 2 := by
    calc
      _ ≤ k ^ 2 * k * (8 * k) := by gcongr <;> omega
      _ = 8 * (k ^ 2) ^ 2 := by ring
      _ ≤ _ := by grw [hy.le]
  have hT : starPhaseConstant k ≤ (2 ^ k ^ 2) ^ 3 := by
    grw [starPhaseConstant_le hk, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hB : 2 * 2 ^ (2 * multiplicityPacketSize k + 1) ≤ (2 ^ k ^ 2) ^ 2 := by
    rw [← pow_succ', ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hc : k.choose 2 + 1 ≤ 2 ^ k ^ 2 := by grw [Nat.choose_le_pow]; exact hy
  unfold weakRefinementConstant
  dsimp only
  grw [hE, hT, hB, hc, (by omega : multiplicityPacketSize k ≤ 2 ^ k ^ 2)]
  rw [mul_comm 8 (k ^ 2), pow_mul]
  generalize 2 ^ k ^ 2 = y at hy₉
  have hy₁ : 1 ≤ y := le_trans (by norm_num) hy₉
  have hy₈ : 2 ^ 9 * y ^ 6 ≤ y ^ 8 := by
    grw [hy₉, ← pow_succ']
    exact Nat.pow_le_pow_right hy₁ (by norm_num)
  have := fun i (hi : i ≤ 6) ↦ Nat.pow_le_pow_right hy₁ hi
  ring_nf
  linarith [this 0 (by norm_num), this 1 (by norm_num), this 2 (by norm_num),
    this 3 (by norm_num), this 4 (by norm_num), this 5 (by norm_num)]

end ExistenceOfSteinerSystems
