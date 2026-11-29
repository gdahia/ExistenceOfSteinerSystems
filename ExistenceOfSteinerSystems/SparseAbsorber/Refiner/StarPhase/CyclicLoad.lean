/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Load
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Map
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Placement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Summing vertex loads in the cyclic placement of stars

## Main statements

* `starPhasePlacement_weighted_load_le`: the vertex loads sum to a constant multiple of the
  original degree plus the average placement load.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type} [DecidableEq α] {U W : Finset α} {s : ℕ}

private lemma starPhaseWeight_split {m q : ℕ} (c : α) (f : MatchingTemplateVertex m q → α)
    (v : α) :
    (∑ a ∈ univ.filter (starVertexMap c f · = v), starPhaseVertexWeight m a) =
      (if c = v then m else 0) +
      (univ.filter (fun j : Fin m => f (Sum.inl j) = v)).card +
      (univ.filter (fun j : Fin m × Fin q => f (Sum.inr j) = v)).card := by
  rw [sum_filter, Fintype.sum_option]
  change (if c = v then m else 0) +
    (∑ a : MatchingTemplateVertex m q, if f a = v then 1 else 0) = _
  rw [Fintype.sum_sum_type]
  simp only [sum_boole, Nat.cast_id]
  omega

private lemma starPhaseCenter_load_le (m : Fin s → ℕ) (c : Fin s ↪ α) (d : α → ℕ)
    (hm : ∀ i, m i ≤ d (c i)) (v : α) :
    (∑ i, if c i = v then m i else 0) ≤ d v := by
  classical
  by_cases hv : ∃ i, c i = v
  · obtain ⟨i, rfl⟩ := hv
    simpa only [c.injective.eq_iff, sum_ite_eq', mem_univ, ite_true] using hm i
  · have hne : ∀ i, c i ≠ v := fun i hi => hv ⟨i, hi⟩
    simp [hne]

private lemma starPhasePlacement_fresh_load (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U) (v : α) :
    (∑ i, (univ.filter (fun j : Fin (m i) × Fin q =>
      starPhasePlacement hUW hW m q old i (Sum.inr j) = v)).card) ≤
      (∑ i, m i * q) / W.card + 1 := by
  classical
  by_cases hv : v ∈ W
  · let w : Fin W.card := W.equivFin ⟨v, hv⟩
    let T : Finset (Σ i, Fin (m i) × Fin q) := univ.sigma (fun i =>
      univ.filter (fun j => starPhasePlacement hUW hW m q old i (Sum.inr j) = v))
    let f : (Σ i, Fin (m i) × Fin q) ≃ (Σ i, Fin (m i * q)) :=
      Equiv.sigmaCongrRight (fun _ => finProdFinEquiv)
    have hsub : T.map f.toEmbedding ⊆ univ.filter
        (fun x => cyclicRequestMap hW (fun i => m i * q) x.1 x.2 = w) := by
      intro x hx
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_map.mp hx
      have hj : starPhasePlacement hUW hW m q old i (Sum.inr j) = v :=
        (mem_filter.mp (mem_sigma.mp hij).2).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change cyclicRequestMap hW (fun i => m i * q) i (finProdFinEquiv j) = w
      apply W.equivFin.symm.injective
      apply Subtype.ext
      change ((W.equivFin).symm
        (cyclicRequestMap hW (fun i => m i * q) i (finProdFinEquiv j))).val = v at hj
      simpa only [w, Equiv.symm_apply_apply] using hj
    have hcard := (card_le_card hsub).trans (cyclicRequestMap_load hW (fun i => m i * q) w)
    simpa only [card_map, T, card_sigma] using hcard
  · have hempty (i : Fin s) : univ.filter (fun j : Fin (m i) × Fin q =>
        starPhasePlacement hUW hW m q old i (Sum.inr j) = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have heq := (mem_filter.mp hj).2
      have hmem : starPhasePlacement hUW hW m q old i (Sum.inr j) ∈ W :=
        ((W.equivFin).symm _).property
      exact hv (heq ▸ hmem)
    simp only [hempty, card_empty, sum_const_zero]
    exact Nat.zero_le _

private lemma mul_div_upper_bound (a q b : ℕ) (hb : 0 < b) :
    (a * q) / b ≤ q * (a / b + 1) := by
  have ha : a ≤ b * (a / b + 1) := by
    have hmod := Nat.mod_lt a hb
    have heq := Nat.mod_add_div a b
    nlinarith
  apply Nat.div_le_of_le_mul
  nlinarith [Nat.mul_le_mul_right q ha]

/-- Center loads, original leaf loads, and cyclic fresh-leaf loads sum to a constant
multiple of the original degree plus the average placement load. -/
theorem starPhasePlacement_weighted_load_le (hUW : Disjoint U W) (hW : 0 < W.card)
    (m : Fin s → ℕ) (q : ℕ) (old : ∀ i, Fin (m i) → U)
    (c : Fin s ↪ α) (d : α → ℕ) (Xcard : ℕ)
    (hsum : ∑ i, m i ≤ Xcard) (hm : ∀ i, m i ≤ d (c i))
    (hold : ∀ v, (∑ i, (univ.filter (fun j => (old i j : α) = v)).card) ≤ d v)
    (v : α) :
    (∑ i, ∑ a ∈ univ.filter
      (starVertexMap (c i) (starPhasePlacement hUW hW m q old i) · = v),
      starPhaseVertexWeight (m i) a) ≤
        (q + 2) * (d v + Xcard / W.card + 1) := by
  classical
  have hc := starPhaseCenter_load_le m c d hm v
  have ho := hold v
  have hf := starPhasePlacement_fresh_load hUW hW m q old v
  have htotal : (∑ i, m i * q) / W.card ≤ q * (Xcard / W.card + 1) := by
    rw [← sum_mul]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_right q hsum)).trans
      (mul_div_upper_bound Xcard q W.card hW)
  have heq : (∑ i, ∑ a ∈ univ.filter
      (starVertexMap (c i) (starPhasePlacement hUW hW m q old i) · = v),
      starPhaseVertexWeight (m i) a) =
      (∑ i, if c i = v then m i else 0) +
      (∑ i, (univ.filter (fun j => (old i j : α) = v)).card) +
      (∑ i, (univ.filter (fun j : Fin (m i) × Fin q =>
        starPhasePlacement hUW hW m q old i (Sum.inr j) = v)).card) := by
    simp_rw [starPhaseWeight_split, starPhasePlacement_old]
    rw [sum_add_distrib, sum_add_distrib]
    rfl
  rw [heq]
  calc
    _ ≤ d v + d v + ((∑ i, m i * q) / W.card + 1) :=
      Nat.add_le_add (Nat.add_le_add hc ho) hf
    _ ≤ d v + d v + (q * (Xcard / W.card + 1) + 1) :=
      Nat.add_le_add_left (Nat.add_le_add_right htotal 1) _
    _ ≤ (d v + d v + (q * (Xcard / W.card + 1) + 1)) +
        (q * d v + 2 * (Xcard / W.card) + 1) := Nat.le_add_right _ _
    _ = _ := by ring

end ExistenceOfSteinerSystems
