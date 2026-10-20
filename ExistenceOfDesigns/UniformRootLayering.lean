/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop

/-! # Partitioning a bounded-support family into layers of small incidence -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma sum_colored_root_incidence (I : Finset ι) (root : ι → Finset α)
    {q : ℕ} (color : ι → Fin q) (s : Finset α) :
    ∑ a : Fin q, (I.filter (fun i => color i = a ∧ s ⊆ root i)).card =
      (I.filter (fun i => s ⊆ root i)).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hs : s ⊆ root i <;> simp [hs]

omit [DecidableEq ι] in
lemma exists_root_color (I : Finset ι) (root : ι → Finset α) (R : Finset α)
    (d D T q : ℕ) (color : ι → Fin q)
    (hD : ∀ s, s.card = d → (I.filter (fun i => s ⊆ root i)).card ≤ D)
    (hbudget : R.card.choose d * D < q * T) :
    ∃ a : Fin q, ∀ s ∈ R.powersetCard d,
      (I.filter (fun i => color i = a ∧ s ⊆ root i)).card < T := by
  classical
  by_contra! h
  choose bad hbad hload using h
  have hsum : q * T ≤ ∑ a : Fin q, ∑ s ∈ R.powersetCard d,
      (I.filter (fun i => color i = a ∧ s ⊆ root i)).card := by
    calc
      _ = ∑ _a : Fin q, T := by simp
      _ ≤ _ := sum_le_sum (fun a _ => (hload a).trans
        (single_le_sum
          (f := fun s : Finset α =>
            (I.filter (fun i => color i = a ∧ s ⊆ root i)).card)
          (fun _ _ => Nat.zero_le _) (hbad a)))
  rw [sum_comm] at hsum
  have hupper : (∑ s ∈ R.powersetCard d, ∑ a : Fin q,
      (I.filter (fun i => color i = a ∧ s ⊆ root i)).card) ≤ R.card.choose d * D := by
    calc
      _ = ∑ s ∈ R.powersetCard d, (I.filter (fun i => s ⊆ root i)).card := by
        apply sum_congr rfl
        intro s hs
        exact sum_colored_root_incidence I root color s
      _ ≤ ∑ _s ∈ R.powersetCard d, D := sum_le_sum
        (fun s hs => hD s (mem_powersetCard.mp hs).2)
      _ = _ := by simp
  exact (not_lt_of_ge (hsum.trans hupper)) hbudget

omit [DecidableEq ι] in
/-- Bounded roots can be colored into a fixed number of layers so that every
rank-`d` subset belongs to at most `T` roots in each layer. -/
theorem exists_root_layers (d h D T q : ℕ)
    (hbudget : h.choose d * D < q * T)
    (I : Finset ι) (root : ι → Finset α)
    (hsize : ∀ i ∈ I, (root i).card ≤ h)
    (hdegree : ∀ s, s.card = d → (I.filter (fun i => s ⊆ root i)).card ≤ D) :
    ∃ color : ι → Fin q, ∀ a s, s.card = d →
      (I.filter (fun i => color i = a ∧ s ⊆ root i)).card ≤ T := by
  classical
  have hq : 0 < q := by
    by_contra! hq
    have hzero : q = 0 := by omega
    simp only [hzero, zero_mul, Nat.not_lt_zero] at hbudget
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hq⟩, by simp⟩
  | @insert i I hi ih =>
    have hsizeI : ∀ j ∈ I, (root j).card ≤ h :=
      fun j hj => hsize j (mem_insert_of_mem hj)
    have hdegreeI : ∀ s, s.card = d → (I.filter (fun j => s ⊆ root j)).card ≤ D := by
      intro s hs
      exact (card_le_card (filter_subset_filter _ (subset_insert i I))).trans (hdegree s hs)
    obtain ⟨color, hcolor⟩ := ih hsizeI hdegreeI
    obtain ⟨a, ha⟩ := exists_root_color I root (root i) d D T q color hdegreeI
      ((Nat.mul_le_mul_right D (Nat.choose_le_choose d
        (hsize i (mem_insert_self _ _)))).trans_lt hbudget)
    let color' := Function.update color i a
    have hnew : color' i = a := by simp [color']
    have hold : ∀ j ∈ I, color' j = color j := by
      intro j hj
      have hji : j ≠ i := fun hji => hi (hji ▸ hj)
      simp [color', hji]
    refine ⟨color', ?_⟩
    intro b s hs
    have hfilter : I.filter (fun j => color' j = b ∧ s ⊆ root j) =
        I.filter (fun j => color j = b ∧ s ⊆ root j) := by
      apply filter_congr
      intro j hj
      rw [hold j hj]
    rw [filter_insert, hnew]
    by_cases hmem : a = b ∧ s ⊆ root i
    · rw [ite_eq_left hmem, hfilter, card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
      have hb := ha s (mem_powersetCard.mpr ⟨hmem.2, hs⟩)
      rw [hmem.1] at hb
      omega
    · rw [ite_eq_right hmem, hfilter]
      exact hcolor b s hs

end ExistenceOfDesigns.Uniform
