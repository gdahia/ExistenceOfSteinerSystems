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

/-! # Real-weighted subset degrees and inclusion–exclusion -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- Subset degrees of a real-weighted uniform hypergraph. -/
def fractionalDegree (V : Finset α) (r : ℕ) (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ e ∈ V.powersetCard r, if s ⊆ e then f e else 0

lemma fractionalDegree_sub (V : Finset α) (r : ℕ) (f g : Finset α → ℝ)
    (s : Finset α) :
    fractionalDegree V r (f - g) s = fractionalDegree V r f s - fractionalDegree V r g s := by
  simp only [fractionalDegree, Pi.sub_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  split_ifs <;> simp

lemma fractionalDegree_eq_zero_of_card_lt (V : Finset α) (r : ℕ)
    (f : Finset α → ℝ) {s : Finset α} (hs : r < s.card) :
    fractionalDegree V r f s = 0 := by
  apply sum_eq_zero
  intro e he
  have hec := (mem_powersetCard.mp he).2
  have hns : ¬ s ⊆ e := by intro h; have := card_le_card h; omega
  simp [hns]

lemma fractionalDegree_congr (V : Finset α) (r : ℕ) {f g : Finset α → ℝ}
    (h : ∀ e ∈ V.powersetCard r, f e = g e) (s : Finset α) :
    fractionalDegree V r f s = fractionalDegree V r g s := by
  apply sum_congr rfl
  intro e he
  rw [h e he]

lemma fractionalDegree_top (V : Finset α) (r : ℕ) (f : Finset α → ℝ)
    {s : Finset α} (hs : s ∈ V.powersetCard r) :
    fractionalDegree V r f s = f s := by
  rw [fractionalDegree, sum_eq_single s]
  · simp
  · intro e he hes
    have hn : ¬ s ⊆ e := by
      intro h
      exact hes ((eq_of_subset_of_card_le h (by
        rw [(mem_powersetCard.mp hs).2, (mem_powersetCard.mp he).2])).symm)
    simp [hn]
  · exact fun h => (h hs).elim

omit [DecidableEq α] in
/-- Count all fixed-size supersets before summing a function on their subsets. -/
lemma real_sum_powersetCard_sum_powerset (V : Finset α) (r : ℕ)
    (f : Finset α → ℝ) :
    (∑ t ∈ V.powersetCard r, ∑ s ∈ t.powerset, f s) =
      ∑ s ∈ V.powerset,
        if s.card ≤ r then ((V.card - s.card).choose (r - s.card) : ℝ) * f s else 0 := by
  classical
  have hinner (t : Finset α) (ht : t ∈ V.powersetCard r) :
      (∑ s ∈ t.powerset, f s) =
        ∑ s ∈ V.powerset, if s ⊆ t then f s else 0 := by
    rw [← sum_filter]
    congr 1
    ext s
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (mem_powersetCard.mp ht).1, h⟩, And.right⟩
  simp_rw [sum_congr rfl hinner]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hsr : s.card ≤ r
  · rw [ite_eq_left hsr, card_filter_powersetCard_subset s V r (mem_powerset.mp hs) hsr]
  · have hempty : (V.powersetCard r).filter (s ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht, hst⟩ := mem_filter.mp ht
      exact hsr ((card_le_card hst).trans_eq (mem_powersetCard.mp ht).2)
    simp [hempty, hsr]

/-- Inclusion–exclusion extracts one uniform edge from all subset degrees. -/
lemma fractionalDegree_inclusion_exclusion (V : Finset α) (r : ℕ)
    (f : Finset α → ℝ) {e : Finset α} (he : e ∈ V.powersetCard r) :
    (∑ s ∈ (V \ e).powerset, (-1 : ℝ) ^ s.card * fractionalDegree V r f s) = f e := by
  simp only [fractionalDegree, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have hinner (t : Finset α) (ht : t ∈ V.powersetCard r) :
      (∑ s ∈ (V \ e).powerset, if s ⊆ t then (-1 : ℝ) ^ s.card * f t else 0) =
        (if t = e then 1 else 0) * f t := by
    rw [← sum_filter]
    have hfilter : ((V \ e).powerset.filter (· ⊆ t)) = (t \ e).powerset := by
      ext s
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hsv, hst⟩ x hx
        exact mem_sdiff.mpr ⟨hst hx, (mem_sdiff.mp (hsv hx)).2⟩
      · intro h
        refine ⟨?_, fun x hx => (mem_sdiff.mp (h hx)).1⟩
        intro x hx
        obtain ⟨hxt, hxe⟩ := mem_sdiff.mp (h hx)
        exact mem_sdiff.mpr ⟨(mem_powersetCard.mp ht).1 hxt, hxe⟩
    rw [hfilter, ← sum_mul]
    have hneg : (∑ s ∈ (t \ e).powerset, (-1 : ℝ) ^ s.card) =
        if t \ e = ∅ then 1 else 0 := by
      exact_mod_cast (sum_powerset_neg_one_pow_card (x := t \ e))
    rw [hneg]
    have hiff : t \ e = ∅ ↔ t = e := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => eq_of_subset_of_card_le h (by
        rw [(mem_powersetCard.mp ht).2, (mem_powersetCard.mp he).2]),
        fun h => h ▸ subset_rfl⟩
    simp only [hiff]
  simp_rw [sum_congr rfl hinner]
  simp [he]

lemma real_sum_complement_cliques (V : Finset α) (r k : ℕ)
    (hn : V.card = k + r) {e : Finset α} (he : e ∈ V.powersetCard r)
    (g : Finset α → ℝ) :
    (∑ b ∈ V.powersetCard k, if e ⊆ b then g (V \ b) else 0) =
      ∑ t ∈ (V \ e).powersetCard r, g t := by
  rw [← sum_filter]
  apply sum_bij (fun b _ => V \ b)
  · intro b hb
    obtain ⟨hb, heb⟩ := mem_filter.mp hb
    obtain ⟨hbV, hbk⟩ := mem_powersetCard.mp hb
    apply mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxV, hxb⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hxV, fun hxe => hxb (heb hxe)⟩
    · rw [card_sdiff_of_subset hbV, hn, hbk]
      omega
  · intro b hb c hc hbc
    have hbV := (mem_powersetCard.mp (mem_filter.mp hb).1).1
    have hcV := (mem_powersetCard.mp (mem_filter.mp hc).1).1
    have := congrArg (V \ ·) hbc
    simpa only [Finset.sdiff_sdiff_eq_self hbV, Finset.sdiff_sdiff_eq_self hcV] using this
  · intro t ht
    obtain ⟨htVe, htr⟩ := mem_powersetCard.mp ht
    have htV : t ⊆ V := htVe.trans sdiff_subset
    refine ⟨V \ t, ?_, Finset.sdiff_sdiff_eq_self htV⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset htV, hn, htr]
      omega
    · intro x hx
      refine mem_sdiff.mpr ⟨(mem_powersetCard.mp he).1 hx, ?_⟩
      intro hxt
      exact (mem_sdiff.mp (htVe hxt)).2 hx
  · intros
    rfl


end ExistenceOfDesigns.Uniform
