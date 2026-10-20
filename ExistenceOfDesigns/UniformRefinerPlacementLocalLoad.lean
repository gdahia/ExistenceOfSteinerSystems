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
public import Mathlib.Topology.Sheaves.Init

/-! # Constant local loads at constraints missing a center vertex -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

lemma missing_center_sdiff_card {r i : ℕ} {S s : Finset α}
    (hS : S.card = i) (hs : s.card = r - 1) (hmiss : ¬ S ⊆ s) :
    r - i ≤ (s \ S).card := by
  have hlt : (s ∩ S).card < S.card := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨inter_subset_right, ?_⟩
    intro heq
    exact hmiss (heq ▸ inter_subset_left)
  have hc := card_sdiff_add_card_inter s S
  omega

lemma pool_permutation_fixes_center (W S : Finset α) (hSW : Disjoint S W)
    (π : Equiv.Perm ↥W) (x : α) (hx : x ∈ S) :
    Equiv.Perm.ofSubtype π x = x := by
  exact Equiv.Perm.ofSubtype_apply_of_not_mem π (fun hxW =>
    disjoint_left.mp hSW hx hxW)

omit [DecidableEq κ] in
/-- A codimension-one constraint missing a center vertex asks for at least
`r-i` vertices in a lower clique. Bounded upper-rank incidence therefore bounds
its local contribution, uniformly over the permutation of the fresh pool. -/
lemma pool_placement_local_load_le {r i C : ℕ}
    (W S s : Finset α) (E : Finset κ) (t : κ → Finset α)
    (hSW : Disjoint S W) (hS : S.card = i) (hs : s.card = r - 1)
    (hmiss : ¬ S ⊆ s)
    (hlarge : ∀ u : Finset α, r - i ≤ u.card →
      (E.filter (fun q => u ⊆ t q)).card ≤ C)
    (π : Equiv.Perm ↥W) :
    (E.filter (fun q => s ⊆ (S ∪ t q).map (Equiv.Perm.ofSubtype π).toEmbedding)).card ≤ C := by
  let e := Equiv.Perm.ofSubtype π
  let s' := s.map e.symm.toEmbedding
  have hs' : s'.card = r - 1 := by simpa [s'] using hs
  have hmiss' : ¬ S ⊆ s' := by
    intro h
    apply hmiss
    intro x hx
    have hx' := mem_map_equiv.mp (h hx)
    simpa only [Equiv.symm_symm, e, pool_permutation_fixes_center W S hSW π x hx] using hx'
  have hsize := missing_center_sdiff_card hS hs' hmiss'
  have hsub : E.filter (fun q => s ⊆ (S ∪ t q).map e.toEmbedding) ⊆
      E.filter (fun q => s' \ S ⊆ t q) := by
    intro q hq
    obtain ⟨hqE, hq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqE, ?_⟩
    intro x hx
    obtain ⟨hxs', hxS⟩ := mem_sdiff.mp hx
    have hxs : e x ∈ s := mem_map_equiv.mp hxs'
    have hxroot : x ∈ S ∪ t q := by simpa using mem_map_equiv.mp (hq hxs)
    exact (mem_union.mp hxroot).resolve_left hxS
  exact (card_le_card hsub).trans (hlarge _ hsize)

omit [DecidableEq κ] in
lemma family_incidence_le_above_rank (E : Finset κ) (t : κ → Finset α) (d C : ℕ)
    (hC : ∀ u : Finset α, u.card = d → (E.filter (fun q => u ⊆ t q)).card ≤ C)
    (u : Finset α) (hu : d ≤ u.card) :
    (E.filter (fun q => u ⊆ t q)).card ≤ C := by
  obtain ⟨v, hvu, hvd⟩ := exists_subset_card_eq hu
  apply (card_le_card (show E.filter (fun q => u ⊆ t q) ⊆
      E.filter (fun q => v ⊆ t q) from ?_)).trans (hC v hvd)
  intro q hq
  exact mem_filter.mpr ⟨(mem_filter.mp hq).1, hvu.trans (mem_filter.mp hq).2⟩

omit [DecidableEq κ] in
lemma pool_placement_local_load_le_lower_rank {r i D : ℕ}
    (W S s : Finset α) (E : Finset κ) (t : κ → Finset α)
    (hS : S.card = i) (hs : s.card = r - 1)
    (hD : ∀ u : Finset α, u.card = r - i - 1 →
      (E.filter (fun q => u ⊆ t q)).card ≤ D)
    (π : Equiv.Perm ↥W) :
    (E.filter (fun q => s ⊆ (S ∪ t q).map (Equiv.Perm.ofSubtype π).toEmbedding)).card ≤ D := by
  let e := Equiv.Perm.ofSubtype π
  let s' := s.map e.symm.toEmbedding
  have hs' : s'.card = r - 1 := by simpa [s'] using hs
  have hc := card_sdiff_add_card_inter s' S
  have hle : (s' ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have hsize : r - i - 1 ≤ (s' \ S).card := by omega
  have hsub : E.filter (fun q => s ⊆ (S ∪ t q).map e.toEmbedding) ⊆
      E.filter (fun q => s' \ S ⊆ t q) := by
    intro q hq
    obtain ⟨hqE, hq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqE, ?_⟩
    intro x hx
    obtain ⟨hxs', hxS⟩ := mem_sdiff.mp hx
    have hxs : e x ∈ s := mem_map_equiv.mp hxs'
    have hxroot : x ∈ S ∪ t q := by simpa using mem_map_equiv.mp (hq hxs)
    exact (mem_union.mp hxroot).resolve_left hxS
  exact (card_le_card hsub).trans (family_incidence_le_above_rank E t _ D hD _ hsize)

lemma pool_placement_hit_center (Y Z S s b : Finset α) (hb : b ⊆ Z)
    (π : Equiv.Perm ↥(Z \ Y))
    (h : s ⊆ (S ∪ b).map (Equiv.Perm.ofSubtype π).toEmbedding) : s \ Z ⊆ S := by
  intro x hx
  obtain ⟨hxs, hxZ⟩ := mem_sdiff.mp hx
  have hxW : x ∉ Z \ Y := fun hx => hxZ (mem_sdiff.mp hx).1
  have hfix := Equiv.Perm.ofSubtype_apply_of_not_mem π hxW
  have hinv : (Equiv.Perm.ofSubtype π).symm x = x := by
    apply (Equiv.Perm.ofSubtype π).injective
    simpa using hfix.symm
  have hxroot := mem_map_equiv.mp (h hxs)
  rw [hinv] at hxroot
  exact (mem_union.mp hxroot).resolve_right (fun hxb => hxZ (hb hxb))

omit [DecidableEq κ] in
lemma pool_placement_deterministic_sum_le (Y Z s : Finset α)
    (I : Finset (Finset α)) (E : Finset α → Finset κ)
    (t : Finset α → κ → Finset α) (r i D : ℕ)
    (hI : ∀ S ∈ I, S.card = i) (hs : s.card = r - 1)
    (hj : i ≤ (s \ Z).card)
    (htZ : ∀ S ∈ I, ∀ q ∈ E S, t S q ⊆ Z)
    (hD : ∀ S ∈ I, ∀ u : Finset α, u.card = r - i - 1 →
      ((E S).filter (fun q => u ⊆ t S q)).card ≤ D)
    (σ : Finset α → Equiv.Perm ↥(Z \ Y)) :
    (∑ S ∈ I, ((E S).filter (fun q =>
      s ⊆ (S ∪ t S q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card) ≤ D := by
  let L := fun S => ((E S).filter (fun q =>
    s ⊆ (S ∪ t S q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card
  have hz (S : Finset α) (hSI : S ∈ I) (hne : S ≠ s \ Z) : L S = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqE, hq⟩ := mem_filter.mp hq
    have hsub := pool_placement_hit_center Y Z S s (t S q) (htZ S hSI q hqE) (σ S) hq
    exact hne (eq_of_subset_of_card_le hsub ((hI S hSI).symm ▸ hj)).symm
  by_cases hJI : s \ Z ∈ I
  · have heq : (∑ S ∈ I, L S) = L (s \ Z) := by
      apply sum_eq_single (s \ Z)
      · exact hz
      · exact fun h => False.elim (h hJI)
    change (∑ S ∈ I, L S) ≤ D
    rw [heq]
    exact pool_placement_local_load_le_lower_rank (Z \ Y) (s \ Z) s _ _
      (hI _ hJI) hs (hD _ hJI) (σ _)
  · have heq : (∑ S ∈ I, L S) = 0 := sum_eq_zero (fun S hSI =>
      hz S hSI (fun heq => hJI (heq ▸ hSI)))
    change (∑ S ∈ I, L S) ≤ D
    rw [heq]
    exact Nat.zero_le _

end ExistenceOfDesigns.Uniform
