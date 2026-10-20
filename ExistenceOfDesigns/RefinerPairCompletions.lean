/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.RefinerBalancedEmbedding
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

/-!
# Balanced clique completions of input pairs

Pairs outside a vertex pool receive clique completions inside the pool.
Cyclic placement bounds the number of completions using each pool vertex.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset

variable {α : Type*} [DecidableEq α]

/-- Complete all prescribed pairs with bounded additional vertex participation. -/
theorem exists_balanced_pair_completions (k m : ℕ) (hk : 3 ≤ k)
    (e : Fin m → Finset α) (Y : Finset α)
    (he : ∀ i, (e i).card = 2) (hdisj : ∀ i, Disjoint (e i) Y)
    (hY : k - 2 ≤ Y.card) :
    ∃ S : Fin m → Finset α,
      (∀ i, (S i).card = k) ∧ (∀ i, e i ⊆ S i) ∧
      (∀ i, S i ⊆ e i ∪ Y) ∧
      ∀ v, (univ.filter (v ∈ S ·)).card ≤
        (univ.filter (v ∈ e ·)).card + m*(k-2)/Y.card + 1 := by
  classical
  have hYpos : 0 < Y.card := by omega
  let g : Fin Y.card ↪ α := (Y.equivFin).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ Y))
  have hgY (x : Fin Y.card) : g x ∈ Y := ((Y.equivFin).symm x).property
  have hgsurj {v : α} (hv : v ∈ Y) : ∃ x, g x = v := by
    exact ⟨Y.equivFin ⟨v, hv⟩, by simp [g]⟩
  let f : ∀ i : Fin m, Fin (k-2) ↪ Fin Y.card :=
    cyclicRequestEmbedding hYpos (fun _ => k-2) (fun _ => hY)
  let F (i : Fin m) : Finset α := univ.map ((f i).trans g)
  have hFY (i : Fin m) : F i ⊆ Y := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hv
    exact hgY (f i x)
  have hFcard (i : Fin m) : (F i).card = k-2 := by simp [F]
  have hFload (v : α) : (univ.filter (v ∈ F ·)).card ≤ m*(k-2)/Y.card + 1 := by
    by_cases hv : v ∈ Y
    · obtain ⟨w, hw⟩ := hgsurj hv
      let U : Finset (Σ _i : Fin m, Fin (k-2)) := univ.filter (fun x => f x.1 x.2 = w)
      have hsub : univ.filter (v ∈ F ·) ⊆ U.image Sigma.fst := by
        intro i hi
        obtain ⟨x, _, hx⟩ := mem_map.mp (mem_filter.mp hi).2
        change g (f i x) = v at hx
        refine mem_image.mpr ⟨⟨i, x⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        exact g.injective (hx.trans hw.symm)
      calc
        _ ≤ (U.image Sigma.fst).card := card_le_card hsub
        _ ≤ U.card := card_image_le
        _ ≤ _ := by
          simpa only [U, f, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
            cyclicRequestEmbedding_load hYpos (fun _ : Fin m => k-2) (fun _ => hY) w
    · have hempty : univ.filter (v ∈ F ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hv (hFY i (mem_filter.mp hi).2)
      simp [hempty]
  refine ⟨fun i => e i ∪ F i, ?_, fun _ => subset_union_left,
    fun i => union_subset_union (Subset.refl _) (hFY i), ?_⟩
  · intro i
    rw [card_union_of_disjoint ((hdisj i).mono_right (hFY i)), he i, hFcard i]
    omega
  · intro v
    have hsub : univ.filter (fun i => v ∈ e i ∪ F i) ⊆
        univ.filter (v ∈ e ·) ∪ univ.filter (v ∈ F ·) := by
      intro i hi
      obtain ⟨_, hi⟩ := mem_filter.mp hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    change (univ.filter (fun i => v ∈ e i ∪ F i)).card ≤ _
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    have hload := hFload v
    omega

/-- The balanced completion theorem for a finset of arbitrary edge labels. -/
theorem exists_balanced_pair_completions_on {ι : Type*} (k : ℕ) (hk : 3 ≤ k)
    (I : Finset ι) (e : ι → Finset α) (Y : Finset α)
    (he : ∀ i ∈ I, (e i).card = 2) (hdisj : ∀ i ∈ I, Disjoint (e i) Y)
    (hY : k - 2 ≤ Y.card) :
    ∃ S : ι → Finset α,
      (∀ i ∈ I, (S i).card = k) ∧ (∀ i ∈ I, e i ⊆ S i) ∧
      (∀ i ∈ I, S i ⊆ e i ∪ Y) ∧
      ∀ v, (I.filter (v ∈ S ·)).card ≤
        (I.filter (v ∈ e ·)).card + I.card*(k-2)/Y.card + 1 := by
  classical
  let f : Fin I.card ↪ ι := I.equivFin.symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ I))
  have hfI (j : Fin I.card) : f j ∈ I := (I.equivFin.symm j).property
  have hIf : (univ : Finset (Fin I.card)).map f = I := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact hfI j
    · intro hi
      exact mem_map.mpr ⟨I.equivFin ⟨i, hi⟩, mem_univ _, by simp [f]⟩
  obtain ⟨S₀, hcard, hroot, hpool, hload⟩ := exists_balanced_pair_completions
    k I.card hk (fun j => e (f j)) Y (fun j => he _ (hfI j))
      (fun j => hdisj _ (hfI j)) hY
  let S (i : ι) := if hi : i ∈ I then S₀ (I.equivFin ⟨i, hi⟩) else e i
  have hSf (j : Fin I.card) : S (f j) = S₀ j := by
    simp only [S, dite_eq_left (hfI j)]
    have heq : (⟨f j, hfI j⟩ : I) = I.equivFin.symm j := rfl
    rw [heq, Equiv.apply_symm_apply]
  have hfi (i : ι) (hi : i ∈ I) : f (I.equivFin ⟨i, hi⟩) = i := by simp [f]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hfi i hi, hSf]
    exact hcard _
  · intro i hi
    rw [← hfi i hi, hSf]
    exact hroot _
  · intro i hi
    rw [← hfi i hi, hSf]
    exact hpool _
  · intro v
    have hcS : (I.filter (v ∈ S ·)).card = (univ.filter (v ∈ S₀ ·)).card := by
      calc
        _ = (((univ : Finset (Fin I.card)).map f).filter (v ∈ S ·)).card := by rw [hIf]
        _ = _ := by simp only [filter_map, card_map, Function.comp_apply, hSf]
    have hce : (I.filter (v ∈ e ·)).card =
        (univ.filter (fun j : Fin I.card => v ∈ e (f j))).card := by
      calc
        _ = (((univ : Finset (Fin I.card)).map f).filter (v ∈ e ·)).card := by rw [hIf]
        _ = _ := by simp only [filter_map, card_map, Function.comp_apply]
    rw [hcS, hce]
    exact hload v

end ExistenceOfDesigns
