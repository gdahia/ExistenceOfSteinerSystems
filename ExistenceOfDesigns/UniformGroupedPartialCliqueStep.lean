/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialClique
public import ExistenceOfDesigns.UniformPartialCliqueObstructions
public import ExistenceOfDesigns.UniformSubsetAvoidance

/-! # One shared fresh set for a bounded group of piece roots -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The excluded vertices may be the union of the new roots. Mixed-load
constraints are counted separately for each of those roots. -/
theorem exists_grouped_partialClique_pool_step
    (V Y root blocked : Finset α) (I A : Finset ι)
    (roots fresh : ι → Finset α) (E : Finset (Finset α)) (r N T : ℕ)
    (hY : Y ⊆ V) (hroot : root ⊆ blocked)
    (hblocked : ∀ i ∈ A, roots i ⊆ blocked) (hE : E ⊆ V.powersetCard r)
    (hbudget :
      (∑ l ∈ Icc 1 (min r N), (edgeExtensions E root l).card * (V \ root).card ^ (N - l)) +
      (∑ i ∈ A, ∑ l ∈ Icc 1 (min (r - 1) N),
        (saturatedExtensions V (roots i) I roots fresh (r - 1) l T).card *
          (V \ roots i).card ^ (N - l)) < (Y \ blocked).card.choose N) :
    ∃ S ⊆ Y \ blocked, S.card = N ∧ Disjoint (partialClique r root S) E ∧
      ∀ i ∈ A, ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
        U.Nonempty → J ⊆ roots i → U ⊆ S → mixedDegree I roots fresh J U < T := by
  let K := (Icc 1 (min r N)).disjSum (A ×ˢ Icc 1 (min (r - 1) N))
  let bad : ℕ ⊕ (ι × ℕ) → Finset (Finset α) := Sum.elim (edgeExtensions E root)
    (fun il => saturatedExtensions V (roots il.1) I roots fresh (r - 1) il.2 T)
  let rank : ℕ ⊕ (ι × ℕ) → ℕ := Sum.elim id Prod.snd
  let base : ℕ ⊕ (ι × ℕ) → Finset α := Sum.elim (fun _ => root) (fun il => roots il.1)
  have hbad : ∀ i ∈ K, bad i ⊆ (V \ base i).powersetCard (rank i) := by
    intro i hi
    cases i with
    | inl l => exact edgeExtensions_subset hE
    | inr il => exact filter_subset _ _
  have hbases : ∀ i ∈ K, base i ⊆ blocked := by
    intro i hi
    cases i with
    | inl l => exact hroot
    | inr il =>
      have hiA : il.1 ∈ A := by
        have hh : il.1 ∈ A ∧ 1 ≤ il.2 ∧ il.2 ≤ r - 1 ∧ il.2 ≤ N := by simpa [K] using hi
        exact hh.1
      exact hblocked il.1 hiA
  have hb : (∑ i ∈ K, (bad i).card * (V \ base i).card ^ (N - rank i)) <
      (Y \ blocked).card.choose N := by
    simpa only [K, bad, rank, base, sum_disjSum, Sum.elim_inl, Sum.elim_inr,
      sum_product, id_eq] using hbudget
  let poolbad := fun i => (bad i).filter (· ⊆ Y \ blocked)
  have hpoolbad : ∀ i ∈ K, poolbad i ⊆ (Y \ blocked).powersetCard (rank i) := by
    intro i hi U hU
    obtain ⟨hUbad, hUY⟩ := mem_filter.mp hU
    exact mem_powersetCard.mpr ⟨hUY, (mem_powersetCard.mp (hbad i hi hUbad)).2⟩
  have hpoolbudget : (∑ i ∈ K, (poolbad i).card * (Y \ blocked).card ^ (N - rank i)) <
      (Y \ blocked).card.choose N := by
    apply lt_of_le_of_lt _ hb
    apply sum_le_sum
    intro i hi
    apply Nat.mul_le_mul (card_le_card (filter_subset _ _))
    apply Nat.pow_le_pow_left
    apply card_le_card
    intro v hv
    obtain ⟨hvY, hvB⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨hY hvY, fun hvbase => hvB (hbases i hi hvbase)⟩
  obtain ⟨S, hSY, hSN, hav⟩ := exists_subset_avoiding_families (Y \ blocked) N K
    poolbad rank hpoolbad hpoolbudget
  have hSV (R : Finset α) (hRB : R ⊆ blocked) : S ⊆ V \ R := by
    intro v hv
    obtain ⟨hvY, hvB⟩ := mem_sdiff.mp (hSY hv)
    exact mem_sdiff.mpr ⟨hY hvY, fun hvR => hvB (hRB hvR)⟩
  have havE (l : ℕ) (hl : l ∈ Icc 1 (min r N)) (U : Finset α)
      (hU : U ∈ edgeExtensions E root l) : ¬ U ⊆ S :=
    fun hUS => hav (Sum.inl l) (by simpa [K] using hl) U
      (mem_filter.mpr ⟨hU, hUS.trans hSY⟩) hUS
  have havT (i : ι) (hi : i ∈ A) (l : ℕ) (hl : l ∈ Icc 1 (min (r - 1) N))
      (U : Finset α) (hU : U ∈ saturatedExtensions V (roots i) I roots fresh (r - 1) l T) :
      ¬ U ⊆ S := fun hUS => hav (Sum.inr (i, l)) (by simp [K, hi, hl]) U
        (mem_filter.mpr ⟨hU, hUS.trans hSY⟩) hUS
  refine ⟨S, hSY, hSN, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro e he heE
    have hec := (mem_powersetCard.mp (mem_sdiff.mp he).1).2
    have hUS : e \ root ⊆ S := by
      intro x hx
      obtain ⟨hxe, hxr⟩ := mem_sdiff.mp hx
      exact (mem_union.mp ((mem_powersetCard.mp (mem_sdiff.mp he).1).1 hxe)).resolve_left hxr
    have hpos : 0 < (e \ root).card := by
      obtain ⟨x, hxe, _, hxr⟩ := partialClique_fresh he
      exact card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxe, hxr⟩⟩
    have hle : (e \ root).card ≤ min r N := le_min
      ((card_le_card sdiff_subset).trans_eq hec) ((card_le_card hUS).trans_eq hSN)
    exact havE _ (mem_Icc.mpr ⟨hpos, hle⟩) _
      (mem_image.mpr ⟨e, mem_filter.mpr ⟨heE, rfl⟩, rfl⟩) hUS
  · intro i hi J U _ hcard hUne hJ hU
    have hl : U.card ∈ Icc 1 (min (r - 1) N) := mem_Icc.mpr
      ⟨card_pos.mpr hUne, le_min (by omega) ((card_le_card hU).trans_eq hSN)⟩
    apply Nat.lt_of_not_ge
    intro hsat
    apply havT i hi _ hl U _ hU
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨hU.trans (hSV (roots i) (hblocked i hi)), rfl⟩,
      J, mem_powersetCard.mpr ⟨hJ, by omega⟩, hsat⟩

end ExistenceOfDesigns.Uniform
