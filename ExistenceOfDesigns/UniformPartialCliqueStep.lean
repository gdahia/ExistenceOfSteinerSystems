/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliqueObstructions
public import ExistenceOfDesigns.UniformPartialClique
public import ExistenceOfDesigns.UniformSubsetAvoidance

/-! # One step of bounded-load partial clique embedding -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A union-bound margin allows a new rooted clique while avoiding used edges
and every mixed-incidence constraint at capacity. -/
theorem exists_partialClique_step (V root : Finset α) (I : Finset ι)
    (roots fresh : ι → Finset α) (E : Finset (Finset α)) (r N T : ℕ)
    (hE : E ⊆ V.powersetCard r)
    (hbudget :
      (∑ l ∈ Icc 1 (min r N), (edgeExtensions E root l).card * (V \ root).card ^ (N - l)) +
      (∑ l ∈ Icc 1 (min (r - 1) N),
        (saturatedExtensions V root I roots fresh (r - 1) l T).card * (V \ root).card ^ (N - l)) <
      (V \ root).card.choose N) :
    ∃ S ⊆ V \ root, S.card = N ∧ Disjoint (partialClique r root S) E ∧
      ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
        U.Nonempty → J ⊆ root → U ⊆ S → mixedDegree I roots fresh J U < T := by
  let K := (Icc 1 (min r N)).disjSum (Icc 1 (min (r - 1) N))
  let bad : ℕ ⊕ ℕ → Finset (Finset α) := Sum.elim (edgeExtensions E root)
    (fun l => saturatedExtensions V root I roots fresh (r - 1) l T)
  let rank : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  have hbad : ∀ i ∈ K, bad i ⊆ (V \ root).powersetCard (rank i) := by
    intro i hi
    cases i with
    | inl l => exact edgeExtensions_subset hE
    | inr l => exact filter_subset _ _
  have hb : (∑ i ∈ K, (bad i).card * (V \ root).card ^ (N - rank i)) <
      (V \ root).card.choose N := by
    simpa only [K, bad, rank, sum_disjSum, Sum.elim_inl, Sum.elim_inr, id_eq] using hbudget
  obtain ⟨S, hSV, hSN, hav⟩ := exists_subset_avoiding_families (V \ root) N K bad rank hbad hb
  have havE (l : ℕ) (hl : l ∈ Icc 1 (min r N)) (U : Finset α)
      (hU : U ∈ edgeExtensions E root l) : ¬ U ⊆ S :=
    hav (Sum.inl l) (by simpa [K] using hl) U hU
  have havT (l : ℕ) (hl : l ∈ Icc 1 (min (r - 1) N)) (U : Finset α)
      (hU : U ∈ saturatedExtensions V root I roots fresh (r - 1) l T) : ¬ U ⊆ S :=
    hav (Sum.inr l) (by simpa [K] using hl) U hU
  refine ⟨S, hSV, hSN, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro e he heE
    have hec := (mem_powersetCard.mp (mem_sdiff.mp he).1).2
    have hUS : e \ root ⊆ S := by
      intro x hx
      have hxe := (mem_sdiff.mp hx).1
      have hxr := (mem_sdiff.mp hx).2
      exact (mem_union.mp ((mem_powersetCard.mp (mem_sdiff.mp he).1).1 hxe)).resolve_left hxr
    have hpos : 0 < (e \ root).card := by
      obtain ⟨x, hxe, _, hxr⟩ := partialClique_fresh he
      exact card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxe, hxr⟩⟩
    have hle : (e \ root).card ≤ min r N := by
      apply le_min
      · exact (card_le_card sdiff_subset).trans_eq hec
      · exact (card_le_card hUS).trans_eq hSN
    exact havE _ (mem_Icc.mpr ⟨hpos, hle⟩) _
      (mem_image.mpr ⟨e, mem_filter.mpr ⟨heE, rfl⟩, rfl⟩) hUS
  · intro J U _ hcard hUne hJ hU
    have hl : U.card ∈ Icc 1 (min (r - 1) N) := by
      apply mem_Icc.mpr
      refine ⟨card_pos.mpr hUne, le_min (by omega) ?_⟩
      exact (card_le_card hU).trans_eq hSN
    apply Nat.lt_of_not_ge
    intro hsat
    apply havT _ hl U _ hU
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨hU.trans hSV, rfl⟩, J, ?_, hsat⟩
    exact mem_powersetCard.mpr ⟨hJ, by omega⟩

end ExistenceOfDesigns.Uniform
