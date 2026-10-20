/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliqueBudget

/-! # One partial clique embedding inside a prescribed fresh pool -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A union-bound margin allows a new rooted clique while avoiding used edges
and every mixed-incidence constraint at capacity. -/
theorem exists_partialClique_pool_step (V Y root : Finset α) (I : Finset ι)
    (roots fresh : ι → Finset α) (E : Finset (Finset α)) (r N T : ℕ)
    (hY : Y ⊆ V) (hE : E ⊆ V.powersetCard r)
    (hbudget :
      (∑ l ∈ Icc 1 (min r N), (edgeExtensions E root l).card * (V \ root).card ^ (N - l)) +
      (∑ l ∈ Icc 1 (min (r - 1) N),
        (saturatedExtensions V root I roots fresh (r - 1) l T).card * (V \ root).card ^ (N - l)) <
      (Y \ root).card.choose N) :
    ∃ S ⊆ Y \ root, S.card = N ∧ Disjoint (partialClique r root S) E ∧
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
      (Y \ root).card.choose N := by
    simpa only [K, bad, rank, sum_disjSum, Sum.elim_inl, Sum.elim_inr, id_eq] using hbudget
  let poolbad := fun i => (bad i).filter (· ⊆ Y)
  have hpoolbad : ∀ i ∈ K, poolbad i ⊆ (Y \ root).powersetCard (rank i) := by
    intro i hi U hU
    obtain ⟨hUbad, hUY⟩ := mem_filter.mp hU
    obtain ⟨hUV, hUc⟩ := mem_powersetCard.mp (hbad i hi hUbad)
    exact mem_powersetCard.mpr ⟨fun v hv =>
      mem_sdiff.mpr ⟨hUY hv, (mem_sdiff.mp (hUV hv)).2⟩, hUc⟩
  have hpoolbudget : (∑ i ∈ K, (poolbad i).card * (Y \ root).card ^ (N - rank i)) <
      (Y \ root).card.choose N := by
    apply lt_of_le_of_lt _ hb
    apply sum_le_sum
    intro i hi
    exact Nat.mul_le_mul (card_le_card (filter_subset _ _))
      (Nat.pow_le_pow_left (card_le_card (sdiff_subset_sdiff_left root hY)) _)
  obtain ⟨S, hSV, hSN, hav⟩ := exists_subset_avoiding_families (Y \ root) N K
    poolbad rank hpoolbad hpoolbudget
  have hSV' : S ⊆ V \ root := hSV.trans (sdiff_subset_sdiff_left root hY)
  have havE (l : ℕ) (hl : l ∈ Icc 1 (min r N)) (U : Finset α)
      (hU : U ∈ edgeExtensions E root l) : ¬ U ⊆ S :=
    fun hUS => hav (Sum.inl l) (by simpa [K] using hl) U
      (mem_filter.mpr ⟨hU, hUS.trans (hSV.trans sdiff_subset)⟩) hUS
  have havT (l : ℕ) (hl : l ∈ Icc 1 (min (r - 1) N)) (U : Finset α)
      (hU : U ∈ saturatedExtensions V root I roots fresh (r - 1) l T) : ¬ U ⊆ S :=
    fun hUS => hav (Sum.inr l) (by simpa [K] using hl) U
      (mem_filter.mpr ⟨hU, hUS.trans (hSV.trans sdiff_subset)⟩) hUS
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
    refine ⟨mem_powersetCard.mpr ⟨hU.trans hSV', rfl⟩, J, ?_, hsat⟩
    exact mem_powersetCard.mpr ⟨hJ, by omega⟩

omit [DecidableEq ι] in
/-- A numerical criterion independent of the particular partial embedding. -/
theorem exists_partialClique_pool_step_of_budget (V Y root : Finset α) (I : Finset ι)
    (roots fresh : ι → Finset α) (E : Finset (Finset α)) (r N h D F T : ℕ)
    (hY : Y ⊆ V) (hroot : root ⊆ V) (hsize : root.card ≤ h)
    (hE : E ⊆ V.powersetCard r)
    (hF : ∀ s ⊆ V, s.card = r - 1 → subsetDegree E s ≤ F)
    (hroots : ∀ i ∈ I, roots i ⊆ V) (hrootsize : ∀ i ∈ I, r - 1 ≤ (roots i).card)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V) (hfreshsize : ∀ i ∈ I, (fresh i).card ≤ N)
    (hD : ∀ s ⊆ V, s.card = r - 1 → (I.filter (fun i => s ⊆ roots i)).card ≤ D)
    (hbudget : (r * 2 ^ h) * F * V.card ^ (N - 1) * T +
      (r * 2 ^ h * 2 ^ N) * D * V.card ^ N < (Y.card - h).choose N * T) :
    ∃ S ⊆ Y \ root, S.card = N ∧ Disjoint (partialClique r root S) E ∧
      ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
        U.Nonempty → J ⊆ root → U ⊆ S → mixedDegree I roots fresh J U < T := by
  classical
  apply exists_partialClique_pool_step V Y root I roots fresh E r N T hY hE
  apply Nat.lt_of_mul_lt_mul_right (a := T)
  rw [add_mul]
  apply lt_of_le_of_lt (Nat.add_le_add
    (Nat.mul_le_mul_right T (edgeExtensions_budget_le V root E r N h F hroot hsize hE hF))
    (saturatedExtensions_budget_le V root I roots fresh r N h D T hroot hsize
      hroots hrootsize hfresh hfreshsize hD))
  apply hbudget.trans_le
  apply Nat.mul_le_mul_right
  apply Nat.choose_le_choose N
  have hcard := card_sdiff_add_card_inter Y root
  have hi := card_le_card (inter_subset_right : Y ∩ root ⊆ root)
  omega

end ExistenceOfDesigns.Uniform
