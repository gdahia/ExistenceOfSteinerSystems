/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Chain
public import Mathlib.Data.Fintype.Prod
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# A bounded-degree robust matching template

Each optional input has a reserve bin of `q` vertices. Consecutive bins give
windows of at most `2q + 1` vertices, and each vertex belongs to at most two
windows. The chain matching leaves fewer than `q` vertices in the last bin.

## Main definitions

* `MatchingTemplateVertex`: input vertices and reserve vertices indexed by input position and
  reserve slot.
* `matchingTemplateWindow`: the chain windows of the matching template.

## Main statements

* `exists_bounded_matching_template`: a bounded-degree matching template with a small exceptional
  reserve set.
* `exists_bounded_perfect_matching_template`: divisible input subsets have perfect matchings in one
  fixed bounded-degree template.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

/-- Input vertices and reserve vertices indexed by input position and reserve slot. -/
abbrev MatchingTemplateVertex (m q : ℕ) := Fin m ⊕ (Fin m × Fin q)

/-- The input vertices of the matching template. -/
@[expose] def matchingInput (m q : ℕ) : Finset (MatchingTemplateVertex m q) :=
  (univ : Finset (Fin m)).map Function.Embedding.inl

/-- The reserve vertices of the matching template. -/
@[expose] def matchingReserve (m q : ℕ) : Finset (MatchingTemplateVertex m q) :=
  (univ : Finset (Fin m × Fin q)).map Function.Embedding.inr

@[simp] private lemma card_matchingInput (m q : ℕ) : (matchingInput m q).card = m := by
  simp [matchingInput]

@[simp] lemma card_matchingReserve (m q : ℕ) : (matchingReserve m q).card = m * q := by
  simp [matchingReserve]

lemma matchingInput_disjoint_reserve (m q : ℕ) :
    Disjoint (matchingInput m q) (matchingReserve m q) :=
  disjoint_map_inl_map_inr _ _

/-- The template indices whose natural value is the specified index. -/
def matchingIndexFiber (m i : ℕ) : Finset (Fin m) :=
  univ.filter (fun j => j.val = i)

/-- The input vertices at the specified template index. -/
def matchingInputSlot (m q i : ℕ) : Finset (MatchingTemplateVertex m q) :=
  (matchingIndexFiber m i).map Function.Embedding.inl

/-- The reserve vertices at the specified template index. -/
def matchingReserveBin (m q i : ℕ) : Finset (MatchingTemplateVertex m q) :=
  ((matchingIndexFiber m i).product (univ : Finset (Fin q))).map Function.Embedding.inr

@[simp] lemma mem_matchingInput_inl (m q : ℕ) (j : Fin m) :
    Sum.inl j ∈ matchingInput m q := by simp [matchingInput]

@[simp] lemma not_mem_matchingInput_inr (m q : ℕ) (j : Fin m × Fin q) :
    Sum.inr j ∉ matchingInput m q := by simp [matchingInput]

@[simp] lemma mem_matchingReserve_inr (m q : ℕ) (j : Fin m × Fin q) :
    Sum.inr j ∈ matchingReserve m q := by simp [matchingReserve]

@[simp] lemma not_mem_matchingReserve_inl (m q : ℕ) (j : Fin m) :
    Sum.inl j ∉ matchingReserve m q := by simp [matchingReserve]

@[simp] private lemma mem_matchingInputSlot_inl (m q i : ℕ) (j : Fin m) :
    Sum.inl j ∈ matchingInputSlot m q i ↔ j.val = i := by
  simp [matchingInputSlot, matchingIndexFiber]

@[simp] private lemma not_mem_matchingInputSlot_inr (m q i : ℕ) (j : Fin m × Fin q) :
    Sum.inr j ∉ matchingInputSlot m q i := by simp [matchingInputSlot]

@[simp] private lemma mem_matchingReserveBin_inr (m q i : ℕ) (j : Fin m × Fin q) :
    Sum.inr j ∈ matchingReserveBin m q i ↔ j.1.val = i := by
  simp [matchingReserveBin, matchingIndexFiber]

@[simp] private lemma not_mem_matchingReserveBin_inl (m q i : ℕ) (j : Fin m) :
    Sum.inl j ∉ matchingReserveBin m q i := by simp [matchingReserveBin]

private lemma matchingIndexFiber_card_le (m i : ℕ) : (matchingIndexFiber m i).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj l hl
  apply Fin.ext
  exact (mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm

private lemma matchingIndexFiber_eq_singleton {m i : ℕ} (hi : i < m) :
    matchingIndexFiber m i = {⟨i, hi⟩} := by
  ext j
  simp only [matchingIndexFiber, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · exact fun h => Fin.ext h
  · exact fun h => congrArg Fin.val h

private lemma matchingInputSlot_card_le (m q i : ℕ) : (matchingInputSlot m q i).card ≤ 1 := by
  simpa [matchingInputSlot] using matchingIndexFiber_card_le m i

private lemma matchingReserveBin_card {m q i : ℕ} (hi : i < m) :
    (matchingReserveBin m q i).card = q := by
  simp [matchingReserveBin, matchingIndexFiber_eq_singleton hi]

private lemma matchingReserveBin_card_le (m q i : ℕ) :
    (matchingReserveBin m q i).card ≤ q := by
  rw [matchingReserveBin, card_map]
  change ((matchingIndexFiber m i) ×ˢ (univ : Finset (Fin q))).card ≤ q
  rw [card_product, card_univ, Fintype.card_fin]
  simpa using Nat.mul_le_mul_right q (matchingIndexFiber_card_le m i)

private lemma matchingInputSlot_subset (m q i : ℕ) :
    matchingInputSlot m q i ⊆ matchingInput m q :=
  map_subset_map.mpr (subset_univ _)

private lemma matchingReserveBin_subset (m q i : ℕ) :
    matchingReserveBin m q i ⊆ matchingReserve m q :=
  map_subset_map.mpr (subset_univ _)

private lemma matchingInputSlot_disjoint_bin (m q i : ℕ) :
    Disjoint (matchingInputSlot m q i) (matchingReserveBin m q i) :=
  disjoint_map_inl_map_inr _ _

/-- The natural index of an input or reserve vertex. -/
private def matchingVertexIndex {m q : ℕ} (v : MatchingTemplateVertex m q) : ℕ :=
  v.elim Fin.val (fun j => j.1.val)

private lemma mem_matching_slot_union {m q i : ℕ} {v : MatchingTemplateVertex m q} :
    v ∈ matchingInputSlot m q i ∪ matchingReserveBin m q i ↔
      matchingVertexIndex v = i := by
  cases v <;> simp [matchingVertexIndex]

private lemma matching_slot_union_disjoint {m q i j : ℕ} (hij : i ≠ j) :
    Disjoint (matchingInputSlot m q i ∪ matchingReserveBin m q i)
      (matchingInputSlot m q j ∪ matchingReserveBin m q j) := by
  apply disjoint_left.mpr
  intro v hi hj
  exact hij ((mem_matching_slot_union.mp hi).symm.trans (mem_matching_slot_union.mp hj))

/-- The chain windows of the matching template. -/
def matchingTemplateWindow (m q : ℕ) : ℕ → Finset (MatchingTemplateVertex m q) :=
  chainWindow (matchingReserveBin m q) (matchingInputSlot m q)

private lemma matchingTemplateWindow_card_le (m q i : ℕ) :
    (matchingTemplateWindow m q i).card ≤ 2 * q + 1 := by
  have hprev : (chainPrevious (matchingReserveBin m q) i).card ≤ q := by
    unfold chainPrevious
    split_ifs
    · simp
    · exact matchingReserveBin_card_le _ _ _
  have h1 := card_union_le (chainPrevious (matchingReserveBin m q) i)
    (matchingInputSlot m q i ∪ matchingReserveBin m q i)
  have h2 := card_union_le (matchingInputSlot m q i) (matchingReserveBin m q i)
  have h3 := matchingInputSlot_card_le m q i
  have h4 := matchingReserveBin_card_le m q i
  change (chainPrevious (matchingReserveBin m q) i ∪
    (matchingInputSlot m q i ∪ matchingReserveBin m q i)).card ≤ _
  omega

@[simp] lemma mem_matchingTemplateWindow_inl (m q i : ℕ) (j : Fin m) :
    Sum.inl j ∈ matchingTemplateWindow m q i ↔ j.val = i := by
  by_cases hi : i = 0 <;> simp [matchingTemplateWindow, chainWindow, chainPrevious, hi]

lemma mem_matchingTemplateWindow_inr (m q i : ℕ) (j : Fin m × Fin q) :
    Sum.inr j ∈ matchingTemplateWindow m q i ↔
      j.1.val = i ∨ (i ≠ 0 ∧ j.1.val = i - 1) := by
  by_cases hi : i = 0
  · simp [matchingTemplateWindow, chainWindow, chainPrevious, hi]
  · simp [matchingTemplateWindow, chainWindow, chainPrevious, hi, or_comm]

private lemma matchingTemplateWindow_multiplicity (m q : ℕ) (v : MatchingTemplateVertex m q) :
    ((range m).filter (fun i => v ∈ matchingTemplateWindow m q i)).card ≤ 2 := by
  have hsub : (range m).filter (fun i => v ∈ matchingTemplateWindow m q i) ⊆
      {matchingVertexIndex v, matchingVertexIndex v + 1} := by
    intro i hi
    have hv := (mem_filter.mp hi).2
    cases v with
    | inl j =>
      have h := (mem_matchingTemplateWindow_inl m q i j).mp hv
      simp [matchingVertexIndex, h]
    | inr j =>
      have h := (mem_matchingTemplateWindow_inr m q i j).mp hv
      simp only [matchingVertexIndex, Sum.elim_inr, mem_insert, mem_singleton]
      omega
  exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))

private lemma matchingTemplateWindow_inter_input (m q i : ℕ) :
    matchingTemplateWindow m q i ∩ matchingInput m q = matchingInputSlot m q i := by
  ext v
  cases v <;> simp

lemma matchingTemplate_card_le {m q : ℕ}
    {H : Finset (Finset (MatchingTemplateVertex m q))} (hH : IsUniform H q)
    (hwindow : ∀ T ∈ H, ∃ i < m, T ⊆ matchingTemplateWindow m q i) :
    H.card ≤ m * 2 ^ (2 * q + 1) := by
  have hsub : H ⊆ (range m).biUnion
      (fun i => (matchingTemplateWindow m q i).powersetCard q) := by
    intro T hT
    obtain ⟨i, hi, hTi⟩ := hwindow T hT
    exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_powersetCard.mpr ⟨hTi, hH T hT⟩⟩
  calc
    H.card ≤ ((range m).biUnion
        (fun i => (matchingTemplateWindow m q i).powersetCard q)).card := card_le_card hsub
    _ ≤ ∑ i ∈ range m, ((matchingTemplateWindow m q i).powersetCard q).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range m, 2 ^ (2 * q + 1) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ (matchingTemplateWindow m q i).powerset.card :=
          card_le_card (fun _ hT => mem_powerset.mpr (mem_powersetCard.mp hT).1)
        _ ≤ _ := by
          rw [card_powerset]
          exact Nat.pow_le_pow_right (by decide) (matchingTemplateWindow_card_le m q i)
    _ = _ := by simp

private lemma matching_selected_prefix (m q : ℕ) {L : Finset (MatchingTemplateVertex m q)}
    (hL : L ⊆ matchingInput m q) :
    (range m).biUnion (fun i => (matchingInputSlot m q i ∩ L) ∪ matchingReserveBin m q i) =
      L ∪ matchingReserve m q := by
  ext v
  cases v with
  | inl j =>
    simp only [mem_biUnion, mem_range, mem_union, mem_inter, mem_matchingInputSlot_inl,
      not_mem_matchingReserveBin_inl, or_false, not_mem_matchingReserve_inl]
    constructor
    · rintro ⟨i, _, hi, hv⟩
      exact hv
    · intro hv
      exact ⟨j.val, j.isLt, rfl, hv⟩
  | inr j =>
    have hnot : Sum.inr j ∉ L := fun h => not_mem_matchingInput_inr m q j (hL h)
    simp only [mem_biUnion, mem_range, mem_union, mem_inter, not_mem_matchingInputSlot_inr,
      false_and, mem_matchingReserveBin_inr, false_or, hnot, mem_matchingReserve_inr, or_true]
    exact ⟨fun _ => trivial, fun _ => ⟨j.1.val, j.1.isLt, rfl⟩⟩

/-- A bounded-degree matching template with a fixed small exceptional reserve set. -/
private theorem exists_bounded_matching_template_with_windows (m q : ℕ) (hq : 0 < q) :
    ∃ H : Finset (Finset (MatchingTemplateVertex m q)),
      ∃ Z : Finset (MatchingTemplateVertex m q),
        Z ⊆ matchingReserve m q ∧ Z.card ≤ q ∧ IsUniform H q ∧
        (∀ e ∈ H, (e ∩ matchingInput m q).card ≤ 1) ∧
        (∀ v, degree H v ≤ 2 * 2 ^ (2 * q + 1)) ∧
        (∀ T ∈ H, ∃ i < m, T ⊆ matchingTemplateWindow m q i) ∧
        ∀ L ⊆ matchingInput m q, ∃ M ⊆ H, ∃ T ⊆ Z,
          IsMatching M ∧ M.biUnion id = (L ∪ matchingReserve m q) \ T ∧ T.card < q := by
  let H := (range m).biUnion (fun i => (matchingTemplateWindow m q i).powersetCard q)
  let Z := chainPrevious (matchingReserveBin m q) m
  have hZ : Z ⊆ matchingReserve m q := by
    dsimp [Z, chainPrevious]
    split_ifs
    · exact empty_subset _
    · exact matchingReserveBin_subset _ _ _
  have hZcard : Z.card ≤ q := by
    dsimp [Z, chainPrevious]
    split_ifs
    · simp
    · exact matchingReserveBin_card_le _ _ _
  refine ⟨H, Z, hZ, hZcard, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, hei⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp hei).2
  · intro e he
    obtain ⟨i, _, hei⟩ := mem_biUnion.mp he
    have hsub := inter_subset_inter (mem_powersetCard.mp hei).1
      (Subset.refl (matchingInput m q))
    have hc := card_le_card hsub
    rw [matchingTemplateWindow_inter_input] at hc
    exact hc.trans (matchingInputSlot_card_le m q i)
  · exact degree_window_template_le (range m) (matchingTemplateWindow m q) q (2 * q + 1) 2
      (fun i _ => matchingTemplateWindow_card_le m q i) (matchingTemplateWindow_multiplicity m q)
  · intro T hT
    obtain ⟨i, hi, hTi⟩ := mem_biUnion.mp hT
    exact ⟨i, mem_range.mp hi, (mem_powersetCard.mp hTi).1⟩
  · intro L hL
    let U : ℕ → Finset (MatchingTemplateVertex m q) := fun i => matchingInputSlot m q i ∩ L
    have hdisj : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i => U i ∪ matchingReserveBin m q i) := by
      intro i _ j _ hij
      exact (matching_slot_union_disjoint hij).mono
        (union_subset_union inter_subset_left (Subset.refl _))
        (union_subset_union inter_subset_left (Subset.refl _))
    obtain ⟨M, T, hT, hM, _, hmatch, hcover, hsmall⟩ :=
      exists_chain_matching q hq (matchingReserveBin m q) U m
        (fun i hi => matchingReserveBin_card hi)
        (fun i _ => (card_le_card inter_subset_left).trans (matchingInputSlot_card_le m q i))
        (fun i _ => (matchingInputSlot_disjoint_bin m q i).mono_left inter_subset_left)
        hdisj
    refine ⟨M, ?_, T, hT, hmatch, ?_, hsmall⟩
    · apply hM.trans
      apply biUnion_mono
      intro i _
      apply powersetCard_mono
      exact union_subset_union (Subset.refl _)
        (union_subset_union inter_subset_left (Subset.refl _))
    · rw [hcover, matching_selected_prefix m q hL]

/-- The matching-template interface without the additional placement locality. -/
theorem exists_bounded_matching_template (m q : ℕ) (hq : 0 < q) :
    ∃ H : Finset (Finset (MatchingTemplateVertex m q)),
      ∃ Z : Finset (MatchingTemplateVertex m q),
        Z ⊆ matchingReserve m q ∧ Z.card ≤ q ∧ IsUniform H q ∧
        (∀ e ∈ H, (e ∩ matchingInput m q).card ≤ 1) ∧
        (∀ v, degree H v ≤ 2 * 2 ^ (2 * q + 1)) ∧
        ∀ L ⊆ matchingInput m q, ∃ M ⊆ H, ∃ T ⊆ Z,
          IsMatching M ∧ M.biUnion id = (L ∪ matchingReserve m q) \ T ∧ T.card < q := by
  obtain ⟨H, Z, hZ, hZcard, hH, hinter, hdegree, _, hmatch⟩ :=
    exists_bounded_matching_template_with_windows m q hq
  exact ⟨H, Z, hZ, hZcard, hH, hinter, hdegree, hmatch⟩

/-- Divisible input subsets have perfect matchings in the same fixed template. -/
theorem exists_bounded_perfect_matching_template_with_windows (m q : ℕ) (hq : 0 < q) :
    ∃ H : Finset (Finset (MatchingTemplateVertex m q)),
      IsUniform H q ∧ (∀ e ∈ H, (e ∩ matchingInput m q).card ≤ 1) ∧
      (∀ v, degree H v ≤ 2 * 2 ^ (2 * q + 1)) ∧
      (∀ T ∈ H, ∃ i < m, T ⊆ matchingTemplateWindow m q i) ∧
      ∀ L ⊆ matchingInput m q, q ∣ L.card → ∃ M ⊆ H,
        IsMatching M ∧ M.biUnion id = L ∪ matchingReserve m q := by
  obtain ⟨H, Z, hZR, _, hH, hinter, hdegree, hwindow, hmatch⟩ :=
    exists_bounded_matching_template_with_windows m q hq
  refine ⟨H, hH, hinter, hdegree, hwindow, ?_⟩
  intro L hL hdiv
  obtain ⟨M, hMH, T, hTZ, hM, hcover, hsmall⟩ := hmatch L hL
  have hdiv' : q ∣ (L ∪ matchingReserve m q).card := by
    rw [card_union_of_disjoint ((matchingInput_disjoint_reserve m q).mono_left hL),
      card_matchingReserve]
    exact dvd_add hdiv (dvd_mul_left q m)
  have hT : T ⊆ L ∪ matchingReserve m q :=
    hTZ.trans (hZR.trans subset_union_right)
  have hempty := matching_remainder_empty_of_divisible hM
    (fun e he => hH e (hMH he)) hT hcover hsmall hdiv'
  exact ⟨M, hMH, hM, by simpa [hempty] using hcover⟩

theorem exists_bounded_perfect_matching_template (m q : ℕ) (hq : 0 < q) :
    ∃ H : Finset (Finset (MatchingTemplateVertex m q)),
      IsUniform H q ∧ (∀ e ∈ H, (e ∩ matchingInput m q).card ≤ 1) ∧
      (∀ v, degree H v ≤ 2 * 2 ^ (2 * q + 1)) ∧
      ∀ L ⊆ matchingInput m q, q ∣ L.card → ∃ M ⊆ H,
        IsMatching M ∧ M.biUnion id = L ∪ matchingReserve m q := by
  obtain ⟨H, hH, hinter, hdegree, _, hmatch⟩ :=
    exists_bounded_perfect_matching_template_with_windows m q hq
  exact ⟨H, hH, hinter, hdegree, hmatch⟩

end ExistenceOfSteinerSystems
