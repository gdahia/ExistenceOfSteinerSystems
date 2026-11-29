/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegralDecomposition.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Nonnegative integer clique decompositions

The switching construction can be checked using integer incidence vectors.
When the resulting coefficients are nonnegative and every target edge has
coefficient one, their positive support is an actual pair decomposition.

## Main definitions

* `integerIndicator`: the indicator vector of a finite set, as an integer function.

## Main statements

* `exists_pairDecomposition_of_nonnegative_incidence`: a nonnegative integral clique decomposition
  is an ordinary decomposition.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma existsUnique_positive_of_sum_eq_one (S : Finset ι) (w : ι → ℤ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1) :
    ∃! i, i ∈ S ∧ 0 < w i := by
  classical
  have hex : ∃ i ∈ S, 0 < w i := by
    by_contra h
    push Not at h
    have hle : ∑ i ∈ S, w i ≤ 0 := by
      calc
        _ ≤ ∑ _i ∈ S, 0 := sum_le_sum h
        _ = 0 := by simp
    omega
  obtain ⟨i, hi, hwi⟩ := hex
  have hi1 : w i = 1 := by
    have hle := single_le_sum hw hi
    omega
  have herase : ∑ j ∈ S.erase i, w j = 0 := by
    have h := sum_erase_add S w hi
    omega
  refine ⟨i, ⟨hi, hwi⟩, ?_⟩
  intro j hj
  by_contra hji
  have hle : w j ≤ ∑ l ∈ S.erase i, w l :=
    single_le_sum (fun l hl => hw l (mem_of_mem_erase hl)) (mem_erase.mpr ⟨hji, hj.1⟩)
  omega

/-- The indicator vector of a finite set, regarded as an integer function. -/
@[expose] def integerIndicator (S : Finset ι) : ι → ℤ := fun i => if i ∈ S then 1 else 0

@[simp] private lemma integerIndicator_apply (S : Finset ι) (i : ι) :
    integerIndicator S i = if i ∈ S then 1 else 0 := rfl

private lemma integerIndicator_nonneg (S : Finset ι) (i : ι) : 0 ≤ integerIndicator S i := by
  simp only [integerIndicator]
  split_ifs <;> simp_all

lemma integerIndicator_sum_nonneg {T : Type*} [Fintype T] (B : T → Finset ι) (b : ι) :
    0 ≤ (∑ i, integerIndicator (B i)) b := by
  rw [Finset.sum_apply]
  exact sum_nonneg (fun i _ => integerIndicator_nonneg (B i) b)

lemma integerIndicator_union {S T : Finset ι} (h : Disjoint S T) :
    integerIndicator (S ∪ T) = integerIndicator S + integerIndicator T := by
  ext i
  have hn : ¬(i ∈ S ∧ i ∈ T) := fun hi => disjoint_left.mp h hi.1 hi.2
  simp only [integerIndicator, mem_union, Pi.add_apply]
  split_ifs <;> simp_all

lemma integerIndicator_sdiff {S T : Finset ι} (h : T ⊆ S) :
    integerIndicator (S \ T) = integerIndicator S - integerIndicator T := by
  ext i
  have hi := @h i
  simp only [integerIndicator, mem_sdiff, Pi.sub_apply]
  split_ifs <;> simp_all

lemma integerIndicator_singleton (i : ι) : integerIndicator {i} = Pi.single i 1 := by
  ext j
  simp [Pi.single_apply]

lemma integerIndicator_eq_sum_single (S : Finset ι) :
    integerIndicator S = ∑ i ∈ S, Pi.single i 1 := by
  ext j
  simp [Pi.single_apply]

/-- Selecting distinct occurrences from block families cannot subtract more
than the total number of available occurrences of any block. -/
lemma selected_block_coefficients_le {I J : Type*} [Fintype I] [Fintype J]
    (B : I → Finset ι) (f : J ↪ (Σ i : I, {b : ι // b ∈ B i})) (b : ι) :
    (∑ j, (Pi.single (f j).2.val 1 : ι → ℤ) b) ≤ ∑ i, integerIndicator (B i) b := by
  classical
  let T := Σ i : I, {c : ι // c ∈ B i}
  have hs : (∑ t : T, (Pi.single t.2.val 1 : ι → ℤ) b) =
      ∑ i, integerIndicator (B i) b := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i hi
    rw [← sum_subtype (B i) (fun _ => Iff.rfl) (fun c => (Pi.single c 1 : ι → ℤ) b)]
    simp [Pi.single_apply]
  rw [← hs]
  calc
    _ = ∑ t ∈ univ.image f, (Pi.single t.2.val 1 : ι → ℤ) b := by
      rw [sum_image]
      exact fun _ _ _ _ h => f.injective h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => by
      simp only [Pi.single_apply]
      split_ifs <;> omega)

variable [Fintype α]

/-- A nonnegative integral clique decomposition is an ordinary decomposition. -/
theorem exists_pairDecomposition_of_nonnegative_incidence {k : ℕ}
    {E : Finset (Finset α)} (hE : Pseudorandom.IsUniform E 2)
    (w : Finset α → ℤ) (hw : ∀ b ∈ univ.powersetCard k, 0 ≤ w b)
    (hinc : integralCliqueIncidence k w = integerIndicator E) :
    ∃ B, IsPairDecomposition k E B := by
  let K := (univ : Finset α).powersetCard k
  let B := K.filter (fun b => 0 < w b)
  have hsum (e : Finset α) :
      (∑ b ∈ K, if e ∈ b.powersetCard 2 then w b else 0) = if e ∈ E then 1 else 0 :=
    congrFun hinc e
  have hnonneg (e b : Finset α) (hb : b ∈ K) :
      0 ≤ if e ∈ b.powersetCard 2 then w b else 0 := by
    split_ifs
    · exact hw b hb
    · omega
  refine ⟨B, IsPairDecomposition.of_unique_cover hE ?_ ?_ ?_⟩
  · intro b hb
    exact (mem_powersetCard.mp (mem_filter.mp hb).1).2
  · intro b hb e heb
    obtain ⟨hbK, hwb⟩ := mem_filter.mp hb
    have hle := single_le_sum (hnonneg e) hbK
    rw [ite_eq_left heb, hsum] at hle
    by_contra heE
    rw [ite_eq_right heE] at hle
    omega
  · intro e he
    obtain ⟨b, hb, hu⟩ := existsUnique_positive_of_sum_eq_one K
      (fun b => if e ∈ b.powersetCard 2 then w b else 0) (hnonneg e)
      (by rw [hsum, ite_eq_left he])
    have hmem (b : Finset α) :
        (b ∈ K ∧ 0 < if e ∈ b.powersetCard 2 then w b else 0) ↔
          b ∈ B ∧ e ⊆ b := by
      simp only [B, mem_filter, mem_powersetCard, hE e he, and_true]
      by_cases heb : e ⊆ b <;> simp [heb]
    exact ⟨b, (hmem b).mp hb, fun c hc => hu c ((hmem c).mpr hc)⟩

/-- The indicator of a genuine block decomposition has the expected incidence. -/
lemma IsPairDecomposition.integral_incidence {k : ℕ} (hk : 2 ≤ k)
    {E B : Finset (Finset α)} (h : IsPairDecomposition k E B) :
    integralCliqueIncidence k (integerIndicator B) = integerIndicator E := by
  ext e
  change (∑ b ∈ univ.powersetCard k,
    if e ∈ b.powersetCard 2 then integerIndicator B b else 0) = _
  have hBK : B ⊆ (univ : Finset α).powersetCard k := fun b hb =>
    mem_powersetCard.mpr ⟨subset_univ _, h.1 b hb⟩
  have hreduce : (∑ b ∈ univ.powersetCard k,
      if e ∈ b.powersetCard 2 then integerIndicator B b else 0) =
        ∑ b ∈ B, if e ∈ b.powersetCard 2 then (1 : ℤ) else 0 := by
    calc
      _ = ∑ b ∈ B, if e ∈ b.powersetCard 2 then integerIndicator B b else 0 := by
        symm
        apply sum_subset hBK
        intro b hb hbB
        simp [hbB]
      _ = _ := sum_congr rfl (fun b hb => by simp [hb])
  rw [hreduce]
  by_cases he : e ∈ E
  · obtain ⟨b, ⟨hb, heb⟩, hu⟩ := h.existsUnique_block hk he
    rw [sum_eq_single b]
    · simp [he, mem_powersetCard, heb, h.uniform_pairs e he]
    · intro c hc hcb
      have hne : e ∉ c.powersetCard 2 := fun hec =>
        hcb (hu c ⟨hc, (mem_powersetCard.mp hec).1⟩)
      simp [hne]
    · exact fun hnb => False.elim (hnb hb)
  · rw [show integerIndicator E e = 0 by simp [he]]
    apply sum_eq_zero
    intro b hb
    have hne : e ∉ b.powersetCard 2 := fun heb => he (h.pairs_subset hb heb)
    simp [hne]

end ExistenceOfSteinerSystems
