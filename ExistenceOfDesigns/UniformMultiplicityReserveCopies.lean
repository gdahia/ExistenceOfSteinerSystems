/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformMultiplicityReserveInterface
public import ExistenceOfDesigns.UniformMultiplicityReserveChoices
public import ExistenceOfDesigns.UniformReserveOverlap

/-! # Labeled copies of demands and their aggregate resource load -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- Labeled copies of each reserve edge, indexed by its multiplicity demand. -/
abbrev ReserveDemandCopies (E : Finset (Finset α)) (l : Finset α → ℕ) :=
  (e : E) × Fin (l e.val)

omit [DecidableEq α] in
lemma sum_reserveDemandCopies (E : Finset (Finset α)) (l f : Finset α → ℕ) :
    (∑ a : ReserveDemandCopies E l, f a.1.val) = ∑ e ∈ E, l e * f e := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact sum_coe_sort E (fun e => l e * f e)

omit [DecidableEq α] in
lemma card_filter_reserveDemandCopies (E : Finset (Finset α)) (l : Finset α → ℕ)
    (p : Finset α → Prop) [DecidablePred p] :
    (univ.filter (fun a : ReserveDemandCopies E l => p a.1.val)).card =
      ∑ e ∈ E.filter p, l e := by
  rw [card_eq_sum_ones, sum_filter]
  have hh := sum_reserveDemandCopies E l (fun e => if p e then 1 else 0)
  rw [hh, sum_filter]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp

lemma reserveDemandCopies_root_count (E : Finset (Finset α)) (l : Finset α → ℕ)
    (e : Finset α) (he : e ∈ E) :
    (univ.filter (fun a : ReserveDemandCopies E l => a.1.val = e)).card = l e := by
  rw [card_filter_reserveDemandCopies E l (fun f => f = e)]
  have hh : E.filter (fun f => f = e) = {e} := by
    ext f
    simp only [mem_filter, mem_singleton]
    constructor
    · exact And.right
    · rintro rfl
      exact ⟨he, rfl⟩
  rw [hh, sum_singleton]

lemma positive_multiplicity_support_degree (r : ℕ) (V : Finset α) (l : Finset α → ℕ)
    (s : Finset α) :
    subsetDegree ((V.powersetCard r).filter (fun e => 0 < l e)) s ≤
      multiplicityDegree r V l s := by
  unfold subsetDegree multiplicityDegree
  rw [card_eq_sum_ones]
  calc
    _ ≤ ∑ e ∈ ((V.powersetCard r).filter (fun e => 0 < l e)).filter (s ⊆ ·), l e := by
      apply sum_le_sum
      intro e he
      exact (mem_filter.mp (mem_filter.mp he).1).2
    _ ≤ _ := sum_le_sum_of_subset (by
      intro e he
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)

lemma sum_multiplicity_reserve_resource_degree_le
    (V : Finset α) (r k ℓ d : ℕ) (hr : 0 < r) (hrk : r < k)
    (R Z : Finset (Finset α)) (hR : R ⊆ V.powersetCard r)
    (l : Finset α → ℕ) (hl : ∀ e ∈ V.powersetCard r, l e ≤ ℓ)
    (hdeg : ∀ s, s.card = r - 1 → multiplicityDegree r V l s ≤ d)
    (f : Finset α) :
    (∑ a : ReserveDemandCopies (V.powersetCard r) l,
      Pseudorandom.degree (avoidingReserveChoices V r k R Z a.1.val) f) ≤
        ℓ * (2 ^ r * d * V.card ^ (k - r - 1)) := by
  rw [sum_reserveDemandCopies (V.powersetCard r) l
    (fun e => Pseudorandom.degree (avoidingReserveChoices V r k R Z e) f)]
  by_cases hf : f ∈ R
  · let L := ((V.powersetCard r).filter (fun e => 0 < l e)).erase f
    have hL : L ⊆ V.powersetCard r := (erase_subset f _).trans (filter_subset _ _)
    have hLd : ∀ s, s.card = r - 1 → subsetDegree L s ≤ d := by
      intro s hs
      exact (subsetDegree_mono (erase_subset f _) s).trans
        ((positive_multiplicity_support_degree r V l s).trans (hdeg s hs))
    have heq : (∑ e ∈ V.powersetCard r,
        l e * Pseudorandom.degree (avoidingReserveChoices V r k R Z e) f) =
        ∑ e ∈ L, l e * Pseudorandom.degree (avoidingReserveChoices V r k R Z e) f := by
      apply (sum_subset hL ?_).symm
      intro e he heL
      by_cases heq : e = f
      · subst e
        have hz := (avoidingReserveChoices_degree_le V r k R Z f f).trans_eq
          (cliqueReserveChoices_root_degree V r k R f)
        simp only [Nat.le_zero] at hz
        rw [hz, mul_zero]
      · have hz : l e = 0 := by
          have hh : ¬ 0 < l e := fun hp => heL (mem_erase.mpr ⟨heq, mem_filter.mpr ⟨he, hp⟩⟩)
          omega
        rw [hz, zero_mul]
    rw [heq]
    calc
      _ ≤ ∑ e ∈ L, ℓ * Pseudorandom.codegree (cliqueHypergraph V r k) e f := by
        apply sum_le_sum
        intro e he
        exact Nat.mul_le_mul (hl e (hL he))
          ((avoidingReserveChoices_degree_le V r k R Z e f).trans
            (cliqueReserveChoices_degree_le V r k R e f))
      _ = ℓ * ∑ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V r k) e f := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left ℓ (sum_cliqueHypergraph_codegree_le hr hrk hL hLd
        (hR hf) (notMem_erase _ _))
  · have hz (e : Finset α) : Pseudorandom.degree (avoidingReserveChoices V r k R Z e) f = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (avoidingReserveChoices_degree_le V r k R Z e f).trans_eq
        (cliqueReserveChoices_degree_eq_zero hf)
    simp only [hz, mul_zero, sum_const_zero, Nat.zero_le]

end ExistenceOfDesigns.Uniform
