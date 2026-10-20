/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerFiniteExtension
public import ExistenceOfDesigns.UniformRefinerTerminal

/-! # Full finite refinement certificates with quantitative bounds -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- A full refiner with bounded pieces and participation, controlled support
multiplicity, and reserve and piece incidences. -/
structure RefinedRefinerCertificate {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (r k C M : ℕ) (p : ι → Finset α) (X : Finset ι) (S P : Finset α)
    (D : ℝ) (m : ℕ) (p' : ι ⊕ Fin m → Finset α)
    (R : Finset (ι ⊕ Fin m)) (H : Finset (Finset (ι ⊕ Fin m))) : Prop where
  roots : ∀ i, p' (Sum.inl i) = p i
  new_labels : ∀ e ∈ R, ∃ j, e = Sum.inr j
  refiner : IsLabeledRefiner r k p' R (X.map Function.Embedding.inl) H
  uniform : ∀ e ∈ X.map Function.Embedding.inl ∪ R, (p' e).card = r
  ambient : ∀ e ∈ X.map Function.Embedding.inl ∪ R, p' e ⊆ S
  fresh : ∀ e ∈ R, (p' e ∩ P).Nonempty
  old_card : ∀ Q ∈ H, (Q ∩ X.map Function.Embedding.inl).card ≤ 1
  piece_card : ∀ Q ∈ H, Q.card ≤ C
  participation : ∀ e, Pseudorandom.degree H e ≤ C
  multiplicity : HasSupportMultiplicity p' (X.map Function.Embedding.inl ∪ R) M
  reserve_degree : ∀ s, s.card = r - 1 → (labeledSubsetDegree p' R s : ℝ) ≤ D
  family_degree : ∀ s, s.card = r - 1 → (refinementSubsetDegree p' H s : ℝ) ≤ D

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- The fixed cost of including every divisible subset of the terminal remainder. -/
def terminalRefinerConstant (C B : ℕ) : ℕ := max (max C B) (2 * C + 2 ^ B)

theorem BoundedRefinement.finish_certificate {r k C B μ M : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S P : Finset α} {b : ℝ}
    (t : BoundedRefinement r k C B p X S b)
    (hm : HasSupportMultiplicity p X μ)
    (hR : HasSupportMultiplicity t.support t.reserve M)
    (hflat : ∀ e ∈ t.reserve, (t.support e ∩ P).Nonempty)
    (hYnew : ∀ e ∈ t.remainder, ∃ j, e = Sum.inr j) :
    RefinedRefinerCertificate r k (terminalRefinerConstant C B) (μ + M)
      p X S P (b + (2 ^ B : ℕ)) t.m t.support t.reserve
      (t.family ∪ terminalRefinerFamily r k t.support t.remainder) := by
  classical
  refine ⟨t.old_support, t.fresh, t.refiner.finish, ?_, ?_, hflat,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (mem_powersetCard.mp (t.supported e he)).2
  · intro e he
    exact (mem_powersetCard.mp (t.supported e he)).1
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact t.participation.old_card Q hQ
    · have hd : Disjoint Q (X.map Function.Embedding.inl) := by
        apply disjoint_left.mpr
        intro e heQ heX
        obtain ⟨j, rfl⟩ := hYnew e ((mem_terminalRefinerFamily.mp hQ).1 heQ)
        obtain ⟨i, _, hi⟩ := mem_map.mp heX
        cases hi
      rw [disjoint_iff_inter_eq_empty.mp hd]
      simp
  · intro Q hQ
    exact (terminal_refiner_piece_card t.participation.piece_card t.remainder_card
      Q hQ).trans (le_max_left _ _)
  · intro e
    have hd : Pseudorandom.degree t.family e ≤ 2 * C := by
      by_cases he : e ∈ X.map Function.Embedding.inl ∪ t.reserve
      · exact t.participation.degree e he
      · rw [degree_zero_of_not_input_reserve t.refiner.subset he]
        exact Nat.zero_le _
    exact ((terminal_refiner_label_degree t.family t.remainder_card e).trans
      (Nat.add_le_add_right hd _)).trans (le_max_right _ _)
  · exact (hm.map_labels t.support Function.Embedding.inl t.old_support).union hR
  · intro s hs
    exact (t.degree_bound s hs).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · intro s hs
    have hh := terminal_refiner_subset_degree (r := r) (k := k) (p := t.support)
      t.family t.remainder_card s
    have hh' : (refinementSubsetDegree t.support
        (t.family ∪ terminalRefinerFamily r k t.support t.remainder) s : ℝ) ≤
        refinementSubsetDegree t.support t.family s + (2 ^ B : ℕ) := by
      exact_mod_cast hh
    have hd := t.family_bound s hs
    linarith

end ExistenceOfDesigns.Uniform
