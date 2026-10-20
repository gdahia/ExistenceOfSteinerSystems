/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerRemainder
public import ExistenceOfDesigns.UniformRefinerDegree
public import ExistenceOfDesigns.RefinerParticipation

/-! # Closing a refiner with bounded remainder

The final remainder has boundedly many edge labels. Its divisible subsets can
therefore be included directly as additional pieces, with a constant cost.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- All divisible subfamilies of the terminal remainder. -/
noncomputable def terminalRefinerFamily (r k : ℕ) (p : ι → Finset α) (Y : Finset ι) :
    Finset (Finset ι) := by
  classical
  exact Y.powerset.filter (IsLabeledDivisible r k p)

omit [DecidableEq ι] in
lemma mem_terminalRefinerFamily {r k : ℕ} {p : ι → Finset α} {Y Q : Finset ι} :
    Q ∈ terminalRefinerFamily r k p Y ↔ Q ⊆ Y ∧ IsLabeledDivisible r k p Q := by
  classical
  simp [terminalRefinerFamily]

omit [DecidableEq ι] in
lemma card_terminalRefinerFamily (r k : ℕ) (p : ι → Finset α) (Y : Finset ι) :
    (terminalRefinerFamily r k p Y).card ≤ 2 ^ Y.card := by
  classical
  exact (card_filter_le _ _).trans_eq (card_powerset _)

/-- A partial refiner becomes a full refiner by admitting the final leftover
as one additional piece. -/
theorem IsLabeledRefinerWithRemainder.finish
    {r k : ℕ} {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledRefinerWithRemainder r k p R X Y H) :
    IsLabeledRefiner r k p R X (H ∪ terminalRefinerFamily r k p Y) := by
  classical
  refine ⟨h.disjoint, ?_, ?_, ?_⟩
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact h.divisible Q hQ
    · exact (mem_terminalRefinerFamily.mp hQ).2
  · intro Q hQ
    rcases mem_union.mp hQ with hQ | hQ
    · exact h.subset Q hQ
    · exact (mem_terminalRefinerFamily.mp hQ).1.trans h.remainder_subset
  · intro L hLX hL
    obtain ⟨J,hJH,hJdisj,hJsub,hJrem⟩ := h.refine L hLX hL
    let T := (L ∪ R) \ J.biUnion id
    have hT : T ∈ terminalRefinerFamily r k p Y :=
      mem_terminalRefinerFamily.mpr ⟨hJrem,h.leftover_divisible hLX hL hJH hJdisj hJsub⟩
    refine ⟨insert T J, ?_, ?_, ?_⟩
    · exact insert_subset (mem_union_right _ hT) (hJH.trans subset_union_left)
    · rw [coe_insert]
      apply hJdisj.insert
      intro Q hQ _
      apply disjoint_left.mpr
      intro i hiT hiQ
      exact (mem_sdiff.mp hiT).2 (mem_biUnion.mpr ⟨Q,hQ,hiQ⟩)
    · rw [biUnion_insert]
      change ((L ∪ R) \ J.biUnion id) ∪ J.biUnion id = R ∪ L
      rw [sdiff_union_of_subset hJsub, union_comm]

lemma terminal_refiner_piece_card {r k C B : ℕ} {p : ι → Finset α}
    {Y : Finset ι} {H : Finset (Finset ι)}
    (hH : ∀ Q ∈ H, Q.card ≤ C) (hY : Y.card ≤ B) :
    ∀ Q ∈ H ∪ terminalRefinerFamily r k p Y, Q.card ≤ max C B := by
  intro Q hQ
  rcases mem_union.mp hQ with hQ | hQ
  · exact (hH Q hQ).trans (le_max_left _ _)
  · exact (card_le_card (mem_terminalRefinerFamily.mp hQ).1).trans
      (hY.trans (le_max_right _ _))

lemma terminal_refiner_label_degree {r k B : ℕ} {p : ι → Finset α}
    {Y : Finset ι} (H : Finset (Finset ι)) (hY : Y.card ≤ B) (i : ι) :
    Pseudorandom.degree (H ∪ terminalRefinerFamily r k p Y) i ≤
      Pseudorandom.degree H i + 2 ^ B := by
  apply (degree_union_le _ _ _).trans
  apply Nat.add_le_add_left
  exact (card_filter_le _ _).trans ((card_terminalRefinerFamily r k p Y).trans
    (Nat.pow_le_pow_right (by omega) hY))

lemma terminal_refiner_subset_degree {r k B : ℕ} {p : ι → Finset α}
    {Y : Finset ι} (H : Finset (Finset ι)) (hY : Y.card ≤ B) (s : Finset α) :
    refinementSubsetDegree p (H ∪ terminalRefinerFamily r k p Y) s ≤
      refinementSubsetDegree p H s + 2 ^ B := by
  unfold refinementSubsetDegree
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    ((card_filter_le _ _).trans ((card_terminalRefinerFamily r k p Y).trans
      (Nat.pow_le_pow_right (by omega) hY))) _)

lemma terminal_refiner_family_card {r k B : ℕ} {p : ι → Finset α}
    {Y : Finset ι} (H : Finset (Finset ι)) (hY : Y.card ≤ B) :
    (H ∪ terminalRefinerFamily r k p Y).card ≤ H.card + 2 ^ B :=
  (card_union_le _ _).trans (Nat.add_le_add_left ((card_terminalRefinerFamily r k p Y).trans
    (Nat.pow_le_pow_right (by omega) hY)) _)

end ExistenceOfDesigns.Uniform
