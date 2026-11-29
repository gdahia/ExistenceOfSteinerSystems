/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Labels
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Participation certificates for global multiplicity reduction

## Main statements

* `multiplicity_refinement_participation`: packets meeting the input in at most one label give
  participation at most `2 * 2 ^ (2 * q + 1)`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {ι : Type*} [DecidableEq ι]

private lemma multiplicity_packet_bound (q : ℕ) : q ≤ 2 * 2 ^ (2 * q + 1) := by
  have h : 2 * q + 1 < 2 ^ (2 * q + 1) := Nat.lt_two_pow_self
  omega

lemma multiplicity_refinement_participation (X : Finset ι) (q : ℕ)
    (Y : Finset (MultiplicityLabel ι q)) (H : Finset (Finset (MultiplicityLabel ι q)))
    (hY : Y ⊆ multiplicityReserve X q)
    (hQ : ∀ Q ∈ H, Q.card = q ∧ (Q ∩ multiplicityInput X q).card ≤ 1)
    (hpart : ∀ i, (H.filter (i ∈ ·)).card ≤ 2 * 2 ^ (2 * q + 1)) :
    HasRefinementParticipation (2 * 2 ^ (2 * q + 1))
      (multiplicityReserve X q) (multiplicityInput X q) Y H := by
  have hXY : multiplicityInput X q ∩ Y = ∅ :=
    disjoint_iff_inter_eq_empty.mp ((multiplicityInput_disjoint_reserve X q).mono_right hY)
  refine ⟨?_, fun Q hQH => (hQ Q hQH).2, ?_, fun i _ => hpart i,
    fun i _ => hpart i, ?_⟩
  · intro Q hQH
    rw [(hQ Q hQH).1]
    exact multiplicity_packet_bound q
  · intro Q _
    rw [hXY]
    exact disjoint_empty_right _
  · intro i _
    exact (hpart i).trans (by omega)

end ExistenceOfSteinerSystems
