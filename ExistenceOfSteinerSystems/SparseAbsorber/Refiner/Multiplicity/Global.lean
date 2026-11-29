/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ComponentUnion
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Labels
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.SupportClass
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.SupportClassIncidence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global bounded-multiplicity reduction

## Main definitions

* `multiplicityPacketSize`: the packet size used in multiplicity reduction.

## Main statements

* `exists_global_multiplicity_refiner`: every parallel class is refined independently.
* `exists_clique_multiplicity_refiner`: the global construction for the least common multiple of
  the clique moduli.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Refine every parallel class independently. The reserve has exactly `q` labels per input,
while each pair has at most `q` labels in the fixed remainder. -/
theorem exists_global_multiplicity_refiner (k q : ℕ) (p : ι → Finset α)
    (X : Finset ι) (hq : 0 < q) (hc : k.choose 2 ∣ q) (hd : k - 1 ∣ q) :
    ∃ Y : Finset (MultiplicityLabel ι q),
    ∃ H : Finset (Finset (MultiplicityLabel ι q)),
      IsLabeledPairRefinerWithRemainder k (multiplicitySupport p q)
        (multiplicityReserve X q) (multiplicityInput X q) Y H ∧
      Y ⊆ multiplicityReserve X q ∧
      (∀ e, (Y.filter (multiplicitySupport p q · = e)).card ≤ q) ∧
      (∀ Q ∈ H, Q.card = q ∧ (Q ∩ multiplicityInput X q).card ≤ 1) ∧
      (∀ i, (H.filter (i ∈ ·)).card ≤ 2 * 2 ^ (2 * q + 1)) ∧
      (∀ v, (H.filter (fun Q => v ∈ Q.biUnion (multiplicitySupport p q))).card ≤
        (2 * 2 ^ (2 * q + 1)) * (q + 1) * labeledPairDegree p X v) ∧
      RefinesEverySubset (multiplicityReserve X q) (multiplicityInput X q) Y H := by
  classical
  choose Y H href hYR hYcard hQ hpart hall using
    (fun e => exists_labeled_parallel_class_refiner k q p X e hq hc hd)
  let I := X.image p
  let R := fun e => multiplicityReserve (multiplicityFiber p X e) q
  let X₀ := fun e => multiplicityInput (multiplicityFiber p X e) q
  have hdisj : (I : Set (Finset α)).PairwiseDisjoint (fun e => X₀ e ∪ R e) :=
    fun e _ f _ hef => multiplicityComponents_disjoint p X q hef
  have hglobal := IsLabeledPairRefinerWithRemainder.biUnion I R X₀ Y H
    (fun e _ => href e) (fun e _ => hall e) hdisj
  have hallglobal := RefinesEverySubset.biUnion I R X₀ Y H
    (fun e _ => hall e) (fun e _ => (href e).subset) hdisj
  have hRU : I.biUnion R = multiplicityReserve X q := multiplicityReserve_biUnion p X q
  have hXU : I.biUnion X₀ = multiplicityInput X q := multiplicityInput_biUnion p X q
  rw [hRU, hXU] at hglobal hallglobal
  have hsupport : ∀ e ∈ I, ∀ Q ∈ H e, ∀ i ∈ Q, multiplicitySupport p q i = e := by
    intro e _ Q hQe i hiQ
    exact multiplicityComponent_support p X q e ((href e).subset Q hQe hiQ)
  have hpartglobal : ∀ i, ((I.biUnion H).filter (i ∈ ·)).card ≤ 2 * 2 ^ (2 * q + 1) :=
    packet_participation_biUnion_class_le I H (multiplicitySupport p q) _ hsupport hpart
  refine ⟨I.biUnion Y, I.biUnion H, hglobal, ?_, ?_, ?_, hpartglobal, ?_, hallglobal⟩
  · intro i hi
    obtain ⟨e, he, hie⟩ := mem_biUnion.mp hi
    rw [← hRU]
    exact mem_biUnion.mpr ⟨e, he, hYR e hie⟩
  · intro e
    apply (card_le_card (filter_biUnion_class_subset I Y (multiplicitySupport p q) ?_ e)).trans
      (hYcard e)
    intro f hf i hi
    exact multiplicityComponent_support p X q f (mem_union_right _ (hYR f hi))
  · intro Q hQH
    obtain ⟨e, he, hQe⟩ := mem_biUnion.mp hQH
    exact hQ e Q hQe
  · intro v
    have hbound := labeled_family_vertex_incidence_le (multiplicitySupport p q)
      (I.biUnion H) (multiplicityInput X q ∪ multiplicityReserve X q) _
      hglobal.subset (fun i _ => hpartglobal i) v
    rw [degree_multiplicityTotal] at hbound
    simpa only [Nat.mul_assoc] using hbound

/-- The canonical packet size used in clique-divisible multiplicity reduction. -/
abbrev multiplicityPacketSize (k : ℕ) := Nat.lcm (k.choose 2) (k - 1)

lemma multiplicityPacketSize_pos (k : ℕ) (hk : 3 ≤ k) : 0 < multiplicityPacketSize k := by
  apply Nat.lcm_pos
  · exact Nat.choose_pos (by omega)
  · omega

/-- Both clique moduli divide `k * (k - 1)`, so the packet size is at most that product. -/
lemma multiplicityPacketSize_le (k : ℕ) (hk : 3 ≤ k) : multiplicityPacketSize k ≤ k * (k - 1) := by
  apply Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd ?_ (dvd_mul_left _ _))
  rw [Nat.choose_two_right]
  exact Nat.div_dvd_of_dvd (Nat.even_mul_pred_self k).two_dvd

/-- Specialize the global construction to the least common multiple of the clique moduli. -/
theorem exists_clique_multiplicity_refiner (k : ℕ) (hk : 3 ≤ k)
    (p : ι → Finset α) (X : Finset ι) :
    ∃ Y : Finset (MultiplicityLabel ι (multiplicityPacketSize k)),
    ∃ H : Finset (Finset (MultiplicityLabel ι (multiplicityPacketSize k))),
      IsLabeledPairRefinerWithRemainder k (multiplicitySupport p (multiplicityPacketSize k))
        (multiplicityReserve X (multiplicityPacketSize k))
        (multiplicityInput X (multiplicityPacketSize k)) Y H ∧
      Y ⊆ multiplicityReserve X (multiplicityPacketSize k) ∧
      (∀ e, (Y.filter (multiplicitySupport p (multiplicityPacketSize k) · = e)).card ≤
        multiplicityPacketSize k) ∧
      (∀ Q ∈ H, Q.card = multiplicityPacketSize k ∧
        (Q ∩ multiplicityInput X (multiplicityPacketSize k)).card ≤ 1) ∧
      (∀ i, (H.filter (i ∈ ·)).card ≤ 2 * 2 ^ (2 * multiplicityPacketSize k + 1)) ∧
      (∀ v, (H.filter (fun Q => v ∈
        Q.biUnion (multiplicitySupport p (multiplicityPacketSize k)))).card ≤
        (2 * 2 ^ (2 * multiplicityPacketSize k + 1)) *
          (multiplicityPacketSize k + 1) * labeledPairDegree p X v) ∧
      RefinesEverySubset (multiplicityReserve X (multiplicityPacketSize k))
        (multiplicityInput X (multiplicityPacketSize k)) Y H :=
  exists_global_multiplicity_refiner k _ p X (multiplicityPacketSize_pos k hk)
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)

end ExistenceOfSteinerSystems
