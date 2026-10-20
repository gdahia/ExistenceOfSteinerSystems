/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerMultiplicityClass
public import ExistenceOfDesigns.RefinerMultiplicityGlobalBounds
public import ExistenceOfDesigns.UniformRefinerMultiplicityBounds
public import ExistenceOfDesigns.UniformRefinerComponentUnion

/-! # Global bounded-multiplicity reduction -/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Refine every parallel class independently. The reserve has exactly `q` labels per input,
while each pair has at most `q` labels in the fixed remainder. -/
theorem exists_global_multiplicity_refiner (r k q : ℕ) (p : ι → Finset α)
    (X : Finset ι) (hq : 0 < q) (hmod : ∀ j < r, (k - j).choose (r - j) ∣ q) :
    ∃ Y : Finset (MultiplicityLabel ι q),
    ∃ H : Finset (Finset (MultiplicityLabel ι q)),
      IsLabeledRefinerWithRemainder r k (multiplicitySupport p q)
        (multiplicityReserve X q) (multiplicityInput X q) Y H ∧
      Y ⊆ multiplicityReserve X q ∧
      (∀ e, (Y.filter (multiplicitySupport p q · = e)).card ≤ q) ∧
      (∀ Q ∈ H, Q.card = q ∧ (Q ∩ multiplicityInput X q).card ≤ 1) ∧
      (∀ i, (H.filter (i ∈ ·)).card ≤ 2 * 2 ^ (2 * q + 1)) ∧
      (∀ v, (H.filter (fun Q => v ⊆ Q.biUnion (multiplicitySupport p q))).card ≤
        (2 * 2 ^ (2 * q + 1)) * (q + 1) * labeledSubsetDegree p X v) ∧
      RefinesEverySubset (multiplicityReserve X q) (multiplicityInput X q) Y H := by
  classical
  choose Y H href hYR hYcard hQ hpart hall using
    (fun e => exists_labeled_parallel_class_refiner r k q p X e hq hmod)
  let I := X.image p
  let R := fun e => multiplicityReserve (multiplicityFiber p X e) q
  let X₀ := fun e => multiplicityInput (multiplicityFiber p X e) q
  have hdisj : (I : Set (Finset α)).PairwiseDisjoint (fun e => X₀ e ∪ R e) :=
    fun e _ f _ hef => multiplicityComponents_disjoint p X q hef
  have hglobal := IsLabeledRefinerWithRemainder.biUnion I R X₀ Y H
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
    have hbound := parallel_family_subset_incidence_le (multiplicitySupport p q)
      (I.biUnion H) (multiplicityInput X q ∪ multiplicityReserve X q) _
      hglobal.subset (fun i _ => hpartglobal i)
      (by
        intro Q hQmem
        obtain ⟨e, he, hQe⟩ := mem_biUnion.mp hQmem
        exact card_pos.mp (by rw [(hQ e Q hQe).1]; exact hq))
      (by
        intro Q hQ i hi j hj
        obtain ⟨e, he, hQe⟩ := mem_biUnion.mp hQ
        exact (hsupport e he Q hQe i hi).trans (hsupport e he Q hQe j hj).symm) v
    rw [degree_multiplicityTotal] at hbound
    simpa only [Nat.mul_assoc] using hbound

end ExistenceOfDesigns.Uniform
