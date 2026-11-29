/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Template
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Reducing parallel-edge multiplicity

A matching template groups parallel edge labels into packets whose size is a
common multiple of the two clique-divisibility moduli. All ungrouped labels
lie in a fixed reserve set of bounded size, regardless of which input labels
are selected. The refinement therefore applies to arbitrary input subsets.

## Main statements

* `exists_parallel_class_refiner`: one parallel class has a refiner with a constant-size remainder
  and bounded label participation.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma labeledPairDegree_constant (e : Finset α) (E : Finset ι) (v : α) :
    labeledPairDegree (fun _ : ι => e) E v = if v ∈ e then E.card else 0 := by
  by_cases hv : v ∈ e <;> simp [labeledPairDegree, hv]

omit [DecidableEq ι] in
/-- A packet of parallel edges is divisible if its cardinality is divisible
by both clique moduli. -/
private lemma labeledPairDivisible_constant (k q : ℕ) (e : Finset α) (E : Finset ι)
    (hq : q ∣ E.card) (hc : k.choose 2 ∣ q) (hd : k - 1 ∣ q) :
    IsLabeledPairDivisible k (fun _ => e) E := by
  constructor
  · exact hc.trans hq
  · intro v
    rw [labeledPairDegree_constant]
    split_ifs
    · exact hd.trans hq
    · exact dvd_zero _

/-- All vertices of a matching template lie in its input or reserve. -/
private lemma matchingInput_union_reserve (m q : ℕ) :
    matchingInput m q ∪ matchingReserve m q = univ := by
  ext v
  cases v <;> simp

/-- One parallel class has a constant-size remainder and bounded participation
of every label in the family of possible divisible packets. -/
theorem exists_parallel_class_refiner (k q m : ℕ) (e : Finset α)
    (hq : 0 < q) (hc : k.choose 2 ∣ q) (hd : k - 1 ∣ q) :
    ∃ Y : Finset (MatchingTemplateVertex m q),
    ∃ H : Finset (Finset (MatchingTemplateVertex m q)),
      IsLabeledPairRefinerWithRemainder k (fun _ => e)
        (matchingReserve m q) (matchingInput m q) Y H ∧
      Y ⊆ matchingReserve m q ∧ Y.card ≤ q ∧
      (∀ Q ∈ H, Q.card = q ∧ (Q ∩ matchingInput m q).card ≤ 1) ∧
      (∀ i, (H.filter (i ∈ ·)).card ≤ 2 * 2 ^ (2 * q + 1)) ∧
      ∀ L ⊆ matchingInput m q, ∃ J ⊆ H,
        (J : Set (Finset (MatchingTemplateVertex m q))).PairwiseDisjoint id ∧
        J.biUnion id ⊆ L ∪ matchingReserve m q ∧
        (L ∪ matchingReserve m q) \ J.biUnion id ⊆ Y := by
  obtain ⟨H, Y, hYR, hYc, hH, hHinter, hHdeg, hmatch⟩ := exists_bounded_matching_template m q hq
  have hforall : ∀ L ⊆ matchingInput m q, ∃ J ⊆ H,
      (J : Set (Finset (MatchingTemplateVertex m q))).PairwiseDisjoint id ∧
      J.biUnion id ⊆ L ∪ matchingReserve m q ∧
      (L ∪ matchingReserve m q) \ J.biUnion id ⊆ Y := by
    intro L hL
    obtain ⟨J, hJH, T, hTY, hJ, hcover, _⟩ := hmatch L hL
    refine ⟨J, hJH, fun Q hQ U hU hQU => hJ Q hQ U hU hQU, ?_, ?_⟩
    · rw [hcover]
      exact sdiff_subset
    · intro i hi
      rw [hcover] at hi
      have hiT : i ∈ T := by
        simp only [mem_sdiff] at hi
        tauto
      exact hTY hiT
  refine ⟨Y, H, ?_, hYR, hYc, fun Q hQ => ⟨hH Q hQ, hHinter Q hQ⟩, hHdeg, hforall⟩
  constructor
  · exact (matchingInput_disjoint_reserve m q).symm
  · exact hYR.trans subset_union_right
  · exact labeledPairDivisible_constant k q e _ (by simp) hc hd
  · intro Q hQ
    exact labeledPairDivisible_constant k q e Q (by rw [hH Q hQ]) hc hd
  · intro Q _
    rw [matchingInput_union_reserve]
    exact subset_univ _
  · intro L hL _
    exact hforall L hL

end ExistenceOfSteinerSystems
