/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Clique
import Aesop.Frontend.Tactic
import Aesop.Main
import ExistenceOfSteinerSystems.Hypergraph.CliqueOverlap
import ExistenceOfSteinerSystems.Reserve.Matching
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Completing uncovered pairs inside a reserve

For an uncovered pair `e`, a candidate consists of the other pairs of a
`k`-clique, all lying in the reserve. Haxell's theorem selects disjoint
candidates, so every uncovered pair is covered without reusing any reserve pair.

## Main definitions

* `cliqueReserveChoices`: the reserve edges completing `e` to one of the available cliques.

## Main statements

* `exists_cliquePacking_covering_leftover`: reserve completions cover all leftover pairs under
  candidate and usage bounds.
* `exists_cliquePacking_covering_sparse_leftover`: a locally sparse leftover is covered when every
  pair has many reserve completions.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- Reserve edges that complete `e` to one of the available cliques. -/
def cliqueReserveChoices (V : Finset α) (k : ℕ) (R : Finset (Finset α)) (e : Finset α) :
    Finset (Finset (Finset α)) :=
  ((cliqueHypergraph V k).filter (fun Q => e ∈ Q ∧ Q.erase e ⊆ R)).image (·.erase e)

private lemma mem_cliqueReserveChoices {V : Finset α} {k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} :
    C ∈ cliqueReserveChoices V k R e ↔
      ∃ Q ∈ cliqueHypergraph V k, e ∈ Q ∧ Q.erase e ⊆ R ∧ Q.erase e = C := by
  simp only [cliqueReserveChoices, mem_image, mem_filter]
  aesop

lemma cliqueReserveChoices_subset {V : Finset α} {k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} (hC : C ∈ cliqueReserveChoices V k R e) :
    C ⊆ R := by
  obtain ⟨Q, _, _, hQR, rfl⟩ := mem_cliqueReserveChoices.mp hC
  exact hQR

lemma cliqueReserveChoices_size {V : Finset α} {k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} (hC : C ∈ cliqueReserveChoices V k R e) :
    C.card = k.choose 2 - 1 := by
  obtain ⟨Q, hQ, heQ, _, rfl⟩ := mem_cliqueReserveChoices.mp hC
  rw [card_erase_of_mem heQ, cliqueHypergraph_uniform V k Q hQ]

private lemma cliqueReserveChoices_insert {V : Finset α} {k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} (hC : C ∈ cliqueReserveChoices V k R e) :
    insert e C ∈ cliqueHypergraph V k := by
  obtain ⟨Q, hQ, heQ, _, rfl⟩ := mem_cliqueReserveChoices.mp hC
  simpa only [insert_erase heQ] using hQ

/-- Erasing the distinguished pair does not identify two candidate cliques. -/
private lemma cliqueReserveChoices_card (V : Finset α) (k : ℕ) (R : Finset (Finset α))
    (e : Finset α) :
    (cliqueReserveChoices V k R e).card =
      ((cliqueHypergraph V k).filter (fun Q => e ∈ Q ∧ Q.erase e ⊆ R)).card := by
  apply card_image_of_injOn
  intro Q hQ Q' hQ' heq
  have heQ := (mem_filter.mp hQ).2.1
  have heQ' := (mem_filter.mp hQ').2.1
  simpa only [insert_erase heQ, insert_erase heQ'] using congrArg (insert e) heq

/-- Resource usage is bounded by the complete clique hypergraph's codegrees. -/
private lemma cliqueReserveChoices_degree_le (V : Finset α) (k : ℕ) (R : Finset (Finset α))
    (e f : Finset α) :
    Pseudorandom.degree (cliqueReserveChoices V k R e) f ≤
      Pseudorandom.codegree (cliqueHypergraph V k) e f := by
  unfold Pseudorandom.degree cliqueReserveChoices
  rw [filter_image]
  apply (card_image_le).trans
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ, hfQ⟩ := mem_filter.mp hQ
  obtain ⟨hQ, heQ, _⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨hQ, heQ, mem_of_mem_erase hfQ⟩

/-- A pair outside the reserve never appears as a resource. -/
private lemma cliqueReserveChoices_degree_eq_zero {V : Finset α} {k : ℕ}
    {R : Finset (Finset α)} {e f : Finset α} (hf : f ∉ R) :
    Pseudorandom.degree (cliqueReserveChoices V k R e) f = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro C hC hfC
  exact hf (cliqueReserveChoices_subset hC hfC)

private lemma cliqueReserveChoices_root_degree (V : Finset α) (k : ℕ)
    (R : Finset (Finset α)) (e : Finset α) :
    Pseudorandom.degree (cliqueReserveChoices V k R e) e = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro C hC heC
  obtain ⟨Q, _, _, _, rfl⟩ := mem_cliqueReserveChoices.mp hC
  exact (mem_erase.mp heC).1 rfl

/-- All possible completions through a fixed pair, before choosing the reserve. -/
lemma cliqueReserveChoices_full_card {V : Finset α} {k : ℕ} (hk : 2 ≤ k)
    {e : Finset α} (he : e ∈ V.powersetCard 2) :
    (cliqueReserveChoices V k (V.powersetCard 2) e).card =
      (V.card - 2).choose (k - 2) := by
  rw [cliqueReserveChoices_card]
  have hfilter : (cliqueHypergraph V k).filter
      (fun Q => e ∈ Q ∧ Q.erase e ⊆ V.powersetCard 2) =
      (cliqueHypergraph V k).filter (e ∈ ·) := by
    apply filter_congr
    intro Q hQ
    exact and_iff_left (fun f hf => cliqueHypergraph_vertex hQ (mem_of_mem_erase hf))
  rw [hfilter]
  exact cliqueHypergraph_degree hk he

/-- Restricting the reserve just filters the family of all possible completions. -/
lemma cliqueReserveChoices_filter (V : Finset α) (k : ℕ) (R : Finset (Finset α))
    (e : Finset α) :
    (cliqueReserveChoices V k (V.powersetCard 2) e).filter (· ⊆ R) =
      cliqueReserveChoices V k R e := by
  ext C
  simp only [mem_filter, mem_cliqueReserveChoices]
  constructor
  · rintro ⟨⟨Q, hQ, heQ, _, rfl⟩, hQR⟩
    exact ⟨Q, hQ, heQ, hQR, rfl⟩
  · rintro ⟨Q, hQ, heQ, hQR, rfl⟩
    exact ⟨⟨Q, hQ, heQ,
      fun f hf => cliqueHypergraph_vertex hQ (mem_of_mem_erase hf), rfl⟩, hQR⟩

/-- The family of completions has maximum degree bounded by clique codegrees. -/
lemma cliqueReserveChoices_max_degree (V : Finset α) {k : ℕ} (hk : 3 ≤ k)
    (R : Finset (Finset α)) (e f : Finset α) :
    Pseudorandom.degree (cliqueReserveChoices V k R e) f ≤
      (V.card - 3).choose (k - 3) := by
  by_cases hef : e = f
  · subst f
    rw [cliqueReserveChoices_root_degree]
    exact Nat.zero_le _
  · exact (cliqueReserveChoices_degree_le V k R e f).trans
      (cliqueHypergraph_codegree_le V hk e f hef)

/-- Cover all leftover pairs using reserve completions, under candidate and usage bounds. -/
theorem exists_cliquePacking_covering_leftover
    (V : Finset α) (k D : ℕ) (hk : 3 ≤ k) (L R : Finset (Finset α))
    (hLR : Disjoint L R)
    (hmany : ∀ e ∈ L, (2 * k.choose 2 - 3) * D < (cliqueReserveChoices V k R e).card)
    (hdegree : ∀ f ∈ R, ∑ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V k) e f ≤ D) :
    ∃ P B, L ⊆ P ∧ P ⊆ L ∪ R ∧ IsPairDecomposition k P B := by
  have hr : 2 ≤ k.choose 2 := by
    have h := Nat.choose_le_choose 2 hk
    norm_num at h
    omega
  have huse : ∀ f, ∑ e : {e // e ∈ L},
      Pseudorandom.degree (cliqueReserveChoices V k R e.val) f ≤ D := by
    intro f
    by_cases hf : f ∈ R
    · calc
        _ ≤ ∑ e : {e // e ∈ L}, Pseudorandom.codegree (cliqueHypergraph V k) e.val f :=
          sum_le_sum (fun e _ => cliqueReserveChoices_degree_le V k R e.val f)
        _ = ∑ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V k) e f := by
          exact Finset.sum_coe_sort L
            (fun e => Pseudorandom.codegree (cliqueHypergraph V k) e f)
        _ ≤ D := hdegree f hf
    · simp only [cliqueReserveChoices_degree_eq_zero hf, sum_const_zero]
      exact Nat.zero_le D
  obtain ⟨M, hM, hLM, hMR, hchoices⟩ :=
    exists_matching_covering_demands L R hLR (k.choose 2) D hr
      (fun e => cliqueReserveChoices V k R e.val)
      (fun _ _ hC => (cliqueReserveChoices_size hC).le)
      (fun _ _ hC => cliqueReserveChoices_subset hC)
      (fun e => hmany e.val e.property) huse
  have hMH : M ⊆ cliqueHypergraph V k := by
    intro Q hQ
    obtain ⟨e, C, hC, rfl⟩ := hchoices Q hQ
    exact cliqueReserveChoices_insert hC
  obtain ⟨B, _, hB⟩ := cliqueHypergraph_matching_decomposition hMH hM
  exact ⟨M.biUnion id, B, hLM, hMR, hB⟩

/-- A locally sparse leftover can be covered if every pair has sufficiently many
reserve completions. The resource-usage bound is discharged by clique counting. -/
theorem exists_cliquePacking_covering_sparse_leftover
    (V : Finset α) (k d : ℕ) (hk : 3 ≤ k) (L R : Finset (Finset α))
    (hL : L ⊆ V.powersetCard 2) (hR : R ⊆ V.powersetCard 2)
    (hLR : Disjoint L R) (hdeg : ∀ v ∈ V, Pseudorandom.degree L v ≤ d)
    (hmany : ∀ e ∈ L,
      (2 * k.choose 2 - 3) *
        ((2 * d) * (V.card - 3).choose (k - 3) +
          (V.card * d) * (if 4 ≤ k then (V.card - 4).choose (k - 4) else 0)) <
        (cliqueReserveChoices V k R e).card) :
    ∃ P B, L ⊆ P ∧ P ⊆ L ∪ R ∧ IsPairDecomposition k P B := by
  apply exists_cliquePacking_covering_leftover V k _ hk L R hLR hmany
  intro f hf
  apply (sum_cliqueHypergraph_codegree_le hk hL hdeg (hR hf)
    (fun hfL => disjoint_left.mp hLR hfL hf)).trans
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (pair_card_le_of_degree_le hL hdeg)) _

end ExistenceOfSteinerSystems
