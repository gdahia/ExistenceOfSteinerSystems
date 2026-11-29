/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Clique
import ExistenceOfSteinerSystems.Hypergraph.CliqueOverlap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Clique counts after deleting a sparse graph

Each lost clique through a surviving pair contains a deleted pair. Counting
these incidences and using the overlap estimates bounds the loss of auxiliary
degree in terms of the maximum degree of the deleted graph.

## Main definitions

* `survivingCliques`: the auxiliary hypergraph of cliques avoiding all pairs in `F`.

## Main statements

* `survivingCliques_degree_deficit`: a lower bound on the number of surviving cliques through a
  surviving pair.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {β : Type*} [DecidableEq β]

private lemma degree_le_avoiding_degree_add_codegrees (H : Finset (Finset β)) (F : Finset β)
    (e : β) :
    degree H e ≤ degree (H.filter (fun Q => Disjoint Q F)) e +
      ∑ f ∈ F, codegree H f e := by
  let T := H.filter (e ∈ ·)
  have hsplit := card_filter_add_card_filter_not (s := T) (p := fun Q => Disjoint Q F)
  have hbad := card_meet_le T F
  have hgood : (T.filter (fun Q => Disjoint Q F)).card =
      degree (H.filter (fun Q => Disjoint Q F)) e := by
    unfold degree T
    congr 1
    ext Q
    simp only [mem_filter]
    tauto
  have hcode : ∑ f ∈ F, degree T f = ∑ f ∈ F, codegree H f e := by
    apply sum_congr rfl
    intro f _
    unfold degree codegree T
    congr 1
    ext Q
    simp only [mem_filter]
    tauto
  rw [hgood] at hsplit
  rw [hcode] at hbad
  change (T.filter (fun Q => ¬Disjoint Q F)).card ≤ _ at hbad
  change T.card ≤ _
  omega

variable {α : Type*} [DecidableEq α]

/-- The auxiliary hypergraph of cliques avoiding all pairs in `F`. -/
@[expose] def survivingCliques (V : Finset α) (k : ℕ) (F : Finset (Finset α)) :
    Finset (Finset (Finset α)) :=
  (cliqueHypergraph V k).filter (fun Q => Disjoint Q F)

private lemma survivingCliques_subset (V : Finset α) (k : ℕ) (F : Finset (Finset α)) :
    survivingCliques V k F ⊆ cliqueHypergraph V k := filter_subset _ _

private lemma survivingCliques_uniform (V : Finset α) (k : ℕ) (F : Finset (Finset α)) :
    IsUniform (survivingCliques V k F) (k.choose 2) :=
  fun Q hQ => cliqueHypergraph_uniform V k Q (mem_filter.mp hQ).1

lemma survivingCliques_degree_le {V : Finset α} {k : ℕ} (hk : 2 ≤ k)
    (F : Finset (Finset α)) (e : Finset α) :
    degree (survivingCliques V k F) e ≤ (V.card - 2).choose (k - 2) := by
  apply (degree_mono (survivingCliques_subset V k F) e).trans
  by_cases he : e ∈ V.powersetCard 2
  · exact (cliqueHypergraph_degree hk he).le
  · rw [cliqueHypergraph_degree_eq_zero he]
    exact Nat.zero_le _

lemma survivingCliques_codegree_le {V : Finset α} {k : ℕ} (hk : 3 ≤ k)
    (F : Finset (Finset α)) (e f : Finset α) (hef : e ≠ f) :
    codegree (survivingCliques V k F) e f ≤ (V.card - 3).choose (k - 3) :=
  (codegree_mono (survivingCliques_subset V k F) e f).trans
    (cliqueHypergraph_codegree_le V hk e f hef)

private lemma survivingCliques_card_le (V : Finset α) {k : ℕ} (hk : 2 ≤ k)
    (F : Finset (Finset α)) :
    (survivingCliques V k F).card ≤ V.card.choose k :=
  (card_le_card (survivingCliques_subset V k F)).trans_eq (cliqueHypergraph_card V hk)

private lemma survivingCliques_vertex {V : Finset α} {k : ℕ} {F Q : Finset (Finset α)}
    (hQ : Q ∈ survivingCliques V k F) {e : Finset α} (heQ : e ∈ Q) :
    e ∈ V.powersetCard 2 \ F :=
  mem_sdiff.mpr ⟨cliqueHypergraph_vertex (mem_filter.mp hQ).1 heQ,
    fun heF => disjoint_left.mp (mem_filter.mp hQ).2 heQ heF⟩

/-- An explicit lower bound on the number of surviving cliques through a surviving pair. -/
theorem survivingCliques_degree_deficit {V : Finset α} {k d : ℕ} (hk : 3 ≤ k)
    {F : Finset (Finset α)} (hF : F ⊆ V.powersetCard 2)
    (hdeg : ∀ v ∈ V, degree F v ≤ d) {e : Finset α} (he : e ∈ V.powersetCard 2 \ F) :
    (V.card - 2).choose (k - 2) ≤ degree (survivingCliques V k F) e +
      ((2 * d) * (V.card - 3).choose (k - 3) +
        (V.card * d) * (if 4 ≤ k then (V.card - 4).choose (k - 4) else 0)) := by
  have h := degree_le_avoiding_degree_add_codegrees (cliqueHypergraph V k) F e
  rw [cliqueHypergraph_degree (by omega) (mem_sdiff.mp he).1] at h
  apply h.trans
  apply Nat.add_le_add_left
  apply (sum_cliqueHypergraph_codegree_le hk hF hdeg
    (mem_sdiff.mp he).1 (mem_sdiff.mp he).2).trans
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (pair_card_le_of_degree_le hF hdeg)) _

end ExistenceOfSteinerSystems
