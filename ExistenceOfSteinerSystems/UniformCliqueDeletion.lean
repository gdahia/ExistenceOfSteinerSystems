/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformCliqueHypergraph
public import ExistenceOfSteinerSystems.CliqueDeletion

/-!
# Clique counts after deleting a sparse uniform hypergraph

Surviving cliques are the auxiliary edges avoiding the deleted hyperedges.
Their degrees and codegrees inherit upper bounds from the complete system.
-/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset Pseudorandom

variable {α : Type*} [DecidableEq α]

/-- The auxiliary hypergraph of cliques avoiding all hyperedges in `F`. -/
def survivingCliques (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) :
    Finset (Finset (Finset α)) :=
  (cliqueHypergraph V r k).filter (fun Q => Disjoint Q F)

lemma survivingCliques_subset (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) :
    survivingCliques V r k F ⊆ cliqueHypergraph V r k := filter_subset _ _

lemma survivingCliques_uniform (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) :
    IsUniform (survivingCliques V r k F) (k.choose r) :=
  fun Q hQ => cliqueHypergraph_uniform V r k Q (mem_filter.mp hQ).1

lemma survivingCliques_degree_le {V : Finset α} {r k : ℕ} (hr : 0 < r) (hk : r ≤ k)
    (F : Finset (Finset α)) (e : Finset α) :
    degree (survivingCliques V r k F) e ≤ (V.card - r).choose (k - r) := by
  apply (degree_mono (survivingCliques_subset V r k F) e).trans
  by_cases he : e ∈ V.powersetCard r
  · exact (cliqueHypergraph_degree hr hk he).le
  · rw [cliqueHypergraph_degree_eq_zero he]
    exact Nat.zero_le _

lemma survivingCliques_codegree_le {V : Finset α} {r k : ℕ} (hr : 0 < r) (hk : r < k)
    (F : Finset (Finset α)) (e f : Finset α) (hef : e ≠ f) :
    codegree (survivingCliques V r k F) e f ≤ (V.card - (r + 1)).choose (k - (r + 1)) :=
  (codegree_mono (survivingCliques_subset V r k F) e f).trans
    (cliqueHypergraph_codegree_le V hr hk e f hef)

lemma survivingCliques_card_le (V : Finset α) {r k : ℕ} (hr : 0 < r) (hk : r ≤ k)
    (F : Finset (Finset α)) :
    (survivingCliques V r k F).card ≤ V.card.choose k :=
  (card_le_card (survivingCliques_subset V r k F)).trans_eq (cliqueHypergraph_card V hr hk)

lemma survivingCliques_vertex {V : Finset α} {r k : ℕ} {F Q : Finset (Finset α)}
    (hQ : Q ∈ survivingCliques V r k F) {e : Finset α} (heQ : e ∈ Q) :
    e ∈ V.powersetCard r \ F :=
  mem_sdiff.mpr ⟨cliqueHypergraph_vertex (mem_filter.mp hQ).1 heQ,
    fun heF => disjoint_left.mp (mem_filter.mp hQ).2 heQ heF⟩

end SteinerSystems.Uniform
