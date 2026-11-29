/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.Hypergraph.Clique
import ExistenceOfSteinerSystems.Hypergraph.Matching
import ExistenceOfSteinerSystems.PairDecomposition.Divisibility

/-!
# Clique packings with locally sparse leftovers

Apply the weighted matching theorem to the auxiliary hypergraph of all cliques,
using each original vertex's star as a prescribed set. The conclusion controls
the degree at every vertex of the uncovered graph. The numerical size and
codegree hypotheses are explicit; no asymptotic estimates are assumed implicitly.

## Main statements

* `exists_cliquePacking_with_local_leave_bound`: a clique packing in a complete graph with an
  explicit bound on every leftover degree.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- A clique packing in a complete graph with an explicit bound on every leftover degree.
The hypotheses are the numerical conditions from Ehard–Glock–Joos after substituting
the exact clique counts. -/
theorem exists_cliquePacking_with_local_leave_bound
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) (hk : 3 ≤ k) :
    ∃ Δ₀ : ℝ, ∀ n : ℕ,
      let Δ : ℝ := (n - 2).choose (k - 2)
      let r : ℕ := k.choose 2
      Δ₀ ≤ Δ →
      ((n - 3).choose (k - 3) : ℝ) ≤ Δ ^ (1 - δ) →
      (n.choose k : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      (n : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      (r : ℝ) * Δ ^ (1 + δ) ≤ ((n - 1 : ℕ) : ℝ) * Δ →
      ∃ P B : Finset (Finset (Fin n)),
        P ⊆ univ.powersetCard 2 ∧ IsPairDecomposition k P B ∧
        ∀ v, (Pseudorandom.degree (univ.powersetCard 2 \ P) v : ℝ) ≤
          Δ ^ (-(δ / (50 * r ^ 2))) * ((n - 1 : ℕ) : ℝ) := by
  have hr : 2 ≤ k.choose 2 := by
    have h := Nat.choose_le_choose 2 hk
    norm_num at h
    omega
  refine ⟨Real.exp (2 ^ 24 * (k.choose 2 : ℕ) ^ 4 / δ ^ 2), ?_⟩
  intro n Δ r hΔ hcode hsize hn hmass
  let V : Finset (Fin n) := univ
  let H := cliqueHypergraph V k
  let S : Fin n → Finset (Finset (Fin n)) :=
    fun v => (V.powersetCard 2).filter (v ∈ ·)
  have hdeg : ∀ e ∈ V.powersetCard 2, (Pseudorandom.degree H e : ℝ) = Δ := by
    intro e he
    rw [cliqueHypergraph_degree (by omega) he]
    simp [V, Δ]
  have hstar : ∀ v, (S v).card = n - 1 := by
    intro v
    change Pseudorandom.degree (V.powersetCard 2) v = n - 1
    simp [degree_pairs, V]
  have hmax : ∀ e, (Pseudorandom.degree H e : ℝ) ≤ Δ := by
    intro e
    by_cases he : e ∈ V.powersetCard 2
    · exact (hdeg e he).le
    · rw [cliqueHypergraph_degree_eq_zero he]
      simp only [Nat.cast_zero]
      exact Nat.cast_nonneg _
  have hcod : ∀ e f, e ≠ f → (Pseudorandom.codegree H e f : ℝ) ≤ Δ ^ (1 - δ) := by
    intro e f hef
    apply le_trans _ hcode
    have h := cliqueHypergraph_codegree_le V hk e f hef
    simp only [V, card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hcard : (H.card : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) := by
    change ((cliqueHypergraph V k).card : ℝ) ≤ _
    rw [cliqueHypergraph_card V (by omega)]
    simpa [V] using hsize
  have hmin : ∀ v, ∀ e ∈ S v, (1 - (0 : ℝ)) * Δ ≤ (Pseudorandom.degree H e : ℝ) := by
    intro v e he
    rw [hdeg e (mem_filter.mp he).1]
    simp
  have hweights : ∀ v, (r : ℝ) * Δ ^ (1 + δ) ≤
      Pseudorandom.weight (fun Q => ((Q ∩ S v).card : ℝ)) H := by
    intro v
    rw [Pseudorandom.weight_inter_card]
    have hsum : (∑ e ∈ S v, (Pseudorandom.degree H e : ℝ)) =
        ((n - 1 : ℕ) : ℝ) * Δ := by
      calc
        _ = ∑ _e ∈ S v, Δ :=
          sum_congr rfl (fun e he => hdeg e (mem_filter.mp he).1)
        _ = _ := by simp [hstar]
    rw [hsum]
    exact hmass
  obtain ⟨M, hMH, hM, hleave⟩ :=
    Pseudorandom.exists_matching_with_local_leave_bound δ hδ0 hδ1 (k.choose 2) hr hΔ
      (Finset (Fin n)) H (cliqueHypergraph_uniform V k) hmax hcod hcard
      (Fin n) S 0 hmin (by simpa using hn) hweights
  obtain ⟨B, _, hB⟩ := cliqueHypergraph_matching_decomposition hMH hM
  refine ⟨M.biUnion id, B, ?_, hB, ?_⟩
  · intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    exact cliqueHypergraph_vertex (hMH hQ) heQ
  · intro v
    have hsets : (V.powersetCard 2 \ M.biUnion id).filter (v ∈ ·) =
        S v \ M.biUnion id := by
      ext e
      simp only [mem_filter, mem_sdiff, S]
      tauto
    change (((V.powersetCard 2 \ M.biUnion id).filter (v ∈ ·)).card : ℝ) ≤ _
    rw [hsets]
    simpa only [hstar, zero_add] using hleave v

end ExistenceOfSteinerSystems
