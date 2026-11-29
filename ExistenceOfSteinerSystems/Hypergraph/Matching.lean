/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Aesop.Frontend.Tactic
import Aesop.Main
import ExistenceOfSteinerSystems.Hypergraph.PseudorandomMatching.Existence
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Matchings with locally bounded leftovers

An application of Theorem 1.2 of Ehard, Glock and Joos,
`Pseudorandom.exists_pseudorandom_matching`. Give a hyperedge weight equal to its
intersection with a prescribed vertex set. A single matching then leaves few uncovered
vertices in each prescribed set.

For clique packings the auxiliary vertices are graph edges, and the prescribed sets can
be the stars of the original graph. Thus the conclusion controls the maximum degree of
the leftover, rather than only its total size.

This is an approximate matching ingredient for an absorption proof. It does not assert
the reserve-covering conclusion of Delcourt–Postle's nibble with reserves.

## Main statements

* `Pseudorandom.exists_matching_with_local_leave_bound`: one matching whose leftover is small in
  every prescribed set.
-/

public section

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

/-- Count incidences with `S` either over hyperedges or over vertices. -/
lemma weight_inter_card (H : Finset (Finset V)) (S : Finset V) :
    weight (fun e => ((e ∩ S).card : ℝ)) H = ∑ v ∈ S, (degree H v : ℝ) := by
  have h := sum_degree_eq H S
  have heq : ∀ e : Finset V, S.filter (· ∈ e) = e ∩ S := by
    intro e
    ext v
    simp [and_comm]
  simp only [heq] at h
  simpa only [weight, Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ)) h.symm

/-- For a matching, incidence weight counts precisely the covered vertices of `S`. -/
private lemma weight_inter_card_matching {M : Finset (Finset V)} (hM : IsMatching M)
    (S : Finset V) :
    weight (fun e => ((e ∩ S).card : ℝ)) M = ((S ∩ M.biUnion id).card : ℝ) := by
  have hdisj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (e ∩ S) (f ∩ S) := by
    intro e he f hf hne
    exact (hM e he f hf hne).mono inter_subset_left inter_subset_left
  have hsets : M.biUnion (fun e => e ∩ S) = S ∩ M.biUnion id := by
    ext v
    simp only [mem_biUnion, mem_inter, id_eq]
    aesop
  have hcard := Finset.card_biUnion hdisj
  rw [hsets] at hcard
  simpa only [weight, Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ)) hcard.symm

/-- Ehard–Glock–Joos gives one matching whose leftover is small in every prescribed set.
The mass hypothesis ensures that each intersection weight qualifies for their theorem.
In applications, it follows from a lower bound on the size of each prescribed set. -/
theorem exists_matching_with_local_leave_bound
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : ℕ) (hr : 2 ≤ r) :
    ∃ Δ₀ : ℝ, ∀ Δ : ℝ, Δ₀ ≤ Δ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      IsUniform H r →
      (∀ v, (degree H v : ℝ) ≤ Δ) →
      (∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ Δ ^ (1 - δ)) →
      (H.card : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      ∀ (ι : Type) [Fintype ι] (S : ι → Finset V) (η : ℝ),
      (∀ i, ∀ v ∈ S i, (1 - η) * Δ ≤ (degree H v : ℝ)) →
      (Fintype.card ι : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      (∀ i, (r : ℝ) * Δ ^ (1 + δ) ≤
        weight (fun e => ((e ∩ S i).card : ℝ)) H) →
      ∃ M ⊆ H, IsMatching M ∧
        ∀ i, (((S i \ M.biUnion id).card : ℕ) : ℝ) ≤
          (η + Δ ^ (-(δ / (50 * r ^ 2)))) * (S i).card := by
  obtain ⟨Δ₀, hΔ₀⟩ := exists_pseudorandom_matching δ hδ0 hδ1 r hr
  refine ⟨max Δ₀ 1, ?_⟩
  intro Δ hΔ V _ _ H huni hdeg hcod hcard ι _ S η hmin hι hmass
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one ((le_max_right Δ₀ 1).trans hΔ)
  obtain ⟨M, hMH, hM, hw⟩ :=
    hΔ₀ Δ ((le_max_left Δ₀ 1).trans hΔ) V H huni hdeg hcod hcard
      ι (fun i e => ((e ∩ S i).card : ℝ)) (by intros; positivity) hι
  refine ⟨M, hMH, hM, ?_⟩
  intro i
  have hqual : ∀ e ∈ H, ((e ∩ S i).card : ℝ) * Δ ^ (1 + δ) ≤
      weight (fun e => ((e ∩ S i).card : ℝ)) H := by
    intro e he
    apply le_trans _ (hmass i)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ0.le _)
    exact_mod_cast (Finset.card_le_card inter_subset_left).trans_eq (huni e he)
  have hweight := hw i hqual
  have hlower : (1 - η) * Δ * (S i).card ≤
      weight (fun e => ((e ∩ S i).card : ℝ)) H := by
    rw [weight_inter_card]
    calc
      _ = ∑ _v ∈ S i, (1 - η) * Δ := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun v hv => hmin i v hv)
  have hupper : weight (fun e => ((e ∩ S i).card : ℝ)) H ≤ Δ * (S i).card := by
    rw [weight_inter_card]
    calc
      _ ≤ ∑ _v ∈ S i, Δ := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = _ := by simp [mul_comm]
  have hlower' : (1 - η) * (S i).card ≤
      weight (fun e => ((e ∩ S i).card : ℝ)) H / Δ := by
    apply (le_div_iff₀ hΔ0).2
    nlinarith [hlower]
  have hupper' : weight (fun e => ((e ∩ S i).card : ℝ)) H / Δ ≤ (S i).card := by
    apply (div_le_iff₀ hΔ0).2
    nlinarith [hupper]
  have herr := mul_le_mul_of_nonneg_left hupper'
    (Real.rpow_nonneg hΔ0.le (-(δ / (50 * r ^ 2))))
  have hcovered := (abs_le.mp hweight).1
  rw [weight_inter_card_matching hM] at hcovered
  have hpartition : ((S i \ M.biUnion id).card : ℝ) +
      ((S i ∩ M.biUnion id).card : ℝ) = (S i).card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (S i) (M.biUnion id)
  nlinarith

end Pseudorandom
