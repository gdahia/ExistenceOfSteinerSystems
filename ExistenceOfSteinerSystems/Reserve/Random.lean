/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Reserve.Completion
public import Mathlib.Analysis.Complex.Exponential
import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import ExistenceOfSteinerSystems.Reserve.RandomSubset
meta import Lean.Meta.Tactic.NormCast
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

/-!
# Choosing a clique reserve

A random color class of pairs simultaneously has small vertex degrees and
many completions of every pair to a clique. The finite theorem records the
explicit union-bound condition needed for this conclusion.

## Main statements

* `exists_cliqueReserve_of_probability_bound`: a reserve with many completions through every pair
  and controlled maximum degree.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

private lemma complete_pair_star_card (n : ℕ) (v : Fin n) :
    (((univ : Finset (Fin n)).powersetCard 2).filter (v ∈ ·)).card = n - 1 := by
  change degree (univ.powersetCard 2) v = n - 1
  simp [degree_pairs]

private lemma fullCliqueReserve_card_fin {n k : ℕ} (hk : 2 ≤ k) {e : Finset (Fin n)}
    (he : e ∈ (univ : Finset (Fin n)).powersetCard 2) :
    (cliqueReserveChoices univ k (univ.powersetCard 2) e).card =
      (n - 2).choose (k - 2) := by
  simpa only [card_univ, Fintype.card_fin] using cliqueReserveChoices_full_card hk he

private lemma fullCliqueReserve_degree_fin {n k : ℕ} (hk : 3 ≤ k) (e f : Finset (Fin n)) :
    (degree (cliqueReserveChoices univ k (univ.powersetCard 2) e) f : ℝ) ≤
      ((n - 3).choose (k - 3) : ℝ) := by
  exact_mod_cast (by
    simpa only [card_univ, Fintype.card_fin] using
      cliqueReserveChoices_max_degree (univ : Finset (Fin n)) hk
        (univ.powersetCard 2) e f)

/-- A reserve with many completions through every pair and controlled maximum degree.
`μ` is the expected number of completions and `τ` the expected reserve degree.
The hypothesis bounds the probability that any of their concentration estimates fails. -/
theorem exists_cliqueReserve_of_probability_bound
    (n k m : ℕ) (hk : 3 ≤ k) (hn : k ≤ n) (hm : 0 < m) :
    let D : ℝ := (n - 2).choose (k - 2)
    let C : ℝ := (n - 3).choose (k - 3)
    let r : ℕ := k.choose 2 - 1
    let s : ℝ := (n - 1 : ℕ)
    let μ : ℝ := D * (1 / (m : ℝ)) ^ r
    let τ : ℝ := s / m
    (n.choose 2 : ℝ) * (2 * Real.exp (-((μ / 2) ^ 2 /
      (2 * (C * (D * r) / m + C * (μ / 2)))))) +
      (n : ℝ) * (2 * Real.exp (-(τ ^ 2 / (2 * (s / m + τ))))) < 1 →
    ∃ R : Finset (Finset (Fin n)), R ⊆ univ.powersetCard 2 ∧
      (∀ v, (degree R v : ℝ) ≤ 2 * τ) ∧
      ∀ e ∈ univ.powersetCard 2, μ / 2 ≤ (cliqueReserveChoices univ k R e).card := by
  classical
  intro D C r s μ τ hprob
  let E := (univ : Finset (Fin n)).powersetCard 2
  let S : Fin n → Finset (Finset (Fin n)) := fun v => E.filter (v ∈ ·)
  let A : {e // e ∈ E} → Finset (Finset (Finset (Fin n))) :=
    fun e => cliqueReserveChoices univ k E e.val
  let B : Fin n → Finset (Finset (Finset (Fin n))) := fun v => singletonFamily (S v)
  have hDpos : 0 < D := by
    dsimp [D]
    exact_mod_cast (Nat.choose_pos (show k - 2 ≤ n - 2 by omega))
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast (Nat.choose_pos (show k - 3 ≤ n - 3 by omega))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hμpos : 0 < μ := mul_pos hDpos (pow_pos (div_pos zero_lt_one hmpos) r)
  have hτpos : 0 < τ := div_pos (by
    dsimp [s]
    exact_mod_cast (show 0 < n - 1 by omega)) hmpos
  have hcardA : ∀ e, (A e).card = (n - 2).choose (k - 2) :=
    fun e => fullCliqueReserve_card_fin (by omega) e.property
  have hcardB : ∀ v, (B v).card = n - 1 := by
    intro v
    exact (singletonFamily_card (S v)).trans (complete_pair_star_card n v)
  have hdegB : ∀ v f, (degree (B v) f : ℝ) ≤ 1 := by
    intro v f
    change (degree (singletonFamily (S v)) f : ℝ) ≤ 1
    rw [singletonFamily_degree]
    split_ifs <;> norm_num
  obtain ⟨R, hRE, hA, hB⟩ :=
    exists_subset_preserving_two_uniform_counts E m hm A B r 1
      ((n - 2).choose (k - 2)) (n - 1) C 1 (μ / 2) τ
      (fun _ _ hQ => cliqueReserveChoices_subset hQ)
      (fun v _ hQ => singletonFamily_subset (filter_subset _ _) hQ)
      (fun _ _ hQ => cliqueReserveChoices_size hQ)
      (fun v => singletonFamily_uniform (S v))
      hcardA hcardB hCpos zero_lt_one
      (fun e f => fullCliqueReserve_degree_fin hk e.val f) hdegB
      (div_pos hμpos (by norm_num)) hτpos (by
        simpa only [Fintype.card_coe, E, card_powersetCard, card_univ, Fintype.card_fin,
          Nat.cast_one, mul_one, one_mul] using hprob)
  refine ⟨R, hRE, ?_, ?_⟩
  · intro v
    have h := (abs_lt.mp (hB v)).2
    change (((singletonFamily (S v)).filter (· ⊆ R)).card : ℝ) -
      s * (1 / (m : ℝ)) ^ 1 < τ at h
    rw [singletonFamily_filter_card, pow_one] at h
    have heq : S v ∩ R = R.filter (v ∈ ·) := by
      ext e
      simp only [S, mem_inter, mem_filter]
      have he : e ∈ R → e ∈ E := fun he => hRE he
      tauto
    rw [heq] at h
    change (degree R v : ℝ) - s * (1 / (m : ℝ)) < τ at h
    have hτ : s * (1 / (m : ℝ)) = τ := by dsimp [τ]; ring
    rw [hτ] at h
    linarith
  · intro e he
    have h := (abs_lt.mp (hA ⟨e, he⟩)).1
    change -(μ / 2) < (((cliqueReserveChoices univ k E e).filter (· ⊆ R)).card : ℝ) -
      D * (1 / (m : ℝ)) ^ r at h
    rw [cliqueReserveChoices_filter] at h
    change -(μ / 2) < (cliqueReserveChoices univ k R e).card - μ at h
    linarith

end ExistenceOfSteinerSystems
