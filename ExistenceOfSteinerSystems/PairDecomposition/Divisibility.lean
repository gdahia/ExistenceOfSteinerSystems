/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Divisibility of pair decompositions

Removing a clique packing preserves the divisibility conditions needed by an absorber.
The edge-count condition is divisibility by `k.choose 2`; the vertex-degree condition is
divisibility by `k - 1`.

## Main definitions

* `IsPairDivisible`: the two necessary divisibility conditions for a decomposition into
  `k`-cliques.

## Main statements

* `IsPairDecomposition.isPairDivisible`: a decomposition satisfies both conditions.
* `complete_isPairDivisible_of_dvd`: the admissibility conditions make the complete graph
  divisible.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- The two necessary divisibility conditions for a decomposition into `k`-cliques. -/
@[expose] def IsPairDivisible (k : ℕ) (E : Finset (Finset α)) : Prop :=
  k.choose 2 ∣ E.card ∧ ∀ v, k - 1 ∣ Pseudorandom.degree E v

/-- In the complete graph on `b`, each vertex of `b` has degree `b.card - 1`. -/
lemma degree_pairs (b : Finset α) (v : α) :
    Pseudorandom.degree (b.powersetCard 2) v = if v ∈ b then b.card - 1 else 0 := by
  unfold Pseudorandom.degree
  split_ifs with hv
  · simpa only [singleton_subset_iff, card_singleton, Nat.reduceSub, Nat.choose_one_right]
      using card_filter_powersetCard_subset {v} b 2 (singleton_subset_iff.mpr hv) (by simp)
  · apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro e he hve
    exact hv ((mem_powersetCard.mp he).1 hve)

private lemma IsPairDecomposition.disjoint_pairs {k : ℕ} {E B : Finset (Finset α)}
    (h : IsPairDecomposition k E B) (hk : 2 ≤ k) :
    ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ B → b ≠ c → Disjoint (b.powersetCard 2) (c.powersetCard 2) := by
  intro b hb c hc hbc
  apply h.2.1 _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hc)
  intro heq
  apply hbc
  exact Finset.eq_of_powersetCard_eq ((h.1 b hb).trans (h.1 c hc).symm)
    (by decide : 2 ≠ 0) (by rw [h.1 b hb]; exact hk) heq

/-- An actual decomposition satisfies both arithmetic conditions. -/
theorem IsPairDecomposition.isPairDivisible {k : ℕ} {E B : Finset (Finset α)}
    (h : IsPairDecomposition k E B) (hk : 2 ≤ k) : IsPairDivisible k E := by
  constructor
  · rw [← h.2.2, card_biUnion (h.disjoint_pairs hk)]
    apply Finset.dvd_sum
    intro b hb
    rw [card_powersetCard, h.1 b hb]
  · intro v
    unfold Pseudorandom.degree
    rw [← h.2.2, filter_biUnion]
    rw [card_biUnion (fun b hb c hc hbc =>
      (h.disjoint_pairs hk hb hc hbc).mono (filter_subset _ _) (filter_subset _ _))]
    apply Finset.dvd_sum
    intro b hb
    change k - 1 ∣ Pseudorandom.degree (b.powersetCard 2) v
    rw [degree_pairs, h.1 b hb]
    split_ifs <;> simp

/-- The degree in a difference is the difference of degrees when the removed edges are present. -/
lemma degree_sdiff {E F : Finset (Finset α)} (hFE : F ⊆ E) (v : α) :
    Pseudorandom.degree (E \ F) v = Pseudorandom.degree E v - Pseudorandom.degree F v := by
  unfold Pseudorandom.degree
  have hf : (E \ F).filter (fun e => v ∈ e) =
      E.filter (fun e => v ∈ e) \ F.filter (fun e => v ∈ e) := by
    ext e
    simp
    tauto
  rw [hf, card_sdiff_of_subset (filter_subset_filter _ hFE)]

lemma IsPairDivisible.sdiff {k : ℕ} {E F : Finset (Finset α)}
    (hE : IsPairDivisible k E) (hF : IsPairDivisible k F) (hFE : F ⊆ E) :
    IsPairDivisible k (E \ F) := by
  constructor
  · rw [card_sdiff_of_subset hFE]
    exact Nat.dvd_sub hE.1 hF.1
  · intro v
    rw [degree_sdiff hFE]
    exact Nat.dvd_sub (hE.2 v) (hF.2 v)

/-- Twice a binomial coefficient counts ordered pairs. -/
lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' n.even_mul_pred_self.two_dvd]

/-- The repository's congruence assumption implies the global edge-count condition. -/
lemma choose_two_dvd_of_congruence {k n : ℕ} (h : k * (k - 1) ∣ n - 1) :
    k.choose 2 ∣ n.choose 2 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨n * m, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
    _ = n * (k * (k - 1) * m) := by rw [hm]
    _ = 2 * (k.choose 2 * (n * m)) := by rw [← two_mul_choose_two k]; ring

/-- The standard admissibility conditions give divisibility of the complete graph. -/
theorem complete_isPairDivisible_of_dvd {k n : ℕ}
    (hdegree : k - 1 ∣ n - 1) (hcard : k.choose 2 ∣ n.choose 2) :
    IsPairDivisible k ((univ : Finset (Fin n)).powersetCard 2) := by
  constructor
  · simpa using hcard
  · intro v
    simpa [degree_pairs] using hdegree

/-- The congruence assumption implies the complete graph's divisibility conditions. -/
theorem complete_isPairDivisible {k n : ℕ} (h : k * (k - 1) ∣ n - 1) :
    IsPairDivisible k ((univ : Finset (Fin n)).powersetCard 2) :=
  complete_isPairDivisible_of_dvd ((dvd_mul_left (k - 1) k).trans h)
    (choose_two_dvd_of_congruence h)

end ExistenceOfSteinerSystems
