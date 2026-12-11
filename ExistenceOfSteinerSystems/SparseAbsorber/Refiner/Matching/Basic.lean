/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Data.Finset.Powerset
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The finite matching step for refiners

A chain of reserve bins can absorb optional input vertices. At each step a
residual of at most `q` vertices is combined with a fresh bin of `q` vertices;
all but fewer than `q` vertices are partitioned into `q`-sets. The remainder
lies entirely in the fresh bin. Bounded windows give bounded template degree.

## Main statements

* `matching_step_with_remainder`: one step of the chain matching construction.
* `degree_window_template_le`: bounded windows give a bounded-degree matching template.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- One step of the chain matching construction. -/
theorem matching_step_with_remainder {q : ℕ} (_hq : 0 < q) {A B : Finset α}
    (hA : A.card ≤ q) (hB : B.card = q) (hAB : Disjoint A B) :
    ∃ M : Finset (Finset α), ∃ T ⊆ B,
      Pseudorandom.IsUniform M q ∧ Pseudorandom.IsMatching M ∧
      M.biUnion id = (A ∪ B) \ T ∧ T.card = A.card % q := by
  by_cases hAe : A.card = q
  · refine ⟨{A, B}, ∅, empty_subset _, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact hAe
      · exact (mem_singleton.mp he) ▸ hB
    · intro e he f hf hef
      simp only [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact False.elim (hef rfl)
      · exact hAB
      · exact hAB.symm
      · exact False.elim (hef rfl)
    · simp
    · simp [hAe]
  · have hAlt : A.card < q := lt_of_le_of_ne hA hAe
    obtain ⟨T, hTB, hTc⟩ := exists_subset_card_eq (hA.trans_eq hB.symm)
    refine ⟨{A ∪ (B \ T)}, T, hTB, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain rfl := mem_singleton.mp he
      rw [card_union_of_disjoint (hAB.mono_right sdiff_subset), card_sdiff_of_subset hTB, hTc, hB]
      omega
    · intro e he f hf hef
      exact False.elim (hef ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm))
    · simp only [singleton_biUnion, id_eq]
      ext x
      simp only [mem_union, mem_sdiff]
      have hnot : x ∈ A → x ∉ T := fun ha ht => disjoint_left.mp hAB ha (hTB ht)
      tauto
    · rw [hTc, Nat.mod_eq_of_lt hAlt]

/-- Vertex-disjoint matchings can be combined. -/
lemma matching_union_of_disjoint_vertices {M N : Finset (Finset α)}
    (hM : Pseudorandom.IsMatching M) (hN : Pseudorandom.IsMatching N)
    (hdisj : Disjoint (M.biUnion id) (N.biUnion id)) : Pseudorandom.IsMatching (M ∪ N) := by
  intro e he f hf hef
  rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
  · exact hM e he f hf hef
  · exact hdisj.mono (subset_biUnion_of_mem id he) (subset_biUnion_of_mem id hf)
  · exact hdisj.symm.mono (subset_biUnion_of_mem id he) (subset_biUnion_of_mem id hf)
  · exact hN e he f hf hef

/-- The number of covered vertices in a uniform matching is divisible by its
edge size. -/
private lemma matching_card_biUnion {q : ℕ} {M : Finset (Finset α)}
    (hM : Pseudorandom.IsMatching M) (hq : Pseudorandom.IsUniform M q) :
    (M.biUnion id).card = q * M.card := by
  change (M.biUnion (fun e => e)).card = q * M.card
  rw [card_biUnion (fun e he f hf hef => hM e he f hf hef)]
  rw [sum_congr rfl (fun e he => hq e he)]
  simp [Nat.mul_comm]

/-- A matching leaving fewer than `q` vertices is perfect whenever the total
number of available vertices is divisible by `q`. -/
lemma matching_remainder_empty_of_divisible {q : ℕ} {V T : Finset α}
    {M : Finset (Finset α)} (hM : Pseudorandom.IsMatching M)
    (hu : Pseudorandom.IsUniform M q) (hT : T ⊆ V)
    (hcover : M.biUnion id = V \ T) (hsmall : T.card < q) (hdiv : q ∣ V.card) :
    T = ∅ := by
  have hcard := matching_card_biUnion hM hu
  rw [hcover, card_sdiff_of_subset hT] at hcard
  have hd : q ∣ T.card := by
    have hsum : V.card = q * M.card + T.card := by
      have := card_le_card hT
      omega
    rw [hsum] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_right q M.card)).mp hdiv
  exact card_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd hsmall)

omit [DecidableEq ι] in
/-- A family of bounded windows gives a bounded-degree matching template.
Only windows containing the given vertex contribute to its degree. -/
theorem degree_window_template_le {I : Finset ι} {W : ι → Finset α} (q : ℕ) {b d : ℕ}
    (hW : ∀ i ∈ I, (W i).card ≤ b)
    (hd : ∀ v, (I.filter (v ∈ W ·)).card ≤ d) :
    ∀ v, Pseudorandom.degree (I.biUnion (fun i => (W i).powersetCard q)) v ≤ d * 2 ^ b := by
  intro v
  calc
    Pseudorandom.degree (I.biUnion (fun i => (W i).powersetCard q)) v ≤
        ∑ i ∈ I, Pseudorandom.degree ((W i).powersetCard q) v := degree_biUnion_le _ _ _
    _ ≤ ∑ i ∈ I, if v ∈ W i then 2 ^ b else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases hv : v ∈ W i
      · simp only [hv, ↓reduceIte]
        calc
          Pseudorandom.degree ((W i).powersetCard q) v ≤ ((W i).powersetCard q).card :=
            card_filter_le _ _
          _ ≤ (W i).powerset.card := card_le_card (fun _ he => mem_powerset.mpr
            (mem_powersetCard.mp he).1)
          _ ≤ 2 ^ b := by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (hW i hi)
      · simp only [hv, ↓reduceIte, Nat.le_zero]
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he, hve⟩ := mem_filter.mp he
        exact hv ((mem_powersetCard.mp he).1 hve)
    _ = (I.filter (v ∈ W ·)).card * 2 ^ b := by rw [← sum_filter]; simp
    _ ≤ d * 2 ^ b := Nat.mul_le_mul_right _ (hd v)

end ExistenceOfSteinerSystems
