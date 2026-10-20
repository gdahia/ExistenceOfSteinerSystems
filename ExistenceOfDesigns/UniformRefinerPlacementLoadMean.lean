/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementGeometry
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar

/-! # Expected total piece load under a uniform pool permutation -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

omit [DecidableEq κ] in
lemma sum_filter_card_swap {β : Type*} [Fintype β] (E : Finset κ)
    (R : β → κ → Prop) [DecidableRel R] :
    (∑ b : β, ((E.filter (R b)).card : ℝ)) =
      ∑ q ∈ E, (((univ : Finset β).filter (fun b => R b q)).card : ℝ) := by
  simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_comm

omit [DecidableEq κ] in
lemma pool_permutation_load_mean_le (W s : Finset α) (E : Finset κ)
    (root : κ → Finset α) (K : ℕ) (hK : ∀ q ∈ E, (root q).card ≤ K)
    (hW : W.Nonempty) (hs : 2 * (s.subtype (· ∈ W)).card ≤ W.card) :
    (∑ π : Equiv.Perm ↥W,
      (((E.filter (fun q => s ⊆ (root q).map (Equiv.Perm.ofSubtype π).toEmbedding)).card : ℝ))) /
        Fintype.card (Equiv.Perm ↥W) ≤
      ((E.filter (fun q => s \ W ⊆ root q)).card : ℝ) *
        (2 * (K : ℝ) / W.card) ^ (s.subtype (· ∈ W)).card := by
  classical
  rw [sum_filter_card_swap, sum_div]
  calc
    _ ≤ ∑ q ∈ E, if s \ W ⊆ root q then
        (2 * (K : ℝ) / W.card) ^ (s.subtype (· ∈ W)).card else 0 := by
      apply sum_le_sum
      intro q hq
      have h := pool_permutation_hit_probability_le W s {q} root K
        (fun q' hq' => mem_singleton.mp hq' ▸ hK q hq) hW hs
      simp only [mem_singleton, exists_eq_left, filter_singleton] at h
      by_cases hcomp : s \ W ⊆ root q <;>
        simpa only [hcomp, ↓reduceIte, card_singleton, card_empty, Nat.cast_one,
          Nat.cast_zero, one_mul, zero_mul] using h
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]

end ExistenceOfDesigns.Uniform
