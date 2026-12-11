/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Basic
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Template
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Existence and placement locality of local star refiners

The underlying matching blocks remain inside adjacent-bin windows. This
permits cyclic placement that identifies distant reserve slots while staying
injective on every refinement piece.

## Main statements

* `exists_local_star_refiner`: local star refiners exist for every number of input leaves.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {β : Type} [DecidableEq β]

private lemma localStarFamily_input_vertex_bound {M : ℕ} {H : Finset (Finset β)}
    {X : Finset β} (hX : ∀ T ∈ H, (T ∩ X).card ≤ 1)
    {Q : Finset (LocalStarLabel β M)} (hQ : Q ∈ localStarFamily M H) :
    ((Q.biUnion (localStarSupport M)) ∩
      X.map ⟨some, Option.some_injective β⟩).card ≤ 1 := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
  have heq : (localStarPiece M T 0).biUnion (localStarSupport M) ∩
      X.map ⟨some, Option.some_injective β⟩ =
      (T ∩ X).map ⟨some, Option.some_injective β⟩ := by
    ext v
    cases v with
    | none => simp
    | some v =>
      simp only [mem_inter, leaf_mem_localStarPiece_vertices, mem_map,
        Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right]
  rw [heq, card_map]
  exact hX T hT

private lemma localStarFamily_window {M : ℕ} {H : Finset (Finset β)}
    {W : ℕ → Finset β} {m : ℕ} (hwindow : ∀ T ∈ H, ∃ i < m, T ⊆ W i)
    {Q : Finset (LocalStarLabel β M)} (hQ : Q ∈ localStarFamily M H) :
    ∃ i < m, Q.biUnion (localStarSupport M) ⊆
      insert none ((W i).map ⟨some, Option.some_injective β⟩) := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
  obtain ⟨i, hi, hTi⟩ := hwindow T hT
  refine ⟨i, hi, ?_⟩
  intro v hv
  cases v with
  | none => exact mem_insert_self _ _
  | some v =>
    apply mem_insert_of_mem
    apply mem_map.mpr
    exact ⟨v, hTi ((leaf_mem_localStarPiece_vertices (M := M) T 0 v).mp hv), rfl⟩

/-- Local star refiners exist for every number of input leaves. Their block
family retains explicit adjacent-bin locality and uniformly bounded degree. -/
theorem exists_local_star_refiner {k : ℕ} (m : ℕ) (hk : 2 ≤ k) :
    let q := k - 1
    let M := Nat.lcm (k.choose 2) q
    ∃ H J₀ : Finset (Finset (MatchingTemplateVertex m q)),
      IsUniform H q ∧
      (∀ T ∈ H, (T ∩ matchingInput m q).card ≤ 1) ∧
      (∀ v, degree H v ≤ 2 * 2 ^ (2 * q + 1)) ∧
      (∀ T ∈ H, ∃ i < m, T ⊆ matchingTemplateWindow m q i) ∧
      J₀ ⊆ H ∧ IsMatching J₀ ∧ J₀.biUnion id = matchingReserve m q ∧
      IsLabeledStarRefiner k (localStarSupport M)
        (localStarReserve M H J₀)
        ((matchingInput m q).map Function.Embedding.inl)
        (localStarRemainder M H J₀) (localStarFamily M H) := by
  intro q M
  have hq : 0 < q := by dsimp [q]; omega
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.lcm_pos (Nat.choose_pos hk) hq
  obtain ⟨H, hH, hinput, hdegree, hwindow, hmatch⟩ :=
    exists_bounded_perfect_matching_template_with_windows m hq
  obtain ⟨J₀, hJ₀H, hJ₀, hJ₀cover⟩ := hmatch ∅ (empty_subset _) (by simp)
  simp only [empty_union] at hJ₀cover
  refine ⟨H, J₀, hH, hinput, hdegree, hwindow, hJ₀H, hJ₀, hJ₀cover, ?_⟩
  apply localStarRefiner_of_template hk hM (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    (matchingInput_disjoint_reserve m q) hH ?_ hJ₀H hJ₀ hJ₀cover hmatch
  intro T _ v _
  cases v with
  | inl v => exact mem_union_left _ (mem_matchingInput_inl q v)
  | inr v => exact mem_union_right _ (mem_matchingReserve_inr v)

end ExistenceOfSteinerSystems
