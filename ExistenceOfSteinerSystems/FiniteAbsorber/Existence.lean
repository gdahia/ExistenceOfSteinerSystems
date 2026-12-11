/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.FiniteAbsorber.Size
import ExistenceOfSteinerSystems.Embedding.FiniteExtension
import ExistenceOfSteinerSystems.FiniteAbsorber.Basic
import ExistenceOfSteinerSystems.PairDecomposition.Map
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TypeStar

/-!
# Every divisible pair graph has a finite absorber

Add isolated vertices to meet the integral lattice theorem's size condition,
apply signed clique switching, and absorb the padding into the fresh summand.
The `k + 2` padding vertices, at most `2 ^ 8 * L.card` signed clique copies and at most
`7 * k ^ 4` fresh vertices per copy bound the size of the absorber.

## Main statements

* `exists_finite_pair_absorber`: every divisible pair graph `L` has an absorber on at most
  `k + 2 + 2 ^ 8 * L.card * (7 * k ^ 4)` additional vertices.
* `has_finite_absorbers`: finite absorbers exist for every block size at least three.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- Finite absorbers exist for every divisible pair graph, without a lower
bound on the size of its original vertex set. At most `k + 2 + 2 ^ 8 * L.card * (7 * k ^ 4)`
vertices are added. -/
theorem exists_finite_pair_absorber [Finite α] {k : ℕ} (hk : 3 ≤ k)
    {L : Finset (Finset α)} (hL : Pseudorandom.IsUniform L 2)
    (hdiv : IsPairDivisible k L) :
    ∃ N ≤ k + 2 + 2 ^ 8 * L.card * (7 * k ^ 4), ∃ A : Finset (Finset (α ⊕ Fin N)),
      IsRootedPairAbsorber k L A := by
  let := Fintype.ofFinite α
  classical
  let β := α ⊕ Fin (k + 2)
  let i : α ↪ β := Function.Embedding.inl
  let L' := L.map (mapEmbedding i).toEmbedding
  have hL' : L' ⊆ (univ : Finset β).powersetCard 2 := by
    intro e he
    obtain ⟨e, heL, rfl⟩ := mem_map.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa using hL e heL⟩
  obtain ⟨S, hS⟩ := exists_signedCliquePresentation hk (α := β)
    (by simp [β, Fintype.card_sum]) hL' (hdiv.map i)
  obtain ⟨N, hN, A, hfresh, ⟨BO, hBO⟩, ⟨BI, hBI⟩⟩ :=
    exists_finite_absorber_of_signedCliquePresentation hk
      (fun e he => (mem_powersetCard.mp (hL' he)).2) S
  let flat := flattenExtension α (k + 2) N
  let Aflat := A.map (mapEmbedding flat.toEmbedding).toEmbedding
  have hLflat : (L'.map (mapEmbedding Function.Embedding.inl).toEmbedding).map
      (mapEmbedding flat.toEmbedding).toEmbedding =
        L.map (mapEmbedding Function.Embedding.inl).toEmbedding := by
    ext e
    simp only [L', mem_map]
    constructor
    · rintro ⟨q, ⟨r, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, (flattenExtension_map_old (k + 2) N s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(s.map i).map Function.Embedding.inl,
        ⟨s.map i, ⟨s, hs, rfl⟩, rfl⟩, flattenExtension_map_old (k + 2) N s⟩
  refine ⟨k + 2 + N, ?_, Aflat, ?_, ⟨_, hBO.map flat.toEmbedding⟩, ?_⟩
  · grw [hN, hS]
    simp [L']
  · intro q hq
    obtain ⟨q, hqA, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh q hqA
    obtain ⟨w, hw⟩ := flattenExtension_fresh (α := α) (N := k + 2) (M := N) (x := Sum.inr v)
      (by simp)
    exact ⟨w, mem_map.mpr ⟨Sum.inr v, hv, hw⟩⟩
  · have h := hBI.map flat.toEmbedding
    rw [map_union, hLflat] at h
    exact ⟨_, h⟩

/-- The finite-absorber obligation is discharged for every block size at least three. -/
theorem has_finite_absorbers {k : ℕ} (hk : 3 ≤ k) : HasFiniteAbsorbers k := by
  intro n L hL hdiv
  obtain ⟨N, hN, A, hA⟩ := exists_finite_pair_absorber hk
    (fun e he => (mem_powersetCard.mp (hL he)).2) hdiv
  refine ⟨N, hN.trans ?_, A, hA.fresh, hA.off, hA.on⟩
  have hLn : L.card ≤ n ^ 2 := by
    grw [card_le_card hL, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_le_pow]
  grw [hLn]
  nlinarith [Nat.le_self_pow (by norm_num : 4 ≠ 0) k, Nat.one_le_pow 4 k (by omega),
    Nat.zero_le (k ^ 4 * n)]

end ExistenceOfSteinerSystems
