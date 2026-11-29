/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
public import Mathlib.Algebra.Module.LinearMap.Defs
import ExistenceOfSteinerSystems.IntegralDecomposition.Identities
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integral decompositions into cliques

For pairs, four-clique trades and the two divisibility conditions give a
short proof of the Graver--Jurkat/Wilson integral design theorem. The proof
works in the quotient by the image of the clique-incidence map, so vanishing
in the quotient produces integer coefficients without choosing a basis.

## Main definitions

* `integralCliqueIncidence`: the integer clique-incidence map, with zero coordinates off the pairs.
* `HasIntegralDecompositions`: the integral clique lattice contains every divisible graph.

## Main statements

* `exists_integral_clique_decomposition`: every divisible pair graph on at least `k + 2` vertices
  is an integer combination of `k`-cliques.
* `has_integral_decompositions`: integral decompositions exist for every `k ≥ 3`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The integer clique-incidence map, with zero coordinates off the pairs. -/
@[expose] def integralCliqueIncidence (k : ℕ) : (Finset α → ℤ) →ₗ[ℤ] (Finset α → ℤ) where
  toFun w e := ∑ b ∈ univ.powersetCard k, if e ∈ b.powersetCard 2 then w b else 0
  map_add' w z := by
    ext e
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    split_ifs <;> simp
  map_smul' c w := by
    ext e
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl
    intro b hb
    split_ifs <;> simp

lemma integralCliqueIncidence_single (k : ℕ) {b : Finset α} (hb : b.card = k) :
    integralCliqueIncidence k (Pi.single b 1) = ∑ e ∈ b.powersetCard 2, Pi.single e 1 := by
  ext e
  change (∑ c ∈ univ.powersetCard k,
    if e ∈ c.powersetCard 2 then Pi.single b 1 c else 0) = _
  rw [sum_eq_single b]
  · simp [Pi.single_apply]
  · intro c hc hcb
    simp [hcb]
  · intro h
    exact False.elim (h (mem_powersetCard.mpr ⟨subset_univ _, hb⟩))

/-- Every divisible pair graph on at least `k + 2` vertices is an integer
linear combination of the complete graphs on `k` vertices. -/
theorem exists_integral_clique_decomposition (k : ℕ) (hk : 3 ≤ k)
    (hn : k + 2 ≤ Fintype.card α) {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard 2) (hdiv : IsPairDivisible k L) :
    ∃ w : Finset α → ℤ, ∀ e ∈ univ.powersetCard 2,
      (∑ b ∈ univ.powersetCard k, if e ⊆ b then w b else 0) =
        if e ∈ L then 1 else 0 := by
  let P := (integralCliqueIncidence (α := α) k).range
  let q := P.mkQ
  let g := fun e : Finset α => q (Pi.single e 1)
  have hzero (b : Finset α) (hb : b.card = k) :
      (∑ e ∈ b.powersetCard 2, g e) = 0 := by
    change (∑ e ∈ b.powersetCard 2, q (Pi.single e 1)) = 0
    rw [← map_sum]
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    exact ⟨Pi.single b 1, integralCliqueIncidence_single k hb⟩
  have hz := divisible_sum_eq_zero k hk hn g hzero hL hdiv
  change (∑ e ∈ L, q (Pi.single e 1)) = 0 at hz
  rw [← map_sum] at hz
  have hmem := (Submodule.Quotient.mk_eq_zero P).mp hz
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, ?_⟩
  intro e he
  have hec := (mem_powersetCard.mp he).2
  have h := congrFun hw e
  change (∑ b ∈ univ.powersetCard k, if e ∈ b.powersetCard 2 then w b else 0) = _ at h
  simpa [mem_powersetCard, hec, Pi.single_apply] using h

/-- The integral clique-design lattice contains every divisible graph. -/
def HasIntegralDecompositions (k : ℕ) : Prop :=
  ∀ n : ℕ, k + 2 ≤ n →
    ∀ L : Finset (Finset (Fin n)), L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
      ∃ w : Finset (Fin n) → ℤ, ∀ e ∈ univ.powersetCard 2,
        (∑ b ∈ univ.powersetCard k, if e ⊆ b then w b else 0) =
          if e ∈ L then 1 else 0

/-- The integral-decomposition obligation used by the finite absorber construction. -/
theorem has_integral_decompositions (k : ℕ) (hk : 3 ≤ k) : HasIntegralDecompositions k := by
  intro n hn L hL hdiv
  exact exists_integral_clique_decomposition k hk (by simpa using hn) hL hdiv

end ExistenceOfSteinerSystems
