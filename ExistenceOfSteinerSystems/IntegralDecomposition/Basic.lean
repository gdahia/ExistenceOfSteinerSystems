/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
public import Mathlib.Algebra.Module.LinearMap.Defs
import ExistenceOfSteinerSystems.Hypergraph.CliqueOverlap
import ExistenceOfSteinerSystems.IntegerSpan.Characterization
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integral decompositions into cliques

A divisible pair graph is an integer combination of `k`-cliques. This is the integer-span lemma
applied to the integer edge vector of the graph. Its constructive proof bounds the total absolute
value of the coefficients by `2 ^ 8` times the number of edges.

## Main definitions

* `integralCliqueIncidence`: the integer clique-incidence map, with zero coordinates off the pairs.
* `HasIntegralDecompositions`: every divisible graph is an integer combination of cliques whose
  coefficients have absolute values summing to at most `2 ^ 8` times its number of edges.

## Main statements

* `exists_integral_clique_decomposition`: every divisible pair graph on at least `k + 2` vertices
  is an integer combination of `k`-cliques with bounded coefficients.
* `has_integral_decompositions`: integral decompositions exist for every `k ≥ 3`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset SimpleGraph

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

omit [Fintype α] in
/-- The integer edge vector of a graph given by its pairs. -/
private def pairVector (L : Finset (Finset α)) (z : Sym2 α) : ℤ :=
  if z.toFinset ∈ L then 1 else 0

omit [Fintype α] in
private lemma pairVector_mk (L : Finset (Finset α)) (x y : α) :
    pairVector L s(x, y) = if {x, y} ∈ L then 1 else 0 := by
  simp [pairVector, Sym2.toFinset_mk_eq]

private lemma pairVector_diag {L : Finset (Finset α)} (hL : L ⊆ univ.powersetCard 2) (x : α) :
    pairVector L s(x, x) = 0 := by
  rw [pairVector_mk, ite_eq_right_iff]
  intro hx
  simpa using (mem_powersetCard.mp (hL hx)).2

private lemma edgeDegree_pairVector {L : Finset (Finset α)} (hL : L ⊆ univ.powersetCard 2)
    (v : α) : edgeDegree (pairVector L) v = Pseudorandom.degree L v := by
  have hcard {e : Finset α} (he : e ∈ L) : e.card = 2 := (mem_powersetCard.mp (hL he)).2
  simp only [edgeDegree, pairVector_mk, sum_boole, Pseudorandom.degree, Nat.cast_inj]
  apply card_bij (fun x _ ↦ {v, x})
  · intro x hx
    simpa using hx
  · intro x hx y hy hxy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    have hxv : x ≠ v := by
      rintro rfl
      simpa using hcard hx
    have hmem : x ∈ ({v, y} : Finset α) := hxy ▸ mem_insert_of_mem (mem_singleton_self x)
    grind
  · intro e he
    obtain ⟨heL, hve⟩ := mem_filter.mp he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hcard heL)
    rcases mem_insert.mp hve with rfl | hvb
    · exact ⟨b, by simpa using heL, rfl⟩
    · obtain rfl := mem_singleton.mp hvb
      exact ⟨a, by simpa [pair_comm] using heL, pair_comm _ _⟩

private lemma totalEdgeWeight_pairVector {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard 2) : totalEdgeWeight (pairVector L) = L.card := by
  have h := sum_edgeDegree_eq_twice_totalEdgeWeight (pairVector L) (pairVector_diag hL)
  simp only [edgeDegree_pairVector hL] at h
  rw [← Nat.cast_sum, sum_pair_degrees hL] at h
  grind

private lemma totalAbsEdgeWeight_pairVector {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard 2) : totalAbsEdgeWeight (pairVector L) = L.card := by
  exact_mod_cast (natCast_totalAbsEdgeWeight_of_nonneg (fun e ↦ by grind [pairVector])).trans
    (totalEdgeWeight_pairVector hL)

private lemma isCliqueDivisibleVector_pairVector {k : ℕ} {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard 2) (hdiv : IsPairDivisible k L) :
    IsCliqueDivisibleVector k (pairVector L) := by
  refine ⟨pairVector_diag hL, ?_, ?_⟩
  · intro v
    rw [edgeDegree_pairVector hL]
    exact_mod_cast hdiv.2 v
  · rw [totalEdgeWeight_pairVector hL]
    exact_mod_cast hdiv.1

/-- Every divisible pair graph on at least `k + 2` vertices is an integer linear combination of
the complete graphs on `k` vertices, whose coefficients have absolute values summing to at most
`2 ^ 8` times the number of edges. -/
theorem exists_integral_clique_decomposition (k : ℕ) (hk : 3 ≤ k)
    (hn : k + 2 ≤ Fintype.card α) {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard 2) (hdiv : IsPairDivisible k L) :
    ∃ w : Finset α → ℤ, ∑ b ∈ univ.powersetCard k, (w b).natAbs ≤ 2 ^ 8 * L.card ∧
      ∀ e ∈ univ.powersetCard 2,
        (∑ b ∈ univ.powersetCard k, if e ⊆ b then w b else 0) = if e ∈ L then 1 else 0 := by
  obtain ⟨c, hc, hcL, hsum⟩ :=
    (isCliqueDivisibleVector_pairVector hL hdiv).hasBoundedCliqueCombination (by omega) hn
  rw [totalAbsEdgeWeight_pairVector hL] at hcL
  refine ⟨c, (sum_le_sum_of_subset (subset_univ _)).trans hcL, ?_⟩
  intro e he
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  have hzero (b : Finset α) (hb : b ∉ univ.powersetCard k) : c b = 0 := by
    by_contra h
    exact hb (mem_powersetCard.mpr ⟨subset_univ _, hc b h⟩)
  rw [sum_subset (subset_univ _) (fun b _ hb ↦ by simp [hzero b hb]), ← pairVector_mk, ← hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr with s
  simp [cliqueVector, hxy, insert_subset_iff]

/-- The integral clique-design lattice contains every divisible graph, with coefficients whose
absolute values sum to at most `2 ^ 8` times the number of edges. -/
def HasIntegralDecompositions (k : ℕ) : Prop :=
  ∀ n : ℕ, k + 2 ≤ n →
    ∀ L : Finset (Finset (Fin n)), L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
      ∃ w : Finset (Fin n) → ℤ, ∑ b ∈ univ.powersetCard k, (w b).natAbs ≤ 2 ^ 8 * L.card ∧
        ∀ e ∈ univ.powersetCard 2,
          (∑ b ∈ univ.powersetCard k, if e ⊆ b then w b else 0) = if e ∈ L then 1 else 0

/-- The integral-decomposition obligation used by the finite absorber construction. -/
theorem has_integral_decompositions (k : ℕ) (hk : 3 ≤ k) : HasIntegralDecompositions k := by
  intro n hn L hL hdiv
  exact exists_integral_clique_decomposition k hk (by simpa using hn) hL hdiv

end ExistenceOfSteinerSystems
