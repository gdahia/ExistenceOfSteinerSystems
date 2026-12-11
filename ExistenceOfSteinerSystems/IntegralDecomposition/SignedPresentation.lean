/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegralDecomposition.Nonnegative
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Positive and negative clique occurrences

Expand integer weights into distinct signed occurrences. For every pair,
negative occurrences can be matched bijectively to positive occurrences,
leaving exactly one positive occurrence when the pair belongs to the graph.

## Main definitions

* `SignedCliquePresentation`: a finite signed collection of cliques with a prescribed incidence
  vector.
* `matchedPositive`: the injection of all negative edge incidences into positive ones.

## Main statements

* `exists_signedCliquePresentation`: an integral decomposition expands into at most
  `2 ^ 8 * L.card` signed clique copies.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

universe u

variable {α : Type u} [DecidableEq α]

/-- A finite signed collection of cliques with the prescribed incidence vector. -/
structure SignedCliquePresentation (k : ℕ) (L : Finset (Finset α)) where
  /-- The type indexing positively signed blocks. -/
  Positive : Type u
  /-- The type indexing negatively signed blocks. -/
  Negative : Type u
  [positiveFintype : Fintype Positive]
  [negativeFintype : Fintype Negative]
  /-- The blocks with positive sign in the integral presentation. -/
  positive : Positive → Finset α
  /-- The blocks with negative sign in the integral presentation. -/
  negative : Negative → Finset α
  positive_card : ∀ i, (positive i).card = k
  negative_card : ∀ i, (negative i).card = k
  balance : (∑ i, integerIndicator ((positive i).powersetCard 2)) -
    (∑ i, integerIndicator ((negative i).powersetCard 2)) = integerIndicator L

attribute [instance] SignedCliquePresentation.positiveFintype
  SignedCliquePresentation.negativeFintype

section Construction

variable [Fintype α]

private lemma exists_integralCliqueIncidence {k : ℕ} (hk : 3 ≤ k)
    (hn : k + 2 ≤ Fintype.card α) {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard 2) (hdiv : IsPairDivisible k L) :
    ∃ w, ∑ b ∈ univ.powersetCard k, (w b).natAbs ≤ 2 ^ 8 * L.card ∧
      integralCliqueIncidence k w = integerIndicator L := by
  obtain ⟨w, hwL, hw⟩ := exists_integral_clique_decomposition hk hn hL hdiv
  refine ⟨w, hwL, ?_⟩
  ext e
  by_cases he : e.card = 2
  · have h := hw e (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
    simpa [integralCliqueIncidence, integerIndicator, mem_powersetCard, he] using h
  · have heL : e ∉ L := fun h => he (mem_powersetCard.mp (hL h)).2
    simp [integralCliqueIncidence, integerIndicator, mem_powersetCard, he, heL]

private lemma clique_occurrence_sum (k : ℕ) (m : Finset α → ℕ) :
    (∑ i : (Σ b : {b : Finset α // b ∈ univ.powersetCard k}, Fin (m b)),
      integerIndicator (i.1.val.powersetCard 2)) =
        integralCliqueIncidence k (fun b => (m b : ℤ)) := by
  ext e
  simp only [Finset.sum_apply, Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_subtype (univ.powersetCard k) (fun _ => Iff.rfl)
    (fun b => (m b : ℤ) * integerIndicator (b.powersetCard 2) e)]
  change (∑ b ∈ univ.powersetCard k, (m b : ℤ) * integerIndicator (b.powersetCard 2) e) = _
  simp only [integralCliqueIncidence, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro b hb
  simp only [integerIndicator]
  split_ifs <;> simp

/-- Expand the integral decomposition into at most `2 ^ 8 * L.card` signed clique copies. -/
theorem exists_signedCliquePresentation {k : ℕ} (hk : 3 ≤ k)
    (hn : k + 2 ≤ Fintype.card α) {L : Finset (Finset α)}
    (hL : L ⊆ univ.powersetCard 2) (hdiv : IsPairDivisible k L) :
    ∃ S : SignedCliquePresentation k L,
      Fintype.card S.Positive + Fintype.card S.Negative ≤ 2 ^ 8 * L.card := by
  obtain ⟨w, hwL, hw⟩ := exists_integralCliqueIncidence hk hn hL hdiv
  let P := Σ b : {b : Finset α // b ∈ univ.powersetCard k}, Fin (w b).toNat
  let N := Σ b : {b : Finset α // b ∈ univ.powersetCard k}, Fin (-w b).toNat
  refine ⟨{
    Positive := P
    Negative := N
    positive := fun i => i.1.val
    negative := fun i => i.1.val
    positive_card := fun i => (mem_powersetCard.mp i.1.property).2
    negative_card := fun i => (mem_powersetCard.mp i.1.property).2
    balance := ?_ }, ?_⟩
  · rw [clique_occurrence_sum k (fun b => (w b).toNat),
      clique_occurrence_sum k (fun b => (-w b).toNat), ← map_sub]
    convert hw using 1
    congr 1
    ext b
    exact Int.toNat_sub_toNat_neg (w b)
  · simp only [P, N, Fintype.card_sigma, Fintype.card_fin, ← sum_add_distrib,
      Int.toNat_add_toNat_neg_eq_natAbs]
    rwa [sum_coe_sort (univ.powersetCard k) (fun b ↦ (w b).natAbs)]

end Construction

namespace SignedCliquePresentation

variable {k : ℕ} {L : Finset (Finset α)} (S : SignedCliquePresentation k L)

/-- Positive occurrences containing a particular pair. -/
abbrev PositiveAt (e : Finset α) := {i : S.Positive // e ∈ (S.positive i).powersetCard 2}

/-- Negative occurrences containing a particular pair. -/
abbrev NegativeAt (e : Finset α) := {i : S.Negative // e ∈ (S.negative i).powersetCard 2}

private lemma sum_integerIndicator_eq_card {ι : Type*} [Fintype ι]
    (b : ι → Finset α) (e : Finset α) :
    (∑ i, integerIndicator ((b i).powersetCard 2) e) =
      (Fintype.card {i : ι // e ∈ (b i).powersetCard 2} : ℤ) := by
  classical
  rw [Fintype.card_subtype]
  simp [integerIndicator, sum_boole]

private lemma incidence_card_balance (e : Finset α) :
    Fintype.card (S.NegativeAt e) + Fintype.card {_u : Unit // e ∈ L} =
      Fintype.card (S.PositiveAt e) := by
  classical
  have h := congrFun S.balance e
  simp only [Pi.sub_apply, Finset.sum_apply] at h
  rw [sum_integerIndicator_eq_card, sum_integerIndicator_eq_card] at h
  by_cases he : e ∈ L <;> simp [integerIndicator, he, Fintype.card_subtype] at h ⊢ <;> omega

/-- Pair every negative occurrence with a positive occurrence. The extra
summand supplies exactly one unmatched positive occurrence on each graph edge. -/
noncomputable def edgeMatching (e : Finset α) :
    S.NegativeAt e ⊕ {_u : Unit // e ∈ L} ≃ S.PositiveAt e := by
  classical
  exact Fintype.equivOfCardEq (by rw [Fintype.card_sum, S.incidence_card_balance e])

/-- All negative edge incidences, with repetitions distinguished by their clique copy. -/
abbrev NegativeIncidence := Σ i : S.Negative, {e : Finset α // e ∈ (S.negative i).powersetCard 2}

/-- All positive edge incidences. -/
abbrev PositiveIncidence := Σ i : S.Positive, {e : Finset α // e ∈ (S.positive i).powersetCard 2}

/-- The edgewise matchings assemble into an injection of all negative incidences. -/
@[expose] noncomputable def matchedPositive : S.NegativeIncidence ↪ S.PositiveIncidence := by
  classical
  let f (j : S.NegativeIncidence) : S.PositiveIncidence :=
    let q := S.edgeMatching j.2.val (Sum.inl ⟨j.1, j.2.property⟩)
    ⟨q.val, j.2.val, q.property⟩
  refine ⟨f, ?_⟩
  intro x y hxy
  have he : x.2.val = y.2.val := congrArg (fun j : S.PositiveIncidence => j.2.val) hxy
  obtain ⟨i, e, hei⟩ := x
  obtain ⟨j, f', hfj⟩ := y
  dsimp only at he
  subst f'
  have hi : i = j := by
    have hval := congrArg Sigma.fst hxy
    have hq : S.edgeMatching e (Sum.inl ⟨i, hei⟩) =
        S.edgeMatching e (Sum.inl ⟨j, hfj⟩) := Subtype.ext hval
    exact congrArg Subtype.val (Sum.inl.inj ((S.edgeMatching e).injective hq))
  subst j
  rfl

variable {S} in
@[simp] lemma matchedPositive_edge (j : S.NegativeIncidence) :
    (S.matchedPositive j).2.val = j.2.val := rfl

lemma sum_negative_incidence_edges :
    (∑ j : S.NegativeIncidence, Pi.single j.2.val (1 : ℤ)) =
      ∑ i, integerIndicator ((S.negative i).powersetCard 2) := by
  classical
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i hi
  rw [← sum_subtype ((S.negative i).powersetCard 2) (fun _ => Iff.rfl)
    (fun e => Pi.single e (1 : ℤ)), ← integerIndicator_eq_sum_single]

end SignedCliquePresentation

end ExistenceOfSteinerSystems
