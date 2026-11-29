/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Divisibility of clique decompositions

A clique decomposition of a complete graph partitions its pairs into the pair sets of the
blocks. Each block contributes `q.choose 2` pairs and `q - 1` pairs at each of its vertices, so
the two divisibility conditions follow.

## Main definitions

* `cliqueDecompositionBlocks`: the blocks of a clique decomposition, as a finite family of sets.

## Main statements

* `isCliqueDecomposition_top_dvd`: a clique decomposition of the complete graph forces the two
  divisibility conditions.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The blocks of a clique decomposition, as a finite family of sets. -/
noncomputable def cliqueDecompositionBlocks {𝒞 : Set (Finset α)} : Finset (Finset α) := by
  classical
  exact (univ : Finset (Finset α)).filter (· ∈ 𝒞)

/-- A clique decomposition of a complete graph is a pair decomposition of all pairs. -/
private lemma isPairDecomposition_of_isCliqueDecomposition {G : SimpleGraph α} {q : ℕ}
    {𝒞 : Set (Finset α)} (h : G.IsCliqueDecomposition q 𝒞)
    (hcomplete : ∀ x y : α, x ≠ y → G.Adj x y) :
    IsPairDecomposition q (univ.powersetCard 2) (cliqueDecompositionBlocks (𝒞 := 𝒞)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [cliqueDecompositionBlocks, mem_filter] at hs
    exact (h.1 s hs.2).card_eq
  · intro e he f hf hef
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hf
    have hbc : b ≠ c := by
      intro hbc
      apply hef
      simp [hbc]
    have hle := h.card_inter_le_one (by
      simpa only [cliqueDecompositionBlocks, mem_filter] using (mem_filter.mp hb).2)
      (by simpa only [cliqueDecompositionBlocks, mem_filter] using (mem_filter.mp hc).2) hbc
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp' : p ⊆ b := (mem_powersetCard.mp hp).1
    have hq' : p ⊆ c := (mem_powersetCard.mp hq).1
    have hp2 : p.card = 2 := (mem_powersetCard.mp hp).2
    have hcard : 2 ≤ (b ∩ c).card := by
      have hle' := Finset.card_le_card (subset_inter hp' hq')
      omega
    omega
  · ext e
    constructor
    · intro he
      obtain ⟨b, hb, heb⟩ := mem_biUnion.mp he
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp heb).2⟩
    · intro he
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp he).2
      obtain ⟨s, hs, hxs, hys⟩ := (h.2 (hcomplete x y hxy)).exists
      exact mem_biUnion.mpr ⟨s, by
        simp only [cliqueDecompositionBlocks, mem_filter]
        exact ⟨mem_univ _, hs⟩,
        mem_powersetCard.mpr ⟨insert_subset hxs (Finset.singleton_subset_iff.mpr hys),
          by simp [hxy]⟩⟩

/-- A clique decomposition of the complete graph forces the two divisibility conditions. -/
theorem isCliqueDecomposition_top_dvd {q n : ℕ} (hq : 2 ≤ q) {𝒞 : Set (Finset (Fin n))}
    (h : (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) :
    q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  have hp := (isPairDecomposition_of_isCliqueDecomposition h (by simp)).isPairDivisible hq
  constructor
  · by_cases hn : n = 0
    · subst n
      simp
    · simpa [degree_pairs] using hp.2 ⟨0, Nat.pos_of_ne_zero hn⟩
  · simpa using hp.1

end ExistenceOfSteinerSystems
