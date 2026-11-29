/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import ExistenceOfSteinerSystems.Absorption.Existence
import ExistenceOfSteinerSystems.CliqueDecomposition.Divisibility
import ExistenceOfSteinerSystems.SparseAbsorber.Existence
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Wilson's theorem on clique decompositions

For each `q ≥ 2`, the complete graph on `Fin n` decomposes into cliques of size `q` for every
large enough `n` with `q - 1 ∣ n - 1` and `q.choose 2 ∣ n.choose 2`, and only for such `n`. The
sufficiency is the existence theorem for Steiner systems of strength two. The necessity is a
counting argument on the blocks.

## Main definitions

* `SimpleGraph.cliqueDecompositionThreshold`: the least `n₀` from which the equivalence holds.

## Main statements

* `SimpleGraph.eventually_exists_isCliqueDecomposition_iff_dvd`: eventually in `n`, the complete
  graph on `Fin n` decomposes into cliques of size `q` exactly when the two divisibility conditions
  hold.
* `SimpleGraph.exists_isCliqueDecomposition_iff_dvd`: the same for every
  `n ≥ 2 ^ 2 ^ (2 ^ 10 * q ^ 3)`.
* `SimpleGraph.exists_isCliqueDecomposition_iff_dvd_of_ge`: the equivalence at every order at least
  `cliqueDecompositionThreshold q`.
-/

public section

namespace SimpleGraph

open Filter ExistenceOfSteinerSystems

/-- **Wilson's theorem for clique decompositions.** For each `q ≥ 2`, eventually in `n`, the
complete graph on `Fin n` has a decomposition into cliques of size `q` exactly when the two
divisibility conditions hold. -/
theorem eventually_exists_isCliqueDecomposition_iff_dvd (q : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  have hsufficiency : ∀ᶠ n : ℕ in Filter.atTop,
      q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 →
        ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞 := by
    rcases Nat.lt_or_ge q 3 with hlt | hge
    · have hq2 : q = 2 := by omega
      subst q
      filter_upwards [] with n
      intro _
      exact ⟨_, isCliqueDecomposition_two _⟩
    · have hexistence := eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible
        q hge (has_sparse_absorbers q hge) (has_robust_clique_packings q hge)
      filter_upwards [hexistence] with n hn
      intro hdiv
      obtain ⟨H, hV, hH⟩ := hn hdiv.1 hdiv.2
      exact ⟨{s | (s : Set (Fin n)) ∈ H.edgeSet}, hH.isCliqueDecomposition hV⟩
  have hnecessity : ∀ᶠ n : ℕ in Filter.atTop,
      (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) →
        q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
    filter_upwards [] with n
    intro hex
    obtain ⟨𝒞, h𝒞⟩ := hex
    exact isCliqueDecomposition_top_dvd hq h𝒞
  filter_upwards [hsufficiency, hnecessity] with n hs hn
  exact ⟨hn, hs⟩

/-- The sufficiency in Wilson's theorem from the explicit threshold `2 ^ 2 ^ (2 ^ 10 * q ^ 3)`. -/
private lemma exists_isCliqueDecomposition_of_dvd {q n : ℕ} (hq : 3 ≤ q)
    (hn : 2 ^ 2 ^ (2 ^ 10 * q ^ 3) ≤ n) (hn₁ : q - 1 ∣ n - 1) (hn₂ : q.choose 2 ∣ n.choose 2) :
    ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞 := by
  sorry

/-- **Wilson's theorem for clique decompositions.** For each `q ≥ 2` and every
`n ≥ 2 ^ 2 ^ (2 ^ 10 * q ^ 3)`, the complete graph on `Fin n` has a decomposition into cliques of
size `q` if and only if `q - 1 ∣ n - 1` and `q.choose 2 ∣ n.choose 2`. -/
theorem exists_isCliqueDecomposition_iff_dvd (q : ℕ) (hq : 2 ≤ q) {n : ℕ}
    (hn : 2 ^ 2 ^ (2 ^ 10 * q ^ 3) ≤ n) :
    (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
      q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  refine ⟨fun ⟨𝒞, h𝒞⟩ ↦ isCliqueDecomposition_top_dvd hq h𝒞, ?_⟩
  rintro ⟨hn₁, hn₂⟩
  obtain rfl | hq₃ := hq.eq_or_lt
  · exact ⟨_, isCliqueDecomposition_two _⟩
  · exact exists_isCliqueDecomposition_of_dvd hq₃ hn hn₁ hn₂

/-- The threshold `c` works for the clique decomposition theorem: for every order at least `c`,
the complete graph has a decomposition into cliques of size `q` exactly when the two divisibility
conditions hold. -/
def IsCliqueDecompositionThreshold (q : ℕ) (c : ℕ) : Prop :=
  ∀ n ≥ c, (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
    q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2

noncomputable instance instDecidableIsCliqueDecompositionThreshold (q : ℕ) :
    DecidablePred (IsCliqueDecompositionThreshold q) :=
  fun _ => Classical.propDecidable _

/-- Some threshold works for the clique decomposition theorem. -/
private theorem exists_isCliqueDecompositionThreshold (q : ℕ) (hq : 2 ≤ q) :
    ∃ c : ℕ, IsCliqueDecompositionThreshold q c := by
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.mp
    (eventually_exists_isCliqueDecomposition_iff_dvd q hq)
  exact ⟨c, fun n hn => hc n hn⟩

/-- The least `n₀` such that the equivalence of `exists_isCliqueDecomposition_iff_dvd` holds for
every `n ≥ n₀`. -/
noncomputable def cliqueDecompositionThreshold (q : ℕ) (hq : 2 ≤ q) : ℕ :=
  Nat.find (exists_isCliqueDecompositionThreshold q hq)

/-- The decomposition exists at every order at least `cliqueDecompositionThreshold q`. -/
theorem exists_isCliqueDecomposition_iff_dvd_of_ge (q : ℕ) (hq : 2 ≤ q) (n : ℕ)
    (hn : n ≥ cliqueDecompositionThreshold q hq) :
    (∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition q 𝒞) ↔
      q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 :=
  (Nat.find_spec (exists_isCliqueDecompositionThreshold q hq)) n hn

end SimpleGraph
