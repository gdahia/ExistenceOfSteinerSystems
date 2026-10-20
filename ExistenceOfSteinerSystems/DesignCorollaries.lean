/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.DesignExistence
public import ExistenceOfSteinerSystems.CliqueDecomposition
public import ExistenceOfSteinerSystems.PairDecomposition

/-! # Steiner systems and clique decompositions as design corollaries -/

@[expose] public section
open Filter

namespace Hypergraph

/-- A design of index one has unique coverage of every `r`-set. -/
theorem IsDesign.isSteinerSystemOf {α : Type*} {H : Hypergraph α} {r k : ℕ}
    (h : H.IsDesign r k 1) : H.IsSteinerSystemOf r k := by
  refine ⟨h.1, ?_⟩
  intro s hs hr
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (h.2 s hs hr)
  have hm : ∀ f, (f ∈ E(H) ∧ (s : Set α) ⊆ f) ↔ f = e := by
    intro f
    change f ∈ {f | f ∈ E(H) ∧ (s : Set α) ⊆ f} ↔ f = e
    rw [he, Set.mem_singleton_iff]
  exact ⟨e, (hm e).mpr rfl, fun f hf => (hm f).mp hf⟩

end Hypergraph

namespace SimpleGraph

/-- The `r = 2`, index-one case of design existence decomposes complete graphs
into `k`-cliques. The small block sizes are handled directly. -/
theorem eventually_exists_isCliqueDecomposition_of_designs (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 := by
  by_cases hk : k ≤ 2
  · rcases eq_or_lt_of_le hk with rfl | hk
    · apply Filter.Eventually.of_forall
      intro n _ _
      have h := SteinerSystems.pairs_decompose.isSteinerSystem (α := Fin n) (by decide)
      exact ⟨_, h.isCliqueDecomposition rfl⟩
    · filter_upwards [eventually_ge_atTop 2] with n hn
      intro hdegree _
      have hk0 : k - 1 = 0 := by omega
      rw [hk0, zero_dvd_iff] at hdegree
      omega
  · filter_upwards [Hypergraph.eventually_exists_isDesign_of_admissible 2 k 1
      (by decide) (by omega) (by decide)] with n hn
    intro hdegree hcard
    have hadm : SteinerSystems.Uniform.IsMultiplicityAdmissible 2 k 1 n := by
      intro i hi
      interval_cases i
      · simpa using hcard
      · simpa using hdegree
    obtain ⟨H, hV, hH⟩ := hn hadm
    have hsteiner := Hypergraph.isSteinerSystemOf_two_iff.mp hH.isSteinerSystemOf
    exact ⟨_, hsteiner.isCliqueDecomposition hV⟩

end SimpleGraph
