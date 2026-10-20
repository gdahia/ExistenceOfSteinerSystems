/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition
public import ExistenceOfSteinerSystems.PairDecomposition
public import ExistenceOfSteinerSystems.RefinerExistence
public import ExistenceOfSteinerSystems.RefinerSparseIteration
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Wilson's theorem on the existence of Steiner systems

For every $k$ and every sufficiently large $n$ with $k-1 \mid n-1$ and
$\binom{k}{2} \mid \binom{n}{2}$, the edges of the complete graph $K_n$ can be partitioned
into cliques of size $k$. This is the existence theorem of R. M. Wilson for Steiner systems,
*An existence theory for pairwise balanced designs*,
I, II and III, J. Combin. Theory Ser. A 13 (1972), 220–245 and 246–273, and 18 (1975), 71–79.
The `_of_admissible` theorems give this full statement for Steiner systems and clique
decompositions. The original congruence statements follow as corollaries.

The proof combines finite refiners, sparse absorbers, and robust approximate clique packings.
-/

@[expose] public section

open Filter

namespace Hypergraph

/-- **Wilson's theorem** for all admissible orders. The two arithmetic conditions
are divisibility of the vertex degrees and of the number of pairs. -/
theorem eventually_exists_isSteinerSystem_of_admissible (k : ℕ) :
    ∀ᶠ n in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.IsSteinerSystem k := by
  by_cases hk : k ≤ 2
  · rcases eq_or_lt_of_le hk with rfl | hk
    · apply Filter.Eventually.of_forall
      intro n _ _
      exact ⟨SteinerSystems.blockHypergraph (Finset.univ.powersetCard 2), rfl,
        SteinerSystems.pairs_decompose.isSteinerSystem (by decide)⟩
    · filter_upwards [eventually_ge_atTop 2] with n hn
      intro hdvd _
      have hk0 : k - 1 = 0 := by omega
      rw [hk0, zero_dvd_iff] at hdvd
      omega
  · have hk' : 3 ≤ k := by omega
    exact SteinerSystems.eventually_exists_of_weak_pair_refine_down_of_admissible k hk'
      (SteinerSystems.has_weak_pair_refine_down k hk')

/-- The congruence form of Wilson's theorem follows from full admissibility. -/
theorem eventually_exists_isSteinerSystem (k : ℕ) :
    ∀ᶠ n in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.IsSteinerSystem k := by
  filter_upwards [eventually_exists_isSteinerSystem_of_admissible k] with n hn hdvd
  exact hn ((dvd_mul_left (k - 1) k).trans hdvd)
    (SteinerSystems.choose_two_dvd_of_congruence hdvd)

end Hypergraph

namespace SimpleGraph

/-- **Wilson's theorem**, for clique decompositions at every sufficiently large
order satisfying the necessary degree and edge-count divisibility conditions. -/
theorem eventually_exists_isCliqueDecomposition_of_admissible (k : ℕ) :
    ∀ᶠ n in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 := by
  filter_upwards [Hypergraph.eventually_exists_isSteinerSystem_of_admissible k]
    with n hn hdegree hcard
  obtain ⟨H, hV, hH⟩ := hn hdegree hcard
  exact ⟨_, hH.isCliqueDecomposition hV⟩

/-- **Wilson's theorem**, for clique decompositions. For every $k$ and every large $n$ with
$k(k - 1) \mid n - 1$, the edges of $K_n$ can be partitioned into cliques of size $k$. -/
theorem eventually_exists_isCliqueDecomposition (k : ℕ) :
    ∀ᶠ n in atTop, k * (k - 1) ∣ n - 1 →
      ∃ 𝒞 : Set (Finset (Fin n)), (⊤ : SimpleGraph (Fin n)).IsCliqueDecomposition k 𝒞 := by
  filter_upwards [Hypergraph.eventually_exists_isSteinerSystem k] with n hn hdvd
  obtain ⟨H, hV, hH⟩ := hn hdvd
  exact ⟨_, hH.isCliqueDecomposition hV⟩

end SimpleGraph
