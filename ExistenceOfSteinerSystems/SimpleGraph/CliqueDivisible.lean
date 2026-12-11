/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Divisible graphs

A graph is `q`-divisible when its degrees are divisible by `q - 1` and its edge count is divisible
by `q.choose 2`. These conditions are preserved by subtracting a divisible subgraph.

## Main definitions

* `SimpleGraph.IsCliqueDivisible`: the degree and edge-count divisibility conditions.

## Main statements

* `SimpleGraph.IsCliqueDivisible.sdiff`: removing a divisible subgraph preserves divisibility.
* `SimpleGraph.isCliqueDivisible_top_iff`: the divisibility conditions for a nonempty complete
  graph.
-/

public section

namespace SimpleGraph

variable {α : Type*}

/-- The degree and edge-count divisibility conditions for a clique decomposition. -/
@[expose] def IsCliqueDivisible (G : SimpleGraph α) (q : ℕ) : Prop :=
  (∀ v, q - 1 ∣ (G.neighborSet v).ncard) ∧ q.choose 2 ∣ G.edgeSet.ncard

lemma isCliqueDivisible_iff [Fintype α] (G : SimpleGraph α) (q : ℕ)
    [DecidableRel G.Adj] :
    G.IsCliqueDivisible q ↔ (∀ v, q - 1 ∣ G.degree v) ∧ q.choose 2 ∣ G.edgeFinset.card := by
  simp [IsCliqueDivisible, degree, neighborFinset, edgeFinset, Set.ncard_eq_toFinset_card']

/-- The empty graph satisfies both divisibility conditions. -/
private lemma isCliqueDivisible_bot (q : ℕ) : (⊥ : SimpleGraph α).IsCliqueDivisible q := by
  simp [IsCliqueDivisible]

/-- Divisibility is preserved by removing a divisible subgraph. -/
lemma IsCliqueDivisible.sdiff [Finite α] {G H : SimpleGraph α} {q : ℕ}
    (hG : G.IsCliqueDivisible q) (hH : H.IsCliqueDivisible q) (hHG : H ≤ G) :
    (G \ H).IsCliqueDivisible q := by
  obtain ⟨hGdegree, hGcard⟩ := hG
  obtain ⟨hHdegree, hHcard⟩ := hH
  constructor
  · intro v
    rw [neighborSet_sdiff, Set.ncard_sdiff (neighborSet_mono hHG v)]
    exact Nat.dvd_sub (hGdegree v) (hHdegree v)
  · rw [edgeSet_sdiff, Set.ncard_sdiff (edgeSet_mono hHG)]
    exact Nat.dvd_sub hGcard hHcard

/-- A nonempty complete graph is `q`-divisible exactly when `q - 1 ∣ n - 1` and
`q.choose 2 ∣ n.choose 2`. -/
lemma isCliqueDivisible_top_iff (q : ℕ) {n : ℕ} (hn : 0 < n) :
    (⊤ : SimpleGraph (Fin n)).IsCliqueDivisible q ↔
      q - 1 ∣ n - 1 ∧ q.choose 2 ∣ n.choose 2 := by
  rw [isCliqueDivisible_iff]
  constructor
  · rintro ⟨hd, he⟩
    exact ⟨by simpa using hd ⟨0, hn⟩,
      by simpa only [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] using he⟩
  · rintro ⟨hd, he⟩
    constructor
    · intro v
      simpa using hd
    · simpa only [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] using he

end SimpleGraph
