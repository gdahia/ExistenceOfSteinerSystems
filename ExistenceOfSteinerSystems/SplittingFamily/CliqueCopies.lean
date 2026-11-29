/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.GraphVector
import ExistenceOfSteinerSystems.IntegerSpan.SignedCliqueSum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Indexed copies of cliques

A natural multiplicity gives a separate finite index for every occurrence of a clique.
These indices distinguish the fresh vertices used for different switch attachments.

## Main definitions

* `CliqueCopies`: one index for each occurrence of each clique in a natural combination.
* `copiedClique`: the vertex set of the clique of an indexed occurrence.

## Main statements

* `IsCliqueDivisible.exists_sum_copiedCliqueVector_eq_add`: a divisible graph has positive and
  negative indexed copies satisfying the edge identity.
-/

public section

namespace SimpleGraph

variable {α : Type*} {q : ℕ}

/-- One index for each occurrence of each clique in a natural combination. -/
abbrev CliqueCopies (m : {s : Finset α // s.card = q} → ℕ) :=
  Σ s : {s : Finset α // s.card = q}, Fin (m s)

/-- The vertex set of the clique represented by an indexed occurrence. -/
def copiedClique {m : {s : Finset α // s.card = q} → ℕ} : CliqueCopies m → Finset α
  | ⟨s, _⟩ => s.val

private lemma card_copiedClique {m : {s : Finset α // s.card = q} → ℕ} (i : CliqueCopies m) :
    (copiedClique i).card = q := by
  obtain ⟨⟨s, hs⟩, i⟩ := i
  exact hs

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma card_cliqueCopies (m : {s : Finset α // s.card = q} → ℕ) :
    Fintype.card (CliqueCopies m) = ∑ s, m s := by
  simp [CliqueCopies]

private lemma sum_copiedCliqueVector (m : {s : Finset α // s.card = q} → ℕ) :
    ∑ i : CliqueCopies m, cliqueVector (copiedClique i) = ∑ s, m s • cliqueVector s.val := by
  rw [Fintype.sum_sigma]
  simp [copiedClique]

/-- A divisible graph has positive and negative indexed copies satisfying the edge identity. -/
lemma IsCliqueDivisible.exists_sum_copiedCliqueVector_eq_add (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.IsCliqueDivisible q) :
    ∃ m n : {s : Finset α // s.card = q} → ℕ,
      (∀ s, m s = 0 ∨ n s = 0) ∧
      (∑ i : CliqueCopies m, cliqueVector (copiedClique i)) =
        graphVector G + ∑ i : CliqueCopies n, cliqueVector (copiedClique i) := by
  obtain ⟨m, n, hmn, hsum⟩ := hG.exists_nat_sum_cliqueVector_eq_add hq hcard G
  exact ⟨m, n, hmn, by simpa [sum_copiedCliqueVector] using hsum⟩

end SimpleGraph
