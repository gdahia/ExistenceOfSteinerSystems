/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring -- shake: keep
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Two disjoint pools for a finite refine-down step

## Main statements

* `exists_refiner_pools`: a large vertex set contains two disjoint pools, each of at least an
  eighth of its size and together of at most half.
-/

public section

namespace ExistenceOfSteinerSystems
open Finset
variable {α : Type*} [DecidableEq α]

lemma exists_refiner_pools {k : ℕ} {S : Finset α} (hS : 8 * k + 8 ≤ S.card) :
    ∃ U W : Finset α,
      U ⊆ S ∧ W ⊆ S ∧ Disjoint U W ∧
      k - 2 ≤ U.card ∧ 2 * (k - 1) ≤ W.card ∧
      0 < U.card ∧ 0 < W.card ∧
      S.card ≤ 8 * U.card ∧ S.card ≤ 8 * W.card ∧
      (U ∪ W).card ≤ S.card / 2 := by
  obtain ⟨U,hUS,hU⟩ := exists_subset_card_eq (show S.card / 4 ≤ S.card by omega)
  have hleft : S.card / 4 ≤ (S \ U).card := by
    rw [card_sdiff_of_subset hUS,hU]
    omega
  obtain ⟨W,hWS,hW⟩ := exists_subset_card_eq hleft
  have hdisj : Disjoint U W := by
    apply disjoint_left.mpr
    intro v hvU hvW
    exact (mem_sdiff.mp (hWS hvW)).2 hvU
  refine ⟨U,W,hUS,hWS.trans sdiff_subset,hdisj,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try omega
  rw [card_union_of_disjoint hdisj,hU,hW]
  omega

lemma refiner_pool_average_le {a n d b c : ℕ} (ha : a ≤ n * d)
    (hn : n ≤ 8 * b) (hb : 0 < b) : a * c / b ≤ 8 * d * c := by
  apply (Nat.div_le_div_right (Nat.mul_le_mul_right c ha)).trans
  apply (Nat.div_le_div_right (Nat.mul_le_mul_right c (Nat.mul_le_mul_right d hn))).trans
  have heq : (8 * b * d * c) / b = 8 * d * c := by
    rw [show 8 * b * d * c = (8 * d * c) * b by ring, Nat.mul_div_cancel _ hb]
  exact heq.le

end ExistenceOfSteinerSystems
