/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformGroupedPartialCliqueStep
public import ExistenceOfDesigns.UniformPartialCliqueBudget

/-! # A numerical budget for grouped fresh-set selection -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
theorem exists_grouped_partialClique_pool_step_of_budget
    (V Y root blocked : Finset α) (I A : Finset ι)
    (roots fresh : ι → Finset α) (E : Finset (Finset α)) (r N h b C D F T : ℕ)
    (hY : Y ⊆ V) (hrootB : root ⊆ blocked)
    (hblocked : ∀ i ∈ A, roots i ⊆ blocked) (hblocksize : blocked.card ≤ b)
    (hrootV : root ⊆ V) (hrootsize : root.card ≤ h)
    (hA : A.card ≤ C) (hAV : ∀ i ∈ A, roots i ⊆ V)
    (hAsize : ∀ i ∈ A, (roots i).card ≤ h)
    (hE : E ⊆ V.powersetCard r)
    (hF : ∀ s ⊆ V, s.card = r - 1 → subsetDegree E s ≤ F)
    (hIV : ∀ i ∈ I, roots i ⊆ V) (hIsize : ∀ i ∈ I, r - 1 ≤ (roots i).card)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V) (hfreshsize : ∀ i ∈ I, (fresh i).card ≤ N)
    (hD : ∀ s ⊆ V, s.card = r - 1 → (I.filter (fun i => s ⊆ roots i)).card ≤ D)
    (hbudget : (r * 2 ^ h) * F * V.card ^ (N - 1) * T +
      C * (r * 2 ^ h * 2 ^ N) * D * V.card ^ N < (Y.card - b).choose N * T) :
    ∃ S ⊆ Y \ blocked, S.card = N ∧ Disjoint (partialClique r root S) E ∧
      ∀ i ∈ A, ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
        U.Nonempty → J ⊆ roots i → U ⊆ S → mixedDegree I roots fresh J U < T := by
  classical
  apply exists_grouped_partialClique_pool_step V Y root blocked I A roots fresh E r N T
    hY hrootB hblocked hE
  apply Nat.lt_of_mul_lt_mul_right (a := T)
  rw [add_mul]
  have hsat : (∑ i ∈ A, ∑ l ∈ Icc 1 (min (r - 1) N),
      (saturatedExtensions V (roots i) I roots fresh (r - 1) l T).card *
        (V \ roots i).card ^ (N - l)) * T ≤ C * (r * 2 ^ h * 2 ^ N) * D * V.card ^ N := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ A, (r * 2 ^ h * 2 ^ N) * D * V.card ^ N := sum_le_sum (fun i hi =>
        saturatedExtensions_budget_le V (roots i) I roots fresh r N h D T
          (hAV i hi) (hAsize i hi) hIV hIsize hfresh hfreshsize hD)
      _ = A.card * ((r * 2 ^ h * 2 ^ N) * D * V.card ^ N) := by rw [sum_const, smul_eq_mul]
      _ ≤ C * ((r * 2 ^ h * 2 ^ N) * D * V.card ^ N) := Nat.mul_le_mul_right _ hA
      _ = _ := by ring
  apply lt_of_le_of_lt (Nat.add_le_add
    (Nat.mul_le_mul_right T (edgeExtensions_budget_le V root E r N h F
      hrootV hrootsize hE hF)) hsat)
  apply hbudget.trans_le
  apply Nat.mul_le_mul_right
  apply Nat.choose_le_choose N
  have hc := card_sdiff_add_card_inter Y blocked
  have hi := card_le_card (inter_subset_right : Y ∩ blocked ⊆ blocked)
  omega

end ExistenceOfDesigns.Uniform
