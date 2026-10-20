/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliqueStep

/-! # Numerical budgets for rooted clique extension -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma edgeExtensions_budget_le (V root : Finset α) (E : Finset (Finset α))
    (r N h F : ℕ) (hroot : root ⊆ V) (hsize : root.card ≤ h)
    (hE : E ⊆ V.powersetCard r)
    (hF : ∀ s ⊆ V, s.card = r - 1 → subsetDegree E s ≤ F) :
    (∑ l ∈ Icc 1 (min r N), (edgeExtensions E root l).card * (V \ root).card ^ (N - l)) ≤ (r *
        2 ^ h) * F * V.card ^ (N - 1) := by
  have hterm (l : ℕ) (hl : l ∈ Icc 1 (min r N)) :
      (edgeExtensions E root l).card * (V \ root).card ^ (N - l) ≤ 2 ^ h * F * V.card ^ (N - 1)
          := by
    obtain ⟨hl1, hlmin⟩ := mem_Icc.mp hl
    have hlr := (le_min_iff.mp hlmin).1
    have hlN := (le_min_iff.mp hlmin).2
    have hc : root.card.choose (r - l) ≤ 2 ^ h :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hsize)
    calc
      _ ≤ (2 ^ h * (V.card ^ (l - 1) * F)) * V.card ^ (N - l) := by
        apply Nat.mul_le_mul
        · exact (card_edgeExtensions_le V root r l F E hE hroot hl1 hlr hF).trans
            (Nat.mul_le_mul_right _ hc)
        · exact Nat.pow_le_pow_left (card_le_card sdiff_subset) _
      _ = 2 ^ h * F * (V.card ^ (l - 1) * V.card ^ (N - l)) := by ring
      _ = _ := by rw [← pow_add]; congr 2; omega
  calc
    _ ≤ ∑ _l ∈ Icc 1 (min r N), 2 ^ h * F * V.card ^ (N - 1) := sum_le_sum hterm
    _ ≤ r * (2 ^ h * F * V.card ^ (N - 1)) := by
      rw [sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      simp only [Nat.card_Icc]
      omega
    _ = _ := by ring

omit [DecidableEq ι] in
lemma saturatedExtensions_budget_le (V root : Finset α) (I : Finset ι)
    (roots fresh : ι → Finset α) (r N h D T : ℕ)
    (hroot : root ⊆ V) (hsize : root.card ≤ h)
    (hroots : ∀ i ∈ I, roots i ⊆ V) (hrootsize : ∀ i ∈ I, r - 1 ≤ (roots i).card)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V) (hfreshsize : ∀ i ∈ I, (fresh i).card ≤ N)
    (hD : ∀ s ⊆ V, s.card = r - 1 → (I.filter (fun i => s ⊆ roots i)).card ≤ D) :
    (∑ l ∈ Icc 1 (min (r - 1) N),
      (saturatedExtensions V root I roots fresh (r - 1) l T).card * (V \ root).card ^ (N - l))
          * T ≤ (r * 2 ^ h * 2 ^ N) * D * V.card ^ N := by
  classical
  rw [sum_mul]
  have hterm (l : ℕ) (hl : l ∈ Icc 1 (min (r - 1) N)) :
      ((saturatedExtensions V root I roots fresh (r - 1) l T).card *
        (V \ root).card ^ (N - l)) * T ≤ 2 ^ h * 2 ^ N * D * V.card ^ N := by
    obtain ⟨hl1, hlmin⟩ := mem_Icc.mp hl
    have hld := (le_min_iff.mp hlmin).1
    have hlN := (le_min_iff.mp hlmin).2
    have hc : root.card.choose (r - 1 - l) ≤ 2 ^ h :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hsize)
    calc
      _ = ((saturatedExtensions V root I roots fresh (r - 1) l T).card * T) *
          (V \ root).card ^ (N - l) := by ring
      _ ≤ (2 ^ h * ((V.card ^ l * D) * 2 ^ N)) * V.card ^ (N - l) := by
        apply Nat.mul_le_mul
        · apply (card_saturatedExtensions_mul_le V root I roots fresh (r - 1) l N T D
            hroot hld hroots hrootsize hfresh hfreshsize hD).trans
          exact Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow N l))
        · exact Nat.pow_le_pow_left (card_le_card sdiff_subset) _
      _ = 2 ^ h * 2 ^ N * D * (V.card ^ l * V.card ^ (N - l)) := by ring
      _ = _ := by rw [← pow_add V.card l (N - l), Nat.add_sub_of_le hlN]
  calc
    _ ≤ ∑ _l ∈ Icc 1 (min (r - 1) N), 2 ^ h * 2 ^ N * D * V.card ^ N := sum_le_sum hterm
    _ ≤ r * (2 ^ h * 2 ^ N * D * V.card ^ N) := by
      rw [sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      simp only [Nat.card_Icc]
      omega
    _ = _ := by ring

omit [DecidableEq ι] in
/-- A numerical criterion independent of the particular partial embedding. -/
theorem exists_partialClique_step_of_budget (V root : Finset α) (I : Finset ι)
    (roots fresh : ι → Finset α) (E : Finset (Finset α)) (r N h D F T : ℕ)
    (hroot : root ⊆ V) (hsize : root.card ≤ h)
    (hE : E ⊆ V.powersetCard r)
    (hF : ∀ s ⊆ V, s.card = r - 1 → subsetDegree E s ≤ F)
    (hroots : ∀ i ∈ I, roots i ⊆ V) (hrootsize : ∀ i ∈ I, r - 1 ≤ (roots i).card)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V) (hfreshsize : ∀ i ∈ I, (fresh i).card ≤ N)
    (hD : ∀ s ⊆ V, s.card = r - 1 → (I.filter (fun i => s ⊆ roots i)).card ≤ D)
    (hbudget : (r * 2 ^ h) * F * V.card ^ (N - 1) * T +
      (r * 2 ^ h * 2 ^ N) * D * V.card ^ N < (V.card - h).choose N * T) :
    ∃ S ⊆ V \ root, S.card = N ∧ Disjoint (partialClique r root S) E ∧
      ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
        U.Nonempty → J ⊆ root → U ⊆ S → mixedDegree I roots fresh J U < T := by
  classical
  apply exists_partialClique_step V root I roots fresh E r N T hE
  apply Nat.lt_of_mul_lt_mul_right (a := T)
  rw [add_mul]
  apply lt_of_le_of_lt (Nat.add_le_add
    (Nat.mul_le_mul_right T (edgeExtensions_budget_le V root E r N h F hroot hsize hE hF))
    (saturatedExtensions_budget_le V root I roots fresh r N h D T hroot hsize
      hroots hrootsize hfresh hfreshsize hD))
  apply hbudget.trans_le
  apply Nat.mul_le_mul_right
  apply Nat.choose_le_choose N
  rw [card_sdiff_of_subset hroot]
  omega

end ExistenceOfDesigns.Uniform
