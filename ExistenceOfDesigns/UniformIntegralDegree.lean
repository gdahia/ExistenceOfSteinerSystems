/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformIntegralAlgebra

/-! # Subset degrees of integer clique incidence vectors -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma integralDegree_add (V : Finset α) (r : ℕ) (f g : Finset α → ℤ)
    (s : Finset α) :
    integralDegree V r (f + g) s = integralDegree V r f s + integralDegree V r g s := by
  simp only [integralDegree, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  split_ifs <;> simp

lemma integralDegree_clique (V : Finset α) (r : ℕ) {b : Finset α}
    (hb : b ⊆ V) (z : ℤ) (s : Finset α) (hs : s.card ≤ r) :
    integralDegree V r (fun e => if e ⊆ b then z else 0) s =
      if s ⊆ b then ((b.card - s.card).choose (r - s.card) : ℤ) * z else 0 := by
  unfold integralDegree
  by_cases hsb : s ⊆ b
  · rw [ite_eq_left hsb]
    have hfilter : ((V.powersetCard r).filter (fun e => s ⊆ e ∧ e ⊆ b)) =
        (b.powersetCard r).filter (s ⊆ ·) := by
      ext e
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨_, hec⟩, hse, heb⟩ => ⟨⟨heb, hec⟩, hse⟩,
        fun ⟨⟨heb, hec⟩, hse⟩ => ⟨⟨heb.trans hb, hec⟩, hse, heb⟩⟩
    calc
      _ = ∑ e ∈ (V.powersetCard r).filter (fun e => s ⊆ e ∧ e ⊆ b), z := by
        rw [sum_filter]
        apply sum_congr rfl
        intro e he
        simp only [ite_and]
      _ = _ := by
        rw [hfilter, sum_const, nsmul_eq_mul,
          card_filter_powersetCard_subset s b r hsb hs]
  · rw [ite_eq_right hsb]
    apply sum_eq_zero
    intro e he
    by_cases hse : s ⊆ e
    · have heb : ¬ e ⊆ b := fun h => hsb (hse.trans h)
      simp [hse, heb]
    · simp [hse]

/-- Taking an `s`-degree of a clique incidence vector counts each clique
exactly `choose (k-|s|) (r-|s|)` times. -/
lemma integralDegree_incidence (V : Finset α) (r k : ℕ)
    (w : Finset α → ℤ) (s : Finset α) (hs : s.card ≤ r) :
    integralDegree V r (integralDegree V k w) s =
      ((k - s.card).choose (r - s.card) : ℤ) * integralDegree V k w s := by
  unfold integralDegree
  have hsum (e : Finset α) :
      (if s ⊆ e then ∑ b ∈ V.powersetCard k, if e ⊆ b then w b else 0 else 0) =
        ∑ b ∈ V.powersetCard k, if s ⊆ e then (if e ⊆ b then w b else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [hsum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro b hb
  have h := integralDegree_clique V r (mem_powersetCard.mp hb).1 (w b) s hs
  rw [(mem_powersetCard.mp hb).2] at h
  simpa only [integralDegree, mul_ite, mul_zero] using h

lemma isIntegrallyDivisible_incidence (V : Finset α) (r k : ℕ)
    (w : Finset α → ℤ) :
    IsIntegrallyDivisible V r k (integralDegree V k w) := by
  intro s hs
  rw [integralDegree_incidence V r k w s hs]
  exact dvd_mul_right _ _

lemma IsIntegrallyDivisible.sub {V : Finset α} {r k : ℕ}
    {f g : Finset α → ℤ} (hf : IsIntegrallyDivisible V r k f)
    (hg : IsIntegrallyDivisible V r k g) :
    IsIntegrallyDivisible V r k (f - g) := by
  intro s hs
  rw [integralDegree_sub]
  exact dvd_sub (hf s hs) (hg s hs)

end ExistenceOfDesigns.Uniform
