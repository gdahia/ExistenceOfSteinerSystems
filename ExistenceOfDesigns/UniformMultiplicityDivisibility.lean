/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDesign
public import ExistenceOfDesigns.UniformMultiplicityLayers

/-! # Divisibility and subtraction for edge multiplicities -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- The subset divisibility conditions for a prescribed edge multiplicity. -/
def IsMultiplicityDivisible (r k : ℕ) (V : Finset α) (m : Finset α → ℕ) : Prop :=
  ∀ s : Finset α, s.card < r →
    (k - s.card).choose (r - s.card) ∣ multiplicityDegree r V m s

/-- The necessary binomial conditions for a design of index `ℓ`. -/
def IsMultiplicityAdmissible (r k ℓ n : ℕ) : Prop :=
  ∀ i < r, (k - i).choose (r - i) ∣ ℓ * (n - i).choose (r - i)

lemma multiplicityDegree_congr {r : ℕ} {V : Finset α} {m m' : Finset α → ℕ}
    (h : ∀ e ∈ V.powersetCard r, m e = m' e) (s : Finset α) :
    multiplicityDegree r V m s = multiplicityDegree r V m' s :=
  sum_congr rfl (fun e he => h e (mem_filter.mp he).1)

lemma multiplicityDegree_eq_zero_of_not_subset (r : ℕ) (V s : Finset α)
    (m : Finset α → ℕ) (hs : ¬ s ⊆ V) : multiplicityDegree r V m s = 0 := by
  have he : (V.powersetCard r).filter (s ⊆ ·) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e he hse
    exact hs (hse.trans (mem_powersetCard.mp he).1)
  simp [multiplicityDegree, he]

lemma multiplicityDegree_const (r ℓ : ℕ) (V s : Finset α) (hsV : s ⊆ V)
    (hsr : s.card ≤ r) :
    multiplicityDegree r V (fun _ => ℓ) s = ℓ * (V.card - s.card).choose (r - s.card) := by
  simp only [multiplicityDegree, sum_const, smul_eq_mul]
  rw [card_filter_powersetCard_subset s V r hsV hsr]
  exact Nat.mul_comm _ _

/-- Admissibility is exactly divisibility of constant multiplicity on all edges. -/
theorem isMultiplicityDivisible_complete_iff (r k ℓ : ℕ) (V : Finset α)
    (hrV : r ≤ V.card) :
    IsMultiplicityDivisible r k V (fun _ => ℓ) ↔ IsMultiplicityAdmissible r k ℓ V.card := by
  constructor
  · intro h i hi
    obtain ⟨s, hsV, hsi⟩ := exists_subset_card_eq (s := V) (n := i) (hi.le.trans hrV)
    have hd := h s (by omega)
    rw [multiplicityDegree_const r ℓ V s hsV (by omega), hsi] at hd
    exact hd
  · intro h s hs
    by_cases hsV : s ⊆ V
    · rw [multiplicityDegree_const r ℓ V s hsV hs.le]
      exact h s.card hs
    · rw [multiplicityDegree_eq_zero_of_not_subset r V s _ hsV]
      exact dvd_zero _

/-- Count pairs of an `r`-edge and a containing block, fixing the test subset. -/
lemma multiplicityDegree_block_usage (r k : ℕ) (V : Finset α)
    (B : Finset (Finset α)) (hB : B ⊆ V.powersetCard k)
    (s : Finset α) (hsr : s.card ≤ r) :
    multiplicityDegree r V (subsetDegree B) s =
      (k - s.card).choose (r - s.card) * subsetDegree B s := by
  have hcount (b : Finset α) (hb : b ∈ B) :
      ∑ e ∈ (V.powersetCard r).filter (s ⊆ ·), (if e ⊆ b then 1 else 0 : ℕ) =
        if s ⊆ b then (k - s.card).choose (r - s.card) else 0 := by
    rw [sum_boole, Nat.cast_id]
    have heq : ((V.powersetCard r).filter (s ⊆ ·)).filter (· ⊆ b) =
        (b.powersetCard r).filter (s ⊆ ·) := by
      ext e
      simp only [mem_filter, mem_powersetCard]
      have hbV := (mem_powersetCard.mp (hB hb)).1
      constructor
      · rintro ⟨⟨⟨heV, her⟩, hse⟩, heb⟩
        exact ⟨⟨heb, her⟩, hse⟩
      · rintro ⟨⟨heb, her⟩, hse⟩
        exact ⟨⟨⟨heb.trans hbV, her⟩, hse⟩, heb⟩
    rw [heq]
    by_cases hsb : s ⊆ b
    · rw [ite_eq_left hsb, card_filter_powersetCard_subset s b r hsb hsr,
        (mem_powersetCard.mp (hB hb)).2]
    · rw [ite_eq_right hsb]
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he hse
      exact hsb (hse.trans (mem_powersetCard.mp he).1)
  calc
    _ = ∑ e ∈ (V.powersetCard r).filter (s ⊆ ·),
        ∑ b ∈ B, (if e ⊆ b then 1 else 0 : ℕ) := by
      simp only [multiplicityDegree, subsetDegree, sum_boole, Nat.cast_id]
    _ = ∑ b ∈ B, ∑ e ∈ (V.powersetCard r).filter (s ⊆ ·),
        (if e ⊆ b then 1 else 0 : ℕ) := sum_comm
    _ = ∑ b ∈ B, if s ⊆ b then (k - s.card).choose (r - s.card) else 0 :=
      sum_congr rfl hcount
    _ = _ := by
      rw [← sum_filter]
      simp [subsetDegree, Nat.mul_comm]

lemma isMultiplicityDivisible_block_usage (r k : ℕ) (V : Finset α)
    (B : Finset (Finset α)) (hB : B ⊆ V.powersetCard k) :
    IsMultiplicityDivisible r k V (subsetDegree B) := by
  intro s hs
  rw [multiplicityDegree_block_usage r k V B hB s hs.le]
  exact dvd_mul_right _ _

lemma multiplicityDegree_sub {r : ℕ} {V : Finset α} {m u : Finset α → ℕ}
    (hu : ∀ e ∈ V.powersetCard r, u e ≤ m e) (s : Finset α) :
    multiplicityDegree r V (fun e => m e - u e) s =
      multiplicityDegree r V m s - multiplicityDegree r V u s :=
  sum_tsub_distrib _ (fun e he => hu e (mem_filter.mp he).1)

lemma IsMultiplicityDivisible.sub {r k : ℕ} {V : Finset α} {m u : Finset α → ℕ}
    (hm : IsMultiplicityDivisible r k V m) (hu : IsMultiplicityDivisible r k V u)
    (husage : ∀ e ∈ V.powersetCard r, u e ≤ m e) :
    IsMultiplicityDivisible r k V (fun e => m e - u e) := by
  intro s hs
  rw [multiplicityDegree_sub husage]
  exact Nat.dvd_sub (hm s hs) (hu s hs)

/-- Subtracting the usage of distinct blocks preserves all divisibility conditions. -/
theorem IsMultiplicityDivisible.sub_block_usage {r k : ℕ} {V : Finset α}
    {m : Finset α → ℕ} (hm : IsMultiplicityDivisible r k V m)
    (B : Finset (Finset α)) (hB : B ⊆ V.powersetCard k)
    (husage : ∀ e ∈ V.powersetCard r, subsetDegree B e ≤ m e) :
    IsMultiplicityDivisible r k V (fun e => m e - subsetDegree B e) :=
  hm.sub (isMultiplicityDivisible_block_usage r k V B hB) husage

/-- Every exact finite design satisfies the prescribed multiplicity divisibility. -/
lemma IsMultiplicityDecomposition.isDivisible {r k : ℕ} {V : Finset α}
    {m : Finset α → ℕ} {B : Finset (Finset α)}
    (h : IsMultiplicityDecomposition r k V m B) : IsMultiplicityDivisible r k V m := by
  intro s hs
  rw [← multiplicityDegree_congr h.degree s]
  exact isMultiplicityDivisible_block_usage r k V B h.blocks s hs

end ExistenceOfDesigns.Uniform
