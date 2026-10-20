/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module
public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPhaseBounds
public import ExistenceOfDesigns.UniformRefinerFlatCap
public import ExistenceOfDesigns.UniformRefinerAmbientDegree

/-! # The normalized quantitative result of one lower-uniformity phase -/
@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- The common mean bound used to control loads in a refinement phase. -/
noncomputable def phasePlacementMean (r k b C₀ D DL : ℕ) : ℝ :=
  ((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) * b)) ^ r
/-- The logarithmic tail allowance for simultaneous phase placement bounds. -/
noncomputable def phasePlacementTail (r U n : ℕ) : ℝ :=
  2 * (max U 1 : ℕ) * (Real.log ((n.choose (r - 1) + n.choose r : ℕ) + 1) + 1)
/-- The degree bound obtained from the initial load, mean, and tail allowance. -/
noncomputable def phasePlacementDegree (r k b U C₀ D DL n : ℕ) : ℝ :=
  DL + 2 * phasePlacementMean r k b C₀ D DL + phasePlacementTail r U n
/-- The multiplicity bound obtained from the initial load, scaled mean, and tail allowance. -/
noncomputable def phasePlacementMultiplicity (r k b U C₀ D DL n : ℕ) : ℝ :=
  U + 2 * (phasePlacementMean r k b C₀ D DL/n) + phasePlacementTail r U n

variable {α ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
namespace PreparedFlatPhase
variable {r k i C K U C₀ D DL μ q b : ℕ}

omit [Fintype ι] [Fintype κ] in
lemma exists_capped_placement [Finite κ] [Finite ι]
    (F : PreparedFlatPhase α (ι ⊕ κ) r k i C K U C₀ D DL)
    (p : ι → Finset α) (X : Finset ι)
    (hX : F.placement.input = X.map Function.Embedding.inl)
    (hroot : ∀ e, F.placement.support (Sum.inl e) = p e)
    (hnew : ∀ S ∈ F.placement.centers, ∀ e ∈ F.reserve S, ∃ a, e = Sum.inr a)
    (hir : i < r) (hq : 0 < q) (hqμ : q ≤ μ)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ q)
    (hμ : HasSupportMultiplicity p X μ)
    (hb : 0 < b) (hn : 0 < F.placement.V.card)
    (hW : F.placement.V.card ≤ b * (F.placement.Z \ F.placement.Y).card)
    (hWr : 2 * r ≤ (F.placement.Z \ F.placement.Y).card) :
    let d := phasePlacementDegree r k b U C₀ D DL F.placement.V.card
    let m := ⌈K * phasePlacementMultiplicity r k b U C₀ D DL F.placement.V.card⌉₊
    ∃ n, ∃ p' : ι ⊕ Fin n → Finset α, ∃ R T H,
      FlatRefinementCertificate r k i (max C (2 * 2 ^ (2 * q + 1))) μ (m + q * (μ + m))
        p X F.placement.V F.placement.Z
        (max ((q + 1) * (K * d) + q * D) (d + (2 * 2 ^ (2 * q + 1) * (q + 1) : ℕ) * (D + K * d)))
        n p' R T H := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  classical
  dsimp only
  have hbR : (0 : ℝ)<b := by exact_mod_cast hb
  have hc : (0 : ℝ)<1/b := div_pos zero_lt_one hbR
  have hW' : (1/(b : ℝ)) * F.placement.V.card ≤ ((F.placement.Z \ F.placement.Y).card : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ hbR]
    exact_mod_cast hW
  obtain ⟨σ, hσ⟩ := F.exists_bounded_placement (1/b) hc hn hW' hWr
  let d := phasePlacementDegree r k b U C₀ D DL F.placement.V.card
  let m := phasePlacementMultiplicity r k b U C₀ D DL F.placement.V.card
  let R := F.placement.centers.biUnion F.reserve
  let Y := F.untouched ∪ F.placement.centers.biUnion F.remainder
  let H := F.placement.centers.biUnion F.placement.pieces
  let p' := F.permutedSupport σ
  have hp : ∀ e, p' (Sum.inl e) = p e := by
    intro e
    change componentVertexSupport _ _ _ _ _ = _
    rw [componentVertexSupport, dite_eq_right]
    · exact hroot e
    · rintro ⟨S, hS, he⟩
      obtain ⟨a, ha⟩ := hnew S hS _ he
      cases ha
  have hs : ∀ e ∈ F.placement.input ∪ R, (p' e).card = r ∧ p' e ⊆ F.placement.V := by
    intro e he
    rcases mem_union.mp he with he | he
    · dsimp only [p']
      rw [F.permutedSupport_input σ he]
      exact ⟨F.placement.input_card e he, F.placement.input_subset e he⟩
    · exact F.permuted_reserve_uniform σ e he
  have hpiece : ∀ Q ∈ H, ∀ e ∈ Q, p' e ⊆ F.placement.V := by
    intro Q hQ e he
    exact (hs e ((F.permuted_refiner σ).subset Q hQ he)).2
  have hnonneg : 0 ≤ d ∧ 0 ≤ m := by
    have ht : 0 ≤ phasePlacementTail r U F.placement.V.card := by
      unfold phasePlacementTail
      have hl : 0 ≤ Real.log ((F.placement.V.card.choose (r - 1) + F.placement.V.card.choose r
          : ℕ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (F.placement.V.card.choose (r -
            1) + F.placement.V.card.choose r)])
      positivity
    have hm : 0 ≤ phasePlacementMean r k b C₀ D DL := by
      unfold phasePlacementMean
      positivity
    exact ⟨by dsimp [d, phasePlacementDegree]; positivity,
      by dsimp [m, phasePlacementMultiplicity]; positivity⟩
  have hbound (s : Finset α) (hsr : s.card = r - 1 ∨ s.card = r) :
      (labeledSubsetDegree p' R s : ℝ) ≤ K * (if s.card = r then m else d) ∧
      (refinementSubsetDegree p' H s : ℝ) ≤ if s.card = r then m else d := by
    by_cases hsV : s ⊆ F.placement.V
    · have hh := hσ s hsV hsr
      have heq : 2 * (k : ℝ)/(1/(b : ℝ)) = 2 * k * b := by field_simp
      by_cases hr : s.card = r <;>
        simpa only [heq, hr, ite_eq_left, ite_eq_right, ite_false, ite_true,
            phasePlacementMean, phasePlacementTail,
          phasePlacementDegree, phasePlacementMultiplicity, p', R, H, m, d] using hh
    · rw [labeledSubsetDegree_eq_zero_of_not_subset p' R F.placement.V s
        (fun e he => (hs e (mem_union_right _ he)).2) hsV,
        refinementSubsetDegree_eq_zero_of_not_subset p' H F.placement.V s hpiece hsV]
      have hz : 0 ≤ if s.card = r then m else d := by split_ifs <;> linarith [hnonneg.1, hnonneg.2]
      exact ⟨by simpa only [Nat.cast_zero] using mul_nonneg (Nat.cast_nonneg K) hz,
        by simpa only [Nat.cast_zero] using hz⟩
  have hDX : ∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ D := by
    intro s hs
    have hh := F.placement.input_degree s hs
    change labeledSubsetDegree F.placement.support F.placement.input s ≤ D at hh
    rw [hX, labeledSubsetDegree_map_preserving_support p F.placement.support
      Function.Embedding.inl hroot] at hh
    exact_mod_cast hh
  have hRmult : HasSupportMultiplicity p' R ⌈K * m⌉₊ :=
    supportMultiplicity_of_real_rank_bound p' R (K * m)
      (fun e he => (hs e (mem_union_right _ he)).1)
      (fun s hs => by simpa only [ite_eq_left hs] using (hbound s (Or.inr hs)).1)
  apply cap_flat_extension (Nat.le_of_lt hir) hq hqμ hmod p X F.placement.V F.placement.Z
    p' R Y H D (K * d) d hp
  · intro e he a hea
    obtain ⟨S, hS, heS⟩ := mem_biUnion.mp he
    obtain ⟨z, hz⟩ := hnew S hS e heS
    cases hz.symm.trans hea
  · simpa only [hX] using F.permuted_refiner σ
  · simpa only [hX] using F.permuted_participation
  · simpa only [hX] using hs
  · intro e he
    obtain ⟨v, hv⟩ := F.permuted_reserve_fresh σ e he
    exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp (mem_inter.mp hv).2).1⟩⟩
  · exact F.permuted_remainder_flat σ
  · exact F.rank_pos
  · exact hμ
  · exact hRmult
  · exact hDX
  · intro s hs
    simpa only [ite_eq_right (by omega : s.card≠r)] using (hbound s (Or.inl hs)).1
  · intro s hs
    simpa only [ite_eq_right (by omega : s.card≠r)] using (hbound s (Or.inl hs)).2

end PreparedFlatPhase
end ExistenceOfDesigns.Uniform
