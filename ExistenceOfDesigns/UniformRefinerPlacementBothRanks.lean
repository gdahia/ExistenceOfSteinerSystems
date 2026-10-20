/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPlacementFullRankMean
public import ExistenceOfDesigns.UniformRefinerPlacementWeighted
public import ExistenceOfDesigns.UniformRefinerPlacementLocalLoad

/-! # Global placement of lower-uniformity refiners in a shared fresh pool -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ η : Type*} [DecidableEq α] [DecidableEq κ] [DecidableEq η]
namespace PoolPlacementSystem
variable {r i k C D DL : ℕ} (P : PoolPlacementSystem α κ η r i k C D DL)

/-- One permutation for each complete local refiner simultaneously bounds
all codimension-one family loads. The constant depends only on the fixed
parameters and the relative size of the fresh pool. -/
theorem exists_global_placement_both_ranks (C₀ : ℕ)
    (hOld : ∀ S ∈ P.centers, ∀ U ⊆ P.Y, U.card = r - i →
      ((P.pieces S).filter (fun q => U ⊆ P.root S q)).card ≤ C₀)
    (c : ℝ) (hc : 0 < c) (hn : 0 < P.V.card)
    (hW : c * P.V.card ≤ ((P.Z \ P.Y).card : ℝ))
    (hWr : 2 * r ≤ (P.Z \ P.Y).card) :
    let μ : ℝ := ((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) / c)) ^ r
    ∃ σ : Finset α → Equiv.Perm ↥(P.Z \ P.Y),
      ∀ s ⊆ P.V, s.card = r - 1 ∨ s.card = r →
      (∑ S ∈ P.centers, (((P.pieces S).filter (fun q =>
        s ⊆ (S ∪ P.root S q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card : ℝ)) ≤
      (if s.card = r then (C : ℝ) else DL) +
        2 * (if s.card = r then μ / P.V.card else μ) +
        2 * (max C 1 : ℕ) *
          (Real.log ((P.V.card.choose (r - 1) + P.V.card.choose r : ℕ) + 1) + 1) := by
  classical
  dsimp only
  let W := P.Z \ P.Y
  let T := (P.V.powersetCard (r - 1) ∪ P.V.powersetCard r).filter (fun s => (s \ P.Z).card < i)
  let μ : ℝ := ((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) / c)) ^ r
  let load : ↥T → ↥P.centers → Equiv.Perm ↥W → ℕ := fun s S π =>
    ((P.pieces S).filter (fun q =>
      (s : Finset α) ⊆ ((S : Finset α) ∪ P.root S q).map (Equiv.Perm.ofSubtype π).toEmbedding)).card
  have hT (s : ↥T) : (s : Finset α) ⊆ P.V ∧
      ((s : Finset α).card = r - 1 ∨ (s : Finset α).card = r) ∧
      ((s : Finset α) \ P.Z).card < i := by
    have h := mem_filter.mp s.property
    rcases mem_union.mp h.1 with hs | hs
    · exact ⟨(mem_powersetCard.mp hs).1, Or.inl (mem_powersetCard.mp hs).2, h.2⟩
    · exact ⟨(mem_powersetCard.mp hs).1, Or.inr (mem_powersetCard.mp hs).2, h.2⟩
  have hWne : W.Nonempty := by
    apply card_pos.mp
    have hpos : (0 : ℝ) < W.card := lt_of_lt_of_le (mul_pos hc (by exact_mod_cast hn)) hW
    exact_mod_cast hpos
  have hCroot (S : ↥P.centers) (q : κ) (hq : q ∈ P.pieces S) :
      ((S : Finset α) ∪ P.root S q).card ≤ k := (P.full_root_card S S.property q hq).le
  have hload (s : ↥T) (S : ↥P.centers) (π : Equiv.Perm ↥W) : load s S π ≤ C := by
    have hmiss : ¬ (S : Finset α) ⊆ s := by
      intro h
      have hsub : (S : Finset α) ⊆ (s : Finset α) \ P.Z := by
        intro x hx
        exact mem_sdiff.mpr ⟨h hx, fun hxZ => disjoint_left.mp
          (P.centers_outside S S.property) hx hxZ⟩
      have := card_le_card hsub
      have := (mem_powersetCard.mp (P.centers_uniform S.property)).2
      have := (hT s).2.2
      omega
    rcases (hT s).2.1 with hs | hs
    · exact pool_placement_local_load_le W S s (P.pieces S) (P.root S)
        ((P.centers_outside S S.property).mono_right sdiff_subset)
        (mem_powersetCard.mp (P.centers_uniform S.property)).2 hs hmiss
        (family_incidence_le_above_rank (P.pieces S) (P.root S) (r - i) C
          (P.upper_degree S S.property)) π
    · apply pool_placement_local_load_le_lower_rank (r := r + 1) (i := i)
        W S s (P.pieces S) (P.root S)
        (mem_powersetCard.mp (P.centers_uniform S.property)).2 (by omega)
      intro u hu
      apply P.upper_degree S S.property u
      have := P.rank_lt
      omega
  obtain ⟨σ, hσ⟩ := exists_pool_permutations_with_expected_loads W
    (fun s : ↥T => (s : Finset α)) (fun S : ↥P.centers => P.pieces S)
    (fun S q => (S : Finset α) ∪ P.root S q) k C hCroot hWne
    (fun s => by
      have hsmall : ((s : Finset α).subtype (· ∈ W)).card ≤ r := by
        rw [card_subtype]
        exact (card_filter_le _ _).trans (by rcases (hT s).2.1 with hs | hs <;> omega)
      exact (Nat.mul_le_mul_left 2 hsmall).trans hWr)
    hload (fun s => if (s : Finset α).card = r then μ / P.V.card else μ) (fun s => by
      have hm : (∑ S ∈ P.centers,
          (((P.pieces S).filter (fun q => (s : Finset α) \ (P.Z \ P.Y) ⊆ S ∪ P.root S q)).card
            : ℝ) *
            (2 * (k : ℝ) / (P.Z \ P.Y).card) ^ ((s : Finset α).subtype (· ∈ P.Z \ P.Y)).card) ≤
          if (s : Finset α).card = r then μ / P.V.card else μ := by
        rcases (hT s).2.1 with hs | hs
        · have hne : (s : Finset α).card ≠ r := by have := P.rank_lt; omega
          rw [ite_eq_right hne]
          exact P.mean_le_with_old_bound C₀ hOld s (hT s).1 hs (hT s).2.2.le c hc hn hW
        · rw [ite_eq_left hs]
          exact P.full_rank_mean_le_with_old_bound C₀ hOld s (hT s).1 hs (hT s).2.2 c hc hn hW
      rw [← Finset.sum_coe_sort P.centers (fun S =>
        (((P.pieces S).filter (fun q => (s : Finset α) \ (P.Z \ P.Y) ⊆ S ∪ P.root S q)).card : ℝ) *
          (2 * (k : ℝ) / (P.Z \ P.Y).card) ^ ((s : Finset α).subtype (· ∈ P.Z \ P.Y)).card)] at hm
      exact hm)
  let σ' : Finset α → Equiv.Perm ↥W := fun S =>
    if hS : S ∈ P.centers then σ ⟨S, hS⟩ else Equiv.refl _
  have hσ' (S : ↥P.centers) : σ' S = σ S := by simp only [σ', dite_eq_left S.property]
  have hcardT : T.card ≤ P.V.card.choose (r - 1) + P.V.card.choose r := by
    exact (card_filter_le _ _).trans ((card_union_le _ _).trans (by rw [card_powersetCard,
      card_powersetCard]))
  have hlog : Real.log (Fintype.card ↥T + 1 : ℝ) ≤
      Real.log ((P.V.card.choose (r - 1) + P.V.card.choose r : ℕ) + 1) := by
    apply Real.log_le_log (by positivity)
    apply add_le_add _ le_rfl
    simpa only [Fintype.card_coe] using (Nat.cast_le (α := ℝ)).mpr hcardT
  have hlogpos : 0 ≤ Real.log ((P.V.card.choose (r - 1) + P.V.card.choose r : ℕ) + 1 : ℝ) :=
    Real.log_nonneg (by
      have h := Nat.cast_nonneg (α := ℝ) (P.V.card.choose (r - 1) + P.V.card.choose r)
      linarith)
  refine ⟨σ', fun s hsV hs => ?_⟩
  by_cases hj : (s \ P.Z).card < i
  · let sT : ↥T := ⟨s, mem_filter.mpr ⟨by
      rcases hs with hs | hs
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨hsV, hs⟩)
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨hsV, hs⟩), hj⟩⟩
    have heq : (∑ S ∈ P.centers, (((P.pieces S).filter (fun q =>
        s ⊆ (S ∪ P.root S q).map (Equiv.Perm.ofSubtype (σ' S)).toEmbedding)).card : ℝ)) =
        ∑ S : ↥P.centers, (load sT S (σ S) : ℝ) := by
      rw [← Finset.sum_coe_sort]
      apply sum_congr rfl
      intro S hS
      simp only [hσ', load, sT]
    rw [heq]
    have h := (hσ sT).le
    have hmain : 2 * (if s.card = r then μ / P.V.card else μ) +
        2 * (max C 1 : ℕ) * (Real.log (Fintype.card ↥T + 1) + 1) ≤
        2 * (if s.card = r then μ / P.V.card else μ) +
          2 * (max C 1 : ℕ) *
            (Real.log ((P.V.card.choose (r - 1) + P.V.card.choose r : ℕ) + 1) + 1) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hfinal := (h.trans hmain).trans (le_add_of_nonneg_left
      (show (0 : ℝ) ≤ if s.card = r then (C : ℝ) else DL by split_ifs <;> positivity))
    simpa only [μ, add_assoc] using hfinal
  · have hreal : (∑ S ∈ P.centers, (((P.pieces S).filter (fun q =>
        s ⊆ (S ∪ P.root S q).map (Equiv.Perm.ofSubtype (σ' S)).toEmbedding)).card : ℝ)) ≤
        if s.card = r then (C : ℝ) else DL := by
      rcases hs with hs | hs
      · have hne : s.card ≠ r := by have := P.rank_lt; omega
        rw [ite_eq_right hne]
        exact_mod_cast pool_placement_deterministic_sum_le P.Y P.Z s P.centers P.pieces P.root
          r i DL
          (fun S hS => (mem_powersetCard.mp (P.centers_uniform hS)).2) hs (by omega)
          P.root_subset P.lower_degree σ'
      · rw [ite_eq_left hs]
        have h := pool_placement_deterministic_sum_le P.Y P.Z s P.centers P.pieces P.root (r +
          1) i C
          (fun S hS => (mem_powersetCard.mp (P.centers_uniform hS)).2) (by omega) (by omega)
          P.root_subset (fun S hS u hu => P.upper_degree S hS u (by have := P.rank_lt; omega)) σ'
        exact_mod_cast h
    apply hreal.trans
    have hm : 0 ≤ μ := by dsimp [μ]; positivity
    have hm' : 0 ≤ if s.card = r then μ / P.V.card else μ := by
      by_cases hsr : s.card = r
      · rw [ite_eq_left hsr]
        exact div_nonneg hm (Nat.cast_nonneg _)
      · rw [ite_eq_right hsr]
        exact hm
    have hb : 0 ≤ 2 * (max C 1 : ℕ) *
        (Real.log ((P.V.card.choose (r - 1) + P.V.card.choose r : ℕ) + 1) + 1 : ℝ) := by positivity
    change _ ≤ (if s.card = r then (C : ℝ) else DL) +
      2 * (if s.card = r then μ / P.V.card else μ) + _
    linarith

end PoolPlacementSystem
end ExistenceOfDesigns.Uniform
