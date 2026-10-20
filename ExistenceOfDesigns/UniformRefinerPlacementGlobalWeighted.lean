/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerPlacementData
public import ExistenceOfDesigns.UniformRefinerPlacementLocalLoad
public import ExistenceOfDesigns.UniformRefinerPlacementWeighted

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
theorem exists_global_placement_with_old_bound (C₀ : ℕ)
    (hOld : ∀ S ∈ P.centers, ∀ U ⊆ P.Y, U.card = r - i →
      ((P.pieces S).filter (fun q => U ⊆ P.root S q)).card ≤ C₀)
    (c : ℝ) (hc : 0 < c) (hn : 0 < P.V.card)
    (hW : c * P.V.card ≤ ((P.Z \ P.Y).card : ℝ))
    (hWr : 2 * r ≤ (P.Z \ P.Y).card) :
    ∃ σ : Finset α → Equiv.Perm ↥(P.Z \ P.Y), ∀ s ⊆ P.V, s.card = r - 1 →
      (∑ S ∈ P.centers, (((P.pieces S).filter (fun q =>
        s ⊆ (S ∪ P.root S q).map (Equiv.Perm.ofSubtype (σ S)).toEmbedding)).card : ℝ)) ≤
      DL + 2 * (((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) / c)) ^ r) +
        2 * (max C 1 : ℕ) * (Real.log ((P.V.card.choose (r - 1) : ℝ) + 1) + 1) := by
  classical
  let W := P.Z \ P.Y
  let T := (P.V.powersetCard (r - 1)).filter (fun s => (s \ P.Z).card < i)
  let μ : ℝ := ((DL : ℝ) + D * C₀) * (max 1 (2 * (k : ℝ) / c)) ^ r
  let load : ↥T → ↥P.centers → Equiv.Perm ↥W → ℕ := fun s S π =>
    ((P.pieces S).filter (fun q =>
      (s : Finset α) ⊆ ((S : Finset α) ∪ P.root S q).map (Equiv.Perm.ofSubtype π).toEmbedding)).card
  have hT (s : ↥T) : (s : Finset α) ⊆ P.V ∧ (s : Finset α).card = r - 1 ∧
      ((s : Finset α) \ P.Z).card < i := by
    have h := mem_filter.mp s.property
    exact ⟨(mem_powersetCard.mp h.1).1, (mem_powersetCard.mp h.1).2, h.2⟩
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
    exact pool_placement_local_load_le W S s (P.pieces S) (P.root S)
      ((P.centers_outside S S.property).mono_right sdiff_subset)
      (mem_powersetCard.mp (P.centers_uniform S.property)).2 (hT s).2.1 hmiss
      (family_incidence_le_above_rank (P.pieces S) (P.root S) (r - i) C
        (P.upper_degree S S.property)) π
  obtain ⟨σ, hσ⟩ := exists_pool_permutations_with_expected_loads W
    (fun s : ↥T => (s : Finset α)) (fun S : ↥P.centers => P.pieces S)
    (fun S q => (S : Finset α) ∪ P.root S q) k C hCroot hWne
    (fun s => by
      have hsmall : ((s : Finset α).subtype (· ∈ W)).card ≤ r := by
        rw [card_subtype]
        exact (card_filter_le _ _).trans ((hT s).2.1 ▸ Nat.sub_le r 1)
      exact (Nat.mul_le_mul_left 2 hsmall).trans hWr)
    hload (fun _ => μ) (fun s => by
      have hm := P.mean_le_with_old_bound C₀ hOld s (hT s).1 (hT s).2.1 (hT s).2.2.le c hc hn hW
      rw [← Finset.sum_coe_sort P.centers (fun S =>
        (((P.pieces S).filter (fun q => (s : Finset α) \ (P.Z \ P.Y) ⊆ S ∪ P.root S q)).card : ℝ) *
          (2 * (k : ℝ) / (P.Z \ P.Y).card) ^ ((s : Finset α).subtype (· ∈ P.Z \ P.Y)).card)] at hm
      exact hm)
  let σ' : Finset α → Equiv.Perm ↥W := fun S =>
    if hS : S ∈ P.centers then σ ⟨S, hS⟩ else Equiv.refl _
  have hσ' (S : ↥P.centers) : σ' S = σ S := by simp only [σ', dite_eq_left S.property]
  have hlog : Real.log (Fintype.card ↥T + 1 : ℝ) ≤
      Real.log ((P.V.card.choose (r - 1) : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    apply add_le_add _ le_rfl
    simp only [Fintype.card_coe]
    exact_mod_cast ((card_filter_le _ _).trans_eq (card_powersetCard (r - 1) P.V) :
      T.card ≤ P.V.card.choose (r - 1))
  have hlogpos : 0 ≤ Real.log ((P.V.card.choose (r - 1) : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (P.V.card.choose (r - 1)); linarith)
  refine ⟨σ', fun s hsV hs => ?_⟩
  by_cases hj : (s \ P.Z).card < i
  · let sT : ↥T := ⟨s, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsV, hs⟩, hj⟩⟩
    have heq : (∑ S ∈ P.centers, (((P.pieces S).filter (fun q =>
        s ⊆ (S ∪ P.root S q).map (Equiv.Perm.ofSubtype (σ' S)).toEmbedding)).card : ℝ)) =
        ∑ S : ↥P.centers, (load sT S (σ S) : ℝ) := by
      rw [← Finset.sum_coe_sort]
      apply sum_congr rfl
      intro S hS
      simp only [hσ', load, sT]
    rw [heq]
    have h := (hσ sT).le
    have hmain : 2 * μ + 2 * (max C 1 : ℕ) * (Real.log (Fintype.card ↥T + 1) + 1) ≤
        2 * μ + 2 * (max C 1 : ℕ) * (Real.log ((P.V.card.choose (r - 1) : ℝ) + 1) + 1) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hfinal := (h.trans hmain).trans (le_add_of_nonneg_left (Nat.cast_nonneg DL))
    simpa only [μ, add_assoc] using hfinal
  · have h := pool_placement_deterministic_sum_le P.Y P.Z s P.centers P.pieces P.root r i DL
      (fun S hS => (mem_powersetCard.mp (P.centers_uniform hS)).2) hs (by omega)
      P.root_subset P.lower_degree σ'
    have hreal : (∑ S ∈ P.centers, (((P.pieces S).filter (fun q =>
      s ⊆ (S ∪ P.root S q).map (Equiv.Perm.ofSubtype (σ' S)).toEmbedding)).card : ℝ)) ≤ DL := by
      exact_mod_cast h
    apply hreal.trans
    have hm : 0 ≤ μ := by dsimp [μ]; positivity
    dsimp [μ] at hm
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (max C 1 : ℕ) by positivity)
      (show 0 ≤ Real.log ((P.V.card.choose (r - 1) : ℝ) + 1) + 1 by linarith)]

end PoolPlacementSystem
end ExistenceOfDesigns.Uniform
