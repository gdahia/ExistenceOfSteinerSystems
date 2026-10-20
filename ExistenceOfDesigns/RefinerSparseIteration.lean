/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.RefinerFiniteIteration
public import ExistenceOfDesigns.RefinerSparseConversion
public import ExistenceOfDesigns.RefinerExistenceReduction
public import ExistenceOfDesigns.RefinerTerminal

/-! # Sparse refiners from finite weak refinement -/

@[expose] public section
namespace ExistenceOfDesigns
open Finset Filter

lemma labeled_pair_card_le_real_degree {α ι : Type*}
    [DecidableEq α] (p : ι → Finset α)
    (X : Finset ι) (S : Finset α) (d : ℝ)
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2)
    (hd : ∀ v ∈ S, (labeledPairDegree p X v : ℝ) ≤ d) :
    (X.card : ℝ) ≤ S.card * d := by
  have hsum : (X.card : ℝ) * 2 = ∑ v ∈ S, (labeledPairDegree p X v : ℝ) := by
    exact_mod_cast (sum_labeled_pair_degrees p X S hs).symm
  have hle : (∑ v ∈ S, (labeledPairDegree p X v : ℝ)) ≤ S.card * d := by
    calc
      _ ≤ ∑ _v ∈ S, d := sum_le_sum hd
      _ = _ := by simp
  have hx : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  linarith

theorem HasWeakPairRefineDown.toSparseLabeled {k : ℕ} (hk : 3 ≤ k)
    (h : HasWeakPairRefineDown k) : HasSparseLabeledPairRefiners k := by
  classical
  obtain ⟨C, s₀, hC, hs₀, hstep⟩ := h
  let q := multiplicityPacketSize k
  let B := q * s₀.choose 2
  let D := max (C + B) (2 * C + 2 ^ B)
  have hCD : C ≤ D := (Nat.le_add_right C B).trans (le_max_left _ _)
  have hBD : B ≤ D := (Nat.le_add_left B C).trans (le_max_left _ _)
  have hpartD : 2 * C + 2 ^ B ≤ D := le_max_right _ _
  refine ⟨D, ?_⟩
  intro δ hδ
  let η : ℝ := δ/(2 * (D + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : (D + 1 : ℝ) * η = δ/2 := by dsimp [η]; field_simp
  have hηδ : η ≤ δ := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hDη : (D : ℝ) * η ≤ δ/2 := by nlinarith
  obtain ⟨ρ₀, hρ₀, hpotential⟩ := eventually_refinerPotential_small
    (q := q) hC (η/2) (half_pos hη)
  let ρ := min ρ₀ (η/2)
  have hρ : 0 < ρ := lt_min hρ₀ (half_pos hη)
  refine ⟨ρ, hρ, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hpotential, hlim.eventually_ge_atTop 1,
    hlim.eventually_ge_atTop (2/δ)] with n hn hn1 hnδ
  intro X hX hXd
  let d := ⌊ρ * n⌋₊
  have hd (v : Fin n) : Pseudorandom.degree X v ≤ d := Nat.le_floor (hXd v)
  have hdr : (d : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have hdρ₀ : (d : ℝ) ≤ ρ₀ * n :=
    hdr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hq : ∀ e, (X.filter (id · = e)).card ≤ q := by
    intro e
    have hsub : X.filter (id · = e) ⊆ {e} := by
      intro f hf
      exact mem_singleton.mpr (mem_filter.mp hf).2
    have hle := card_le_card hsub
    have hpos := multiplicityPacketSize_pos k hk
    change 0 < q at hpos
    simpa only [card_singleton] using hle.trans
      (show ({e} : Finset (Finset (Fin n))).card ≤ q by simp only [card_singleton]; omega)
  obtain ⟨r⟩ := exists_bounded_refinement hC hs₀ hstep n (Fin n) (Finset (Fin n))
    id X univ d (by simp) (fun e he => hX he) hq hd
  let E := X.map (Function.Embedding.inl : Finset (Fin n) ↪
    Finset (Fin n) ⊕ Fin r.m) ∪ r.reserve
  let H := r.family ∪ terminalRefinerFamily k r.support r.remainder
  have hfull : IsLabeledPairRefiner k r.support r.reserve
      (X.map Function.Embedding.inl) H := r.refiner.finish
  have hparts : ∀ i ∈ E, Pseudorandom.degree H i ≤ D := by
    intro i hi
    have ht := terminal_refiner_label_degree (k := k) (p := r.support)
      r.family r.remainder_card i
    exact ht.trans ((Nat.add_le_add_right (r.participation.degree i hi) _).trans hpartD)
  have hEdegree (v : Fin n) : (labeledPairDegree r.support E v : ℝ) ≤ η * n := by
    change (labeledPairDegree r.support
      (X.map Function.Embedding.inl ∪ r.reserve) v : ℝ) ≤ _
    rw [labeledPairDegree_union _ r.refiner.disjoint.symm,
      labeledPairDegree_map_preserving_support id r.support Function.Embedding.inl
        r.old_support, Nat.cast_add]
    have hR := (r.degree_bound v).trans (hn d hdρ₀)
    have hρn := mul_le_mul_of_nonneg_right (min_le_right ρ₀ (η/2)) (Nat.cast_nonneg n)
    have hxx := hXd v
    change (labeledPairDegree id X v : ℝ) ≤ ρ * n at hxx
    linarith
  have hEcard : (E.card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    have hh := labeled_pair_card_le_real_degree r.support E univ (η * n)
      r.supported (fun v _ => hEdegree v)
    simp only [card_univ, Fintype.card_fin] at hh
    exact hh.trans_eq (by ring)
  refine ⟨r.m, r.support, r.reserve, H, r.old_support, hfull, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (mem_powersetCard.mp (r.supported i hi)).2
  · intro Q hQ
    exact (terminal_refiner_piece_card r.participation.piece_card r.remainder_card Q hQ).trans
      (max_le hCD hBD)
  · exact hparts
  · intro v
    exact (hEdegree v).trans
      (mul_le_mul_of_nonneg_right hηδ (Nat.cast_nonneg n))
  · have hRc : r.reserve.card ≤ E.card := card_le_card subset_union_right
    exact (Nat.cast_le.mpr hRc).trans (hEcard.trans
      (mul_le_mul_of_nonneg_right hηδ (sq_nonneg _)))
  · have hHc := family_card_le_one_add_participation H E D hfull.subset hparts
    have hHcr : (H.card : ℝ) ≤ 1 + (E.card : ℝ) * D := by exact_mod_cast hHc
    have hEc := mul_le_mul_of_nonneg_right hEcard (Nat.cast_nonneg D)
    have hDc := mul_le_mul_of_nonneg_right hDη (sq_nonneg (n : ℝ))
    have hnδ' := (div_le_iff₀ hδ).mp hnδ
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hδnn := mul_le_mul_of_nonneg_left hnn hδ.le
    nlinarith

/-- The finite weak refinement step supplies the full sparse-refiner input. -/
theorem HasWeakPairRefineDown.toSparse {k : ℕ} (hk : 3 ≤ k)
    (h : HasWeakPairRefineDown k) : HasSparsePairRefiners k :=
  (h.toSparseLabeled hk).toSimple hk

/-- Finite refine-down gives existence for every sufficiently large admissible order. -/
theorem eventually_exists_of_weak_pair_refine_down_of_admissible (k : ℕ) (hk : 3 ≤ k)
    (h : HasWeakPairRefineDown k) :
    ∀ᶠ n : ℕ in atTop, k - 1 ∣ n - 1 → k.choose 2 ∣ n.choose 2 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k :=
  eventually_exists_of_sparse_pair_refiners_of_admissible k hk (h.toSparse hk)

/-- All asymptotic and absorption steps follow from the finite refine-down step. -/
theorem eventually_exists_of_weak_pair_refine_down (k : ℕ) (hk : 3 ≤ k)
    (h : HasWeakPairRefineDown k) :
    ∀ᶠ n : ℕ in atTop, k * (k - 1) ∣ n - 1 →
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧ H.IsSteinerSystem k :=
  eventually_exists_of_sparse_pair_refiners k hk (h.toSparse hk)

end ExistenceOfDesigns
