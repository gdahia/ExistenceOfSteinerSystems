/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith -- shake: keep
public import Mathlib.Tactic.Positivity -- shake: keep

/-! # Nested pools for the finitely many flatness phases -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- A chosen subset containing half of the pool's vertices, rounded down. -/
noncomputable def halfPool (Z : Finset α) : Finset α :=
  Classical.choose (exists_subset_card_eq (Nat.div_le_self Z.card 2))

omit [DecidableEq α] in
lemma halfPool_subset (Z : Finset α) : halfPool Z ⊆ Z :=
  (Classical.choose_spec (exists_subset_card_eq (Nat.div_le_self Z.card 2))).1

omit [DecidableEq α] in
lemma card_halfPool (Z : Finset α) : (halfPool Z).card = Z.card / 2 :=
  (Classical.choose_spec (exists_subset_card_eq (Nat.div_le_self Z.card 2))).2

/-- The nested pools obtained by repeatedly taking a half-sized subset. -/
noncomputable def halvingPools (Z : Finset α) : ℕ → Finset α
  | 0 => Z
  | i + 1 => halfPool (halvingPools Z i)

omit [DecidableEq α] in
lemma halvingPools_antitone (Z : Finset α) : Antitone (halvingPools Z) :=
  antitone_nat_of_succ_le (fun _i => halfPool_subset _)

omit [DecidableEq α] in
lemma halvingPools_subset (Z : Finset α) (i : ℕ) : halvingPools Z i ⊆ Z :=
  halvingPools_antitone Z (Nat.zero_le i)

omit [DecidableEq α] in
lemma card_halvingPools (Z : Finset α) (i : ℕ) :
    (halvingPools Z i).card = Z.card / 2 ^ i := by
  induction i with
  | zero => simp [halvingPools]
  | succ i ih =>
    rw [halvingPools, card_halfPool, ih, Nat.div_div_eq_div_mul, pow_succ]

lemma halvingPools_gap (Z : Finset α) (i : ℕ) :
    (halvingPools Z i).card ≤ 2 * (halvingPools Z i \ halvingPools Z (i + 1)).card := by
  have hs : halvingPools Z (i + 1) ⊆ halvingPools Z i :=
    halvingPools_antitone Z (Nat.le_succ i)
  have hc : (halvingPools Z (i + 1)).card = (halvingPools Z i).card / 2 :=
    card_halfPool _
  rw [card_sdiff_of_subset hs]
  omega

lemma le_twice_mul_div {n d : ℕ} (hd : 0 < d) (hn : 2 * d ≤ n) :
    n ≤ 2 * d * (n / d) := by
  have hq : 2 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hn
  have heq := Nat.mod_add_div n d
  have hrem := Nat.mod_lt n hd
  nlinarith

/-- The outer pool has between a quarter and a half of the ambient vertices.
Every pool and every gap in a fixed number of halvings has linear size. -/
theorem exists_refiner_nested_pools (t : ℕ) (S P : Finset α)
    (hSP : S.card ≤ 3 * P.card)
    (hn : 12 * 2 ^ t ≤ S.card) :
    ∃ Z : Finset α, Z ⊆ P ∧ Z.card = S.card / 3 ∧
      S.card / 4 ≤ Z.card ∧ Z.card ≤ S.card / 2 ∧
      (∀ i, halvingPools Z i ⊆ P) ∧
      (∀ i ≤ t, S.card ≤ (6 * 2 ^ t) * (halvingPools Z i).card) ∧
      (∀ i ≤ t, S.card ≤
        (12 * 2 ^ t) * (halvingPools Z i \ halvingPools Z (i + 1)).card) := by
  have hcard : S.card / 3 ≤ P.card := by omega
  obtain ⟨Z, hZP, hZ⟩ := exists_subset_card_eq hcard
  refine ⟨Z, hZP, hZ, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro i
    exact (halvingPools_subset Z i).trans hZP
  · intro i hi
    have hd : 0 < 3 * 2 ^ t := by positivity
    have hh := le_twice_mul_div hd (show 2 * (3 * 2 ^ t) ≤ S.card by omega)
    have hc : (halvingPools Z t).card = S.card / (3 * 2 ^ t) := by
      rw [card_halvingPools, hZ, Nat.div_div_eq_div_mul]
    rw [← hc] at hh
    have hct := card_le_card (halvingPools_antitone Z hi)
    nlinarith
  · intro i hi
    have hd : 0 < 3 * 2 ^ t := by positivity
    have hh := le_twice_mul_div hd (show 2 * (3 * 2 ^ t) ≤ S.card by omega)
    have hc : (halvingPools Z t).card = S.card / (3 * 2 ^ t) := by
      rw [card_halvingPools, hZ, Nat.div_div_eq_div_mul]
    rw [← hc] at hh
    have hct := card_le_card (halvingPools_antitone Z hi)
    have hgap := halvingPools_gap Z i
    nlinarith

/-- Add an empty innermost pool, so the first phase can start with an arbitrary
uniform input and all later phases use the same pool interface. -/
theorem exists_refiner_phase_pools (r : ℕ) (hr : 0 < r) (S P : Finset α)
    (hPS : P ⊆ S) (hSP : S.card ≤ 3 * P.card) (hn : 12 * 2 ^ r ≤ S.card) :
    ∃ pool : ℕ → Finset α, pool r = ∅ ∧ pool 0 ⊆ P ∧
      S.card / 4 ≤ (pool 0).card ∧ (pool 0).card ≤ S.card / 2 ∧
      Antitone pool ∧
      (∀ i, pool i ⊆ S) ∧
      (∀ i < r, S.card ≤ (12 * 2 ^ r) * (pool i \ pool (i + 1)).card ∧
        (pool i).card ≤ 3 * (pool i \ pool (i + 1)).card) := by
  obtain ⟨Z, hZP, hZcard, hZlo, hZhi, hp, hsize, hgap⟩ :=
    exists_refiner_nested_pools r S P hSP hn
  let pool : ℕ → Finset α := fun i => if i < r then halvingPools Z i else ∅
  have hzero : pool 0 = Z := by simp [pool, hr, halvingPools]
  have hanti : Antitone pool := by
    intro i j hij
    by_cases hj : j < r
    · have hi : i < r := hij.trans_lt hj
      simpa only [pool, ite_eq_left hj, ite_eq_left hi] using halvingPools_antitone Z hij
    · simp only [pool, ite_eq_right hj]
      exact empty_subset _
  refine ⟨pool, by simp [pool], by simpa only [hzero] using hZP,
    by simpa only [hzero] using hZlo, by simpa only [hzero] using hZhi, hanti, ?_, ?_⟩
  · intro i
    exact ((hanti (Nat.zero_le i)).trans (by simpa only [hzero] using hZP)).trans hPS
  · intro i hi
    by_cases hj : i + 1 < r
    · simp only [pool, ite_eq_left hi, ite_eq_left hj]
      exact ⟨hgap i hi.le, by have := halvingPools_gap Z i; omega⟩
    · simp only [pool, ite_eq_left hi, ite_eq_right hj, sdiff_empty]
      exact ⟨(hsize i hi.le).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 6 ≤ 12))), by omega⟩

end ExistenceOfDesigns.Uniform
