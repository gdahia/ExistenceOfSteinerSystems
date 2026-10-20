/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.ReserveAsymptotics

/-!
# Reserves cover every sufficiently sparse leftover

The reserve is chosen before the leftover is known. Its completion counts
dominate the Haxell resource-usage bound for every graph of sufficiently small
maximum degree disjoint from the reserve.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset Filter

lemma scaled_choose_step_le {n k a : ℕ} (hk : a < k) (hn : k ≤ n)
    (hna : 2 * a ≤ n) :
    (n : ℝ) * ((n - (a + 1)).choose (k - (a + 1)) : ℝ) ≤
      2 * k * ((n - a).choose (k - a) : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (n - (a + 1)) (k - (a + 1))
  rw [show n - (a + 1) + 1 = n - a by omega,
    show k - (a + 1) + 1 = k - a by omega] at h
  have hreal :
      ((n - a : ℕ) : ℝ) * ((n - (a + 1)).choose (k - (a + 1)) : ℝ) =
        ((n - a).choose (k - a) : ℝ) * ((k - a : ℕ) : ℝ) := by exact_mod_cast h
  have hnreal : (n : ℝ) ≤ 2 * ((n - a : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - a) by omega)
  calc
    _ ≤ (2 * ((n - a : ℕ) : ℝ)) *
        ((n - (a + 1)).choose (k - (a + 1)) : ℝ) :=
      mul_le_mul_of_nonneg_right hnreal (Nat.cast_nonneg _)
    _ = 2 * ((k - a : ℕ) : ℝ) * ((n - a).choose (k - a) : ℝ) := by
      nlinarith [hreal]
    _ ≤ _ := by
      gcongr
      exact_mod_cast Nat.sub_le k a

/-- The total overlap coefficient has the same growth order as the number of
cliques through one pair, with an explicit constant. -/
lemma reserve_overlap_coefficient_le {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) (hn6 : 6 ≤ n) :
    (n : ℝ) * (2 * ((n - 3).choose (k - 3) : ℝ) +
      n * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ)) ≤
      8 * (k : ℝ) ^ 2 * ((n - 2).choose (k - 2) : ℝ) := by
  have h3 := scaled_choose_step_le (a := 2) (by omega) hn (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hterm3 : (n : ℝ) * (2 * ((n - 3).choose (k - 3) : ℝ)) ≤
      4 * (k : ℝ) ^ 2 * ((n - 2).choose (k - 2) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hksq
      (Nat.cast_nonneg ((n - 2).choose (k - 2)))
    nlinarith
  by_cases hk4 : 4 ≤ k
  · have h4 := scaled_choose_step_le (a := 3) (by omega) hn (by omega)
    have hterm4 : (n : ℝ) * (n * ((n - 4).choose (k - 4) : ℝ)) ≤
        4 * (k : ℝ) ^ 2 * ((n - 2).choose (k - 2) : ℝ) := by
      calc
        _ ≤ (n : ℝ) * (2 * k * ((n - 3).choose (k - 3) : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)
        _ = (2 * k : ℝ) * (n * ((n - 3).choose (k - 3) : ℝ)) := by ring
        _ ≤ (2 * k : ℝ) * (2 * k * ((n - 2).choose (k - 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    rw [ite_eq_left hk4, mul_add]
    linarith
  · rw [ite_eq_right hk4, Nat.cast_zero, mul_zero, add_zero]
    have hnonneg : 0 ≤ (k : ℝ) ^ 2 * ((n - 2).choose (k - 2) : ℝ) := by positivity
    linarith

/-- A fixed positive fraction of available completions suffices for a suitably
small, fixed maximum-degree tolerance on the leftover. -/
lemma exists_reserve_covering_tolerance (k : ℕ) (hk : 3 ≤ k) (p : ℝ) (hp : 0 < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, k ≤ n → 6 ≤ n →
      ∀ d : ℕ, (d : ℝ) ≤ η * n →
        (((2 * k.choose 2 - 3) *
          ((2 * d) * (n - 3).choose (k - 3) +
            (n * d) * (if 4 ≤ k then (n - 4).choose (k - 4) else 0)) : ℕ) : ℝ) <
          ((n - 2).choose (k - 2) : ℝ) * p / 2 := by
  let K : ℝ := (2 * k.choose 2 - 3 : ℕ)
  have hK : 0 < K := by
    have h := Nat.choose_le_choose 2 hk
    norm_num at h
    have hnat : 0 < 2 * k.choose 2 - 3 := by omega
    dsimp [K]
    exact_mod_cast hnat
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let η := p / (32 * K * (k : ℝ) ^ 2)
  have hη : 0 < η := div_pos hp (by positivity)
  refine ⟨η, hη, ?_⟩
  intro n hn hn6 d hd
  have hD : (0 : ℝ) < (n - 2).choose (k - 2) := by
    exact_mod_cast (Nat.choose_pos (show k - 2 ≤ n - 2 by omega))
  have hcoeff := reserve_overlap_coefficient_le hk hn hn6
  have hconstant : K * η * (8 * (k : ℝ) ^ 2) = p / 4 := by
    dsimp [η]
    field_simp
    ring
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  change K * (2 * (d : ℝ) * ((n - 3).choose (k - 3) : ℝ) +
    (n * d) * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ)) < _
  calc
    _ = K * (d : ℝ) * (2 * ((n - 3).choose (k - 3) : ℝ) +
        n * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ)) := by ring
    _ ≤ K * (η * n) * (2 * ((n - 3).choose (k - 3) : ℝ) +
        n * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ)) := by
      gcongr
    _ = (K * η) * ((n : ℝ) * (2 * ((n - 3).choose (k - 3) : ℝ) +
        n * ((if 4 ≤ k then (n - 4).choose (k - 4) else 0 : ℕ) : ℝ))) := by ring
    _ ≤ (K * η) * (8 * (k : ℝ) ^ 2 * ((n - 2).choose (k - 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hK.le hη.le)
    _ = (p / 4) * ((n - 2).choose (k - 2) : ℝ) := by rw [← mul_assoc, hconstant]
    _ < _ := by nlinarith [mul_pos hp hD]

/-- The reserve is selected independently of the leftover. Every disjoint graph
with sufficiently small maximum degree can then be covered using reserve edges. -/
theorem eventually_exists_reserve_covering_all_sparse_leftovers
    (k m : ℕ) (hk : 3 ≤ k) (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∃ R : Finset (Finset (Fin n)),
        R ⊆ univ.powersetCard 2 ∧
        (∀ v, (Pseudorandom.degree R v : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / m)) ∧
        ∀ L : Finset (Finset (Fin n)), L ⊆ univ.powersetCard 2 →
          Disjoint L R → (∀ v, (Pseudorandom.degree L v : ℝ) ≤ η * n) →
          ∃ P B, L ⊆ P ∧ P ⊆ L ∪ R ∧ IsPairDecomposition k P B := by
  let p : ℝ := (1 / (m : ℝ)) ^ (k.choose 2 - 1)
  have hp : 0 < p := by
    apply pow_pos
    exact div_pos zero_lt_one (by exact_mod_cast hm)
  obtain ⟨η, hη, htol⟩ := exists_reserve_covering_tolerance k hk p hp
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_exists_cliqueReserve k m hk hm,
    eventually_ge_atTop k, eventually_ge_atTop 6] with n hn hkn hn6
  obtain ⟨R, hR, hRdeg, hcounts⟩ := hn
  refine ⟨R, hR, hRdeg, ?_⟩
  intro L hL hLR hdeg
  let d : ℕ := ⌊η * n⌋₊
  have hd : (d : ℝ) ≤ η * n := Nat.floor_le (mul_nonneg hη.le (Nat.cast_nonneg n))
  have hdeg' : ∀ v ∈ (univ : Finset (Fin n)), Pseudorandom.degree L v ≤ d :=
    fun v _ => Nat.le_floor (hdeg v)
  apply exists_cliquePacking_covering_sparse_leftover univ k d hk L R hL hR hLR hdeg'
  intro e he
  have hlt := (htol n hkn hn6 d hd).trans_le (hcounts e (hL he))
  simpa only [card_univ, Fintype.card_fin] using (show
    (2 * k.choose 2 - 3) *
      ((2 * d) * (n - 3).choose (k - 3) +
        (n * d) * (if 4 ≤ k then (n - 4).choose (k - 4) else 0)) <
          (cliqueReserveChoices univ k R e).card by exact_mod_cast hlt)

end ExistenceOfDesigns
